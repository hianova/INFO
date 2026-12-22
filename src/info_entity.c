/* SPDX-License-Identifier: MIT */
#include "info_entity_internal.h"

#include "flow_prim.h"
#include "info.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define ENT_MAX_NEST        64U
#define ENT_MIN_MOVE_BYTES  24U
#define ENT_DEFAULT_OUT_CAP 2048U
#define ENT_MAX_DOC_SEEDS   8U
#define ENT_MAX_CANDIDATES  32U
#define ENT_MAX_QCTX_BYTES  512U
#define ENT_MAX_SNIP_BYTES  1536U
#define ENT_BODY_SCAN_CAP   16384U
#define ENT_LEAD_CMT_CAP    384U
#define ENT_COMPACT_CAP     2500U
#define ENT_COMPACT_HIT_CAP 240U

/* ============================================================================
 * Low-level safe byte / string / path helpers
 * ============================================================================ */

bool info_entity__is_alpha_u8(unsigned char c) {
    return (c >= (unsigned char)'a' && c <= (unsigned char)'z') ||
           (c >= (unsigned char)'A' && c <= (unsigned char)'Z');
}

bool info_entity__is_digit_u8(unsigned char c) {
    return c >= (unsigned char)'0' && c <= (unsigned char)'9';
}

static bool is_ident_start_u8(unsigned char c) {
    return info_entity__is_alpha_u8(c) || c == (unsigned char)'_';
}

static bool is_ident_cont_u8(unsigned char c) {
    return is_ident_start_u8(c) || info_entity__is_digit_u8(c);
}

static bool is_space_u8(unsigned char c) {
    return c == (unsigned char)' ' || c == (unsigned char)'\t' || c == (unsigned char)'\r' ||
           c == (unsigned char)'\n' || c == (unsigned char)'\v' || c == (unsigned char)'\f';
}

static unsigned char to_lower_u8(unsigned char c) {
    return (c >= (unsigned char)'A' && c <= (unsigned char)'Z') ? (unsigned char)(c + 32U) : c;
}

static bool is_upper_u8(unsigned char c) {
    return c >= (unsigned char)'A' && c <= (unsigned char)'Z';
}

bool info_entity__is_text_blob(const uint8_t *buf, size_t len) {
    if (len == 0U) {
        return false;
    }
    size_t probe = (len < INFO_ENT_TEXT_PROBE) ? len : INFO_ENT_TEXT_PROBE;
    return memchr(buf, 0, probe) == NULL;
}

void info_entity__copy_slice(char *dst, size_t cap, const char *src, size_t src_len) {
    if (cap == 0U) {
        return;
    }
    size_t n = (src_len < cap - 1U) ? src_len : (cap - 1U);
    if (n > 0U && src != NULL) {
        memcpy(dst, src, n);
    }
    dst[n] = '\0';
}

void info_entity__copy_cstr(char *dst, size_t cap, const char *src) {
    if (src == NULL) {
        if (cap > 0U) {
            dst[0] = '\0';
        }
        return;
    }
    info_entity__copy_slice(dst, cap, src, strlen(src));
}

static void collapse_ws_copy(char *dst, size_t cap, const uint8_t *src, size_t len) {
    if (cap == 0U) {
        return;
    }
    size_t out = 0U;
    bool need_space = false;
    for (size_t i = 0U; i < len && out + 1U < cap; i++) {
        unsigned char c = src[i];
        if (is_space_u8(c)) {
            if (out > 0U) {
                need_space = true;
            }
            continue;
        }
        if (need_space) {
            if (out + 2U >= cap) {
                break;
            }
            dst[out++] = ' ';
            need_space = false;
        }
        dst[out++] = (char)c;
    }
    dst[out] = '\0';
}

static bool eq_ci(const char *a, const char *b) {
    size_t i = 0U;
    while (a[i] != '\0' && b[i] != '\0') {
        if (to_lower_u8((unsigned char)a[i]) != to_lower_u8((unsigned char)b[i])) {
            return false;
        }
        i++;
    }
    return a[i] == '\0' && b[i] == '\0';
}

const char *info_entity__path_basename(const char *p) {
    const char *slash = strrchr(p, '/');
    return (slash != NULL) ? (slash + 1) : p;
}

static const char *path_ext(const char *p) {
    const char *base = info_entity__path_basename(p);
    const char *dot = strrchr(base, '.');
    return (dot != NULL && dot != base) ? dot : "";
}

bool info_entity__check_safe_rel(const char *rel, size_t len) {
    if (rel == NULL || len == 0U || len >= INFO_ENTITY_PATH_CAP) {
        return false;
    }
    if (rel[0] == '/' || rel[len - 1U] == '/') {
        return false;
    }
    size_t seg = 0U;
    for (size_t i = 0U; i <= len; i++) {
        if (i < len) {
            unsigned char ch = (unsigned char)rel[i];
            if (ch < 0x20U || ch == 0x7FU || ch == (unsigned char)'\\') {
                return false;
            }
        }
        if (i == len || rel[i] == '/') {
            size_t slen = i - seg;
            if (slen == 0U || (slen == 1U && rel[seg] == '.') ||
                (slen == 2U && rel[seg] == '.' && rel[seg + 1U] == '.')) {
                return false;
            }
            seg = i + 1U;
        }
    }
    return true;
}

bool info_entity__should_skip_dir(const char *name) {
    if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0 || strcmp(name, ".git") == 0 ||
        strcmp(name, "build") == 0 || strcmp(name, "node_modules") == 0 ||
        strcmp(name, "target") == 0 || strcmp(name, ".anvil") == 0 ||
        strcmp(name, "__pycache__") == 0 || strcmp(name, ".lake") == 0 ||
        strcmp(name, "external") == 0 || strcmp(name, "vendor") == 0 ||
        strcmp(name, "third_party") == 0 || strcmp(name, "dist") == 0 ||
        strcmp(name, ".cache") == 0 || strcmp(name, "out") == 0) {
        return true;
    }
    if (strncmp(name, ".venv", 5U) == 0 || strncmp(name, "venv", 4U) == 0) {
        return true;
    }
    return false;
}

static bool starts_with_u8(const uint8_t *buf, size_t len, size_t pos, const char *lit) {
    size_t n = strlen(lit);
    if (pos > len || n > len - pos) {
        return false;
    }
    return memcmp(buf + pos, lit, n) == 0;
}

static uint32_t next_pow2_u32(uint32_t x) {
    uint32_t p = 16U;
    while (p < x && p < (UINT32_C(1) << 30U)) {
        p <<= 1U;
    }
    return p;
}

void *info_entity__grow_array(void *ptr, uint32_t *cap, uint32_t need, size_t elem_sz,
                              uint32_t max_cap) {
    if (need <= *cap) {
        return ptr;
    }
    if (need > max_cap || elem_sz == 0U) {
        return NULL;
    }
    uint32_t ncap = (*cap == 0U) ? 64U : *cap;
    while (ncap < need) {
        if (ncap >= max_cap / 2U) {
            ncap = max_cap;
            break;
        }
        ncap *= 2U;
    }
    if ((size_t)ncap > SIZE_MAX / elem_sz) {
        return NULL;
    }
    void *np = realloc(ptr, (size_t)ncap * elem_sz);
    if (np != NULL) {
        *cap = ncap;
    }
    return np;
}

/* ============================================================================
 * Index lifecycle & line index
 * ============================================================================ */

void info_entity_index_free(info_entity_index_t *idx) {
    if (idx == NULL) {
        return;
    }
    free(idx->entities);
    if (idx->files != NULL) {
        for (uint32_t i = 0U; i < idx->file_count; i++) {
            free(idx->files[i].buf);
        }
        free(idx->files);
    }
    free(idx->fwd_off);
    free(idx->fwd_dst);
    free(idx->rev_off);
    free(idx->rev_dst);
    free(idx->tok_hashes);
    free(idx->tok_off);
    free(idx->tok_eids);
    memset(idx, 0, sizeof(*idx));
}

static void invalidate_graph(info_entity_index_t *idx) {
    free(idx->fwd_off);
    free(idx->fwd_dst);
    free(idx->rev_off);
    free(idx->rev_dst);
    free(idx->tok_hashes);
    free(idx->tok_off);
    free(idx->tok_eids);
    idx->fwd_off = NULL;
    idx->fwd_dst = NULL;
    idx->fwd_edge_count = 0U;
    idx->rev_off = NULL;
    idx->rev_dst = NULL;
    idx->rev_edge_count = 0U;
    idx->tok_hashes = NULL;
    idx->tok_off = NULL;
    idx->tok_eids = NULL;
    idx->tok_count = 0U;
    idx->tok_post_count = 0U;
    idx->graph_ready = false;
}

static bool add_file_slot(info_entity_index_t *idx, const char *rel_path, const uint8_t *buf,
                          size_t len, info_topo_t topo, uint32_t *out_fidx) {
    if (idx->file_count >= INFO_ENTITY_MAX_FILES) {
        return false;
    }
    info_entity_file_t *nf = (info_entity_file_t *)info_entity__grow_array(
        idx->files, &idx->file_cap, idx->file_count + 1U, sizeof(*idx->files),
        INFO_ENTITY_MAX_FILES);
    if (nf == NULL) {
        return false;
    }
    idx->files = nf;
    uint8_t *copy = (uint8_t *)malloc((len > 0U) ? len : 1U);
    if (copy == NULL) {
        return false;
    }
    if (len > 0U) {
        memcpy(copy, buf, len);
    }
    uint32_t fi = idx->file_count++;
    memset(&idx->files[fi], 0, sizeof(idx->files[fi]));
    info_entity__copy_cstr(idx->files[fi].path, sizeof(idx->files[fi].path), rel_path);
    idx->files[fi].buf = copy;
    idx->files[fi].len = len;
    idx->files[fi].topo = topo;
    *out_fidx = fi;
    return true;
}

typedef struct {
    size_t *starts; /* 1-based: starts[1] == 0, starts[n_lines + 1] == len */
    uint32_t n_lines;
} line_map_t;

static bool line_map_build(const uint8_t *buf, size_t len, line_map_t *out) {
    memset(out, 0, sizeof(*out));
    uint32_t nl = 0U;
    for (size_t i = 0U; i < len; i++) {
        if (buf[i] == (uint8_t)'\n') {
            if (nl == UINT32_MAX - 2U) {
                return false;
            }
            nl++;
        }
    }
    uint32_t n_lines = (len == 0U) ? 0U : (nl + ((buf[len - 1U] == (uint8_t)'\n') ? 0U : 1U));
    size_t slots = (size_t)n_lines + 2U;
    if (slots > SIZE_MAX / sizeof(size_t)) {
        return false;
    }
    size_t *starts = (size_t *)malloc(slots * sizeof(size_t));
    if (starts == NULL) {
        return false;
    }
    starts[0] = 0U;
    uint32_t line = 1U;
    if (n_lines > 0U) {
        starts[1] = 0U;
    }
    for (size_t i = 0U; i < len; i++) {
        if (buf[i] == (uint8_t)'\n' && line < n_lines) {
            line++;
            starts[line] = i + 1U;
        }
    }
    starts[n_lines + 1U] = len;
    out->starts = starts;
    out->n_lines = n_lines;
    return true;
}

static uint32_t line_of_offset(const line_map_t *lm, size_t off) {
    if (lm->n_lines == 0U) {
        return 1U;
    }
    uint32_t lo = 1U;
    uint32_t hi = lm->n_lines;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo + 1U) / 2U;
        if (lm->starts[mid] <= off) {
            lo = mid;
        } else {
            hi = mid - 1U;
        }
    }
    return lo;
}

/* ============================================================================
 * Normalized FNV-1a-64 hashing (strips comments & collapses whitespace)
 * ============================================================================ */

static uint64_t compute_norm_fnv64(const uint8_t *buf, size_t len, info_topo_t topo,
                                   uint8_t **scratch, size_t *scratch_cap) {
    if (len == 0U) {
        return flow_fnv1a64_bytes(buf, 0U);
    }
    if (len > *scratch_cap) {
        uint8_t *ns = (uint8_t *)realloc(*scratch, len);
        if (ns == NULL) {
            return flow_fnv1a64_bytes(buf, len);
        }
        *scratch = ns;
        *scratch_cap = len;
    }
    uint8_t *out = *scratch;
    size_t ol = 0U;
    bool in_dq = false;
    bool in_sq = false;
    bool esc = false;
    bool in_lc = false;
    bool in_bc = false;
    bool pending_ws = false;
    bool hash_cmt = (topo == INFO_TOPO_INDENT);
    bool dash_cmt = (topo == INFO_TOPO_INDENT);

    for (size_t i = 0U; i < len; i++) {
        uint8_t c = buf[i];
        if (in_lc) {
            if (c == (uint8_t)'\n') {
                in_lc = false;
                if (ol > 0U) {
                    pending_ws = true;
                }
            }
            continue;
        }
        if (in_bc) {
            if (c == (uint8_t)'*' && i + 1U < len && buf[i + 1U] == (uint8_t)'/') {
                in_bc = false;
                i++;
                if (ol > 0U) {
                    pending_ws = true;
                }
            }
            continue;
        }
        if (in_dq || in_sq) {
            if (pending_ws) {
                out[ol++] = (uint8_t)' ';
                pending_ws = false;
            }
            out[ol++] = c;
            if (esc) {
                esc = false;
            } else if (c == (uint8_t)'\\') {
                esc = true;
            } else if ((in_dq && c == (uint8_t)'"') || (in_sq && c == (uint8_t)'\'')) {
                in_dq = false;
                in_sq = false;
            }
            continue;
        }
        if (c == (uint8_t)'/' && i + 1U < len) {
            if (buf[i + 1U] == (uint8_t)'/') {
                in_lc = true;
                i++;
                continue;
            }
            if (buf[i + 1U] == (uint8_t)'*') {
                in_bc = true;
                i++;
                continue;
            }
        }
        if (hash_cmt && c == (uint8_t)'#') {
            in_lc = true;
            continue;
        }
        if (dash_cmt && c == (uint8_t)'-' && i + 1U < len && buf[i + 1U] == (uint8_t)'-') {
            in_lc = true;
            i++;
            continue;
        }
        if (is_space_u8((unsigned char)c)) {
            if (ol > 0U) {
                pending_ws = true;
            }
            continue;
        }
        if (pending_ws) {
            out[ol++] = (uint8_t)' ';
            pending_ws = false;
        }
        out[ol++] = c;
        if (c == (uint8_t)'"') {
            in_dq = true;
        } else if (c == (uint8_t)'\'') {
            in_sq = true;
        }
    }
    return flow_fnv1a64_bytes(out, ol);
}

typedef struct {
    info_entity_index_t *idx;
    const char *rel_path;
    uint32_t file_idx;
    const uint8_t *buf;
    size_t len;
    info_topo_t topo;
    uint8_t *norm_scratch;
    size_t norm_cap;
} emit_ctx_t;

static bool emit_entity(emit_ctx_t *ctx, const char *name, const char *sig, uint32_t start_line,
                        uint32_t end_line, size_t byte_off, size_t byte_len,
                        info_entity_kind_t kind) {
    if (byte_off > ctx->len || byte_len > ctx->len - byte_off || byte_len == 0U) {
        return true;
    }
    if (ctx->idx->count >= INFO_ENTITY_MAX_ENTITIES) {
        return false;
    }
    info_entity_t *ne = (info_entity_t *)info_entity__grow_array(
        ctx->idx->entities, &ctx->idx->cap, ctx->idx->count + 1U, sizeof(*ctx->idx->entities),
        INFO_ENTITY_MAX_ENTITIES);
    if (ne == NULL) {
        return false;
    }
    ctx->idx->entities = ne;
    info_entity_t *e = &ctx->idx->entities[ctx->idx->count++];
    memset(e, 0, sizeof(*e));
    info_entity__copy_cstr(e->path, sizeof(e->path), ctx->rel_path);
    info_entity__copy_cstr(e->name, sizeof(e->name),
                           (name != NULL && name[0] != '\0') ? name : "block");
    info_entity__copy_cstr(e->sig, sizeof(e->sig), (sig != NULL) ? sig : e->name);
    e->file_idx = ctx->file_idx;
    e->start_line = (start_line == 0U) ? 1U : start_line;
    e->end_line = (end_line < e->start_line) ? e->start_line : end_line;
    e->byte_off = byte_off;
    e->byte_len = byte_len;
    e->topo = ctx->topo;
    e->kind = kind;
    e->raw_fnv64 = flow_fnv1a64_bytes(ctx->buf + byte_off, byte_len);
    e->norm_fnv64 = compute_norm_fnv64(ctx->buf + byte_off, byte_len, ctx->topo, &ctx->norm_scratch,
                                       &ctx->norm_cap);
    return true;
}

/* ============================================================================
 * Topology Detection
 * ============================================================================ */

static info_topo_t detect_topology(const char *rel_path, const uint8_t *buf, size_t len) {
    const char *base = info_entity__path_basename(rel_path);
    const char *ext = path_ext(rel_path);
    if (eq_ci(base, "Makefile") || eq_ci(base, "makefile") || eq_ci(base, "GNUmakefile")) {
        return INFO_TOPO_INDENT;
    }
    static const char *const k_brace_exts[] = {".c",    ".h",   ".cc",    ".cpp",  ".cxx",  ".hpp",
                                               ".hh",   ".rs",  ".go",    ".js",   ".mjs",  ".cjs",
                                               ".ts",   ".tsx", ".jsx",   ".java", ".json", ".css",
                                               ".scss", ".cs",  ".swift", ".kt",   NULL};
    static const char *const k_indent_exts[] = {".py", ".lean", ".yml", ".yaml", NULL};
    static const char *const k_head_exts[] = {".md", ".txt", ".rst", ".diff", ".patch", NULL};

    for (size_t i = 0U; k_brace_exts[i] != NULL; i++) {
        if (eq_ci(ext, k_brace_exts[i])) {
            return INFO_TOPO_BRACE;
        }
    }
    for (size_t i = 0U; k_indent_exts[i] != NULL; i++) {
        if (eq_ci(ext, k_indent_exts[i])) {
            return INFO_TOPO_INDENT;
        }
    }
    for (size_t i = 0U; k_head_exts[i] != NULL; i++) {
        if (eq_ci(ext, k_head_exts[i])) {
            return INFO_TOPO_HEADING;
        }
    }
    if (starts_with_u8(buf, len, 0U, "diff --git ") ||
        (starts_with_u8(buf, len, 0U, "--- ") && len > 8U)) {
        return INFO_TOPO_HEADING;
    }
    size_t probe = (len < INFO_ENT_TEXT_PROBE) ? len : INFO_ENT_TEXT_PROBE;
    uint32_t braces = 0U;
    uint32_t headings = 0U;
    uint32_t indents = 0U;
    bool at_sol = true;
    for (size_t i = 0U; i < probe; i++) {
        uint8_t c = buf[i];
        if (c == (uint8_t)'{' || c == (uint8_t)'}') {
            braces++;
        }
        if (at_sol) {
            if (starts_with_u8(buf, probe, i, "# ") || starts_with_u8(buf, probe, i, "## ") ||
                starts_with_u8(buf, probe, i, "@@ ")) {
                headings++;
            } else if (starts_with_u8(buf, probe, i, "def ") ||
                       starts_with_u8(buf, probe, i, "class ") ||
                       starts_with_u8(buf, probe, i, "theorem ") ||
                       starts_with_u8(buf, probe, i, "lemma ")) {
                indents++;
            }
            at_sol = false;
        }
        if (c == (uint8_t)'\n') {
            at_sol = true;
        }
    }
    if (headings >= 2U && headings >= braces) {
        return INFO_TOPO_HEADING;
    }
    if (indents >= 1U && braces < 2U) {
        return INFO_TOPO_INDENT;
    }
    return (braces >= 2U) ? INFO_TOPO_BRACE : INFO_TOPO_HEADING;
}

/* ============================================================================
 * Topology 1: BRACE extractor (C/C++/Rust/Go/JS/TS/Java/JSON/CSS)
 * ============================================================================ */

static bool is_control_kw(const char *id) {
    static const char *const k_ctrl[] = {
        "if",     "for",     "while",   "switch",  "else",   "return",       "do",
        "catch",  "try",     "finally", "match",   "loop",   "unsafe",       "with",
        "sizeof", "alignof", "typeof",  "defined", "extern", "synchronized", NULL};
    for (size_t i = 0U; k_ctrl[i] != NULL; i++) {
        if (strcmp(id, k_ctrl[i]) == 0) {
            return true;
        }
    }
    return false;
}

static bool is_type_kw(const char *id) {
    static const char *const k_types[] = {"struct",    "enum",      "union", "class",
                                          "interface", "trait",     "impl",  "type",
                                          "record",    "namespace", "mod",   NULL};
    for (size_t i = 0U; k_types[i] != NULL; i++) {
        if (strcmp(id, k_types[i]) == 0) {
            return true;
        }
    }
    return false;
}

static size_t find_header_start(const uint8_t *buf, size_t open_pos, size_t min_pos) {
    size_t scan_min = (open_pos > 1024U) ? (open_pos - 1024U) : 0U;
    if (scan_min < min_pos) {
        scan_min = min_pos;
    }
    size_t pos = open_pos;
    size_t hdr_start = scan_min;
    bool in_lc = false;
    bool in_bc = false;
    bool in_dq = false;
    bool in_sq = false;
    bool esc = false;
    bool sol = (scan_min == 0U || buf[scan_min - 1U] == (uint8_t)'\n');
    size_t start_candidate = scan_min;
    for (size_t i = scan_min; i < open_pos; i++) {
        uint8_t c = buf[i];
        if (in_lc) {
            if (c == (uint8_t)'\n') {
                in_lc = false;
                sol = true;
            }
            continue;
        }
        if (in_bc) {
            if (c == (uint8_t)'*' && i + 1U < open_pos && buf[i + 1U] == (uint8_t)'/') {
                in_bc = false;
                i++;
            }
            continue;
        }
        if (in_dq || in_sq) {
            if (esc) {
                esc = false;
            } else if (c == (uint8_t)'\\') {
                esc = true;
            } else if ((in_dq && c == (uint8_t)'"') || (in_sq && c == (uint8_t)'\'')) {
                in_dq = false;
                in_sq = false;
            }
            continue;
        }
        if (sol && c == (uint8_t)'#') {
            while (i < open_pos) {
                if (buf[i] == (uint8_t)'\n' && (i == 0U || buf[i - 1U] != (uint8_t)'\\')) {
                    break;
                }
                i++;
            }
            start_candidate = (i < open_pos) ? (i + 1U) : open_pos;
            sol = true;
            continue;
        }
        if (c == (uint8_t)'/' && i + 1U < open_pos) {
            if (buf[i + 1U] == (uint8_t)'/') {
                in_lc = true;
                i++;
                continue;
            }
            if (buf[i + 1U] == (uint8_t)'*') {
                in_bc = true;
                i++;
                continue;
            }
        }
        if (c == (uint8_t)'"') {
            in_dq = true;
            sol = false;
            continue;
        }
        if (c == (uint8_t)'\'') {
            in_sq = true;
            sol = false;
            continue;
        }
        if (c == (uint8_t)';' || c == (uint8_t)'{' || c == (uint8_t)'}') {
            start_candidate = i + 1U;
            sol = false;
            continue;
        }
        if (c == (uint8_t)'\n') {
            sol = true;
        } else if (!is_space_u8((unsigned char)c)) {
            sol = false;
        }
    }
    hdr_start = start_candidate;
    while (hdr_start < pos) {
        if (is_space_u8((unsigned char)buf[hdr_start])) {
            hdr_start++;
        } else if (buf[hdr_start] == (uint8_t)'/' && hdr_start + 1U < pos &&
                   buf[hdr_start + 1U] == (uint8_t)'/') {
            hdr_start += 2U;
            while (hdr_start < pos && buf[hdr_start] != (uint8_t)'\n') {
                hdr_start++;
            }
        } else if (buf[hdr_start] == (uint8_t)'/' && hdr_start + 1U < pos &&
                   buf[hdr_start + 1U] == (uint8_t)'*') {
            hdr_start += 2U;
            while (hdr_start + 1U < pos &&
                   !(buf[hdr_start] == (uint8_t)'*' && buf[hdr_start + 1U] == (uint8_t)'/')) {
                hdr_start++;
            }
            hdr_start = (hdr_start + 2U <= pos) ? (hdr_start + 2U) : pos;
        } else {
            break;
        }
    }
    return hdr_start;
}

static size_t strip_header_comments(const uint8_t *buf, size_t len, char *out, size_t cap) {
    size_t ol = 0U;
    bool in_lc = false;
    bool in_bc = false;
    bool in_dq = false;
    bool in_sq = false;
    bool esc = false;
    bool pend_sp = false;
    for (size_t i = 0U; i < len && ol + 1U < cap; i++) {
        uint8_t c = buf[i];
        if (in_lc) {
            if (c == (uint8_t)'\n') {
                in_lc = false;
                if (ol > 0U) {
                    pend_sp = true;
                }
            }
            continue;
        }
        if (in_bc) {
            if (c == (uint8_t)'*' && i + 1U < len && buf[i + 1U] == (uint8_t)'/') {
                in_bc = false;
                i++;
                if (ol > 0U) {
                    pend_sp = true;
                }
            }
            continue;
        }
        if (in_dq || in_sq) {
            if (pend_sp) {
                out[ol++] = ' ';
                pend_sp = false;
            }
            out[ol++] = (char)c;
            if (esc) {
                esc = false;
            } else if (c == (uint8_t)'\\') {
                esc = true;
            } else if ((in_dq && c == (uint8_t)'"') || (in_sq && c == (uint8_t)'\'')) {
                in_dq = false;
                in_sq = false;
            }
            continue;
        }
        if (c == (uint8_t)'/' && i + 1U < len) {
            if (buf[i + 1U] == (uint8_t)'/') {
                in_lc = true;
                i++;
                continue;
            }
            if (buf[i + 1U] == (uint8_t)'*') {
                in_bc = true;
                i++;
                continue;
            }
        }
        if (is_space_u8((unsigned char)c)) {
            if (ol > 0U) {
                pend_sp = true;
            }
            continue;
        }
        if (pend_sp) {
            if (ol + 2U >= cap) {
                break;
            }
            out[ol++] = ' ';
            pend_sp = false;
        }
        out[ol++] = (char)c;
        if (c == (uint8_t)'"') {
            in_dq = true;
        } else if (c == (uint8_t)'\'') {
            in_sq = true;
        }
    }
    out[ol] = '\0';
    return ol;
}

static bool is_extern_c_wrapper(const char *hdr) {
    return (strncmp(hdr, "extern \"C\"", 10U) == 0) || (strncmp(hdr, "extern \"C++\"", 12U) == 0);
}

static bool grab_prev_ident(const char *s, size_t pos, char *out, size_t cap) {
    while (pos > 0U && is_space_u8((unsigned char)s[pos - 1U])) {
        pos--;
    }
    if (pos > 0U && s[pos - 1U] == '>') {
        int ang = 0;
        while (pos > 0U) {
            pos--;
            if (s[pos] == '>') {
                ang++;
            } else if (s[pos] == '<') {
                ang--;
                if (ang == 0) {
                    break;
                }
            }
        }
        while (pos > 0U && is_space_u8((unsigned char)s[pos - 1U])) {
            pos--;
        }
    }
    size_t end = pos;
    while (pos > 0U && is_ident_cont_u8((unsigned char)s[pos - 1U])) {
        pos--;
    }
    if (pos == end || !is_ident_start_u8((unsigned char)s[pos])) {
        return false;
    }
    info_entity__copy_slice(out, cap, s + pos, end - pos);
    return true;
}

static bool classify_brace_header(const char *hdr, bool is_json, char *out_name, size_t name_cap,
                                  info_entity_kind_t *out_kind, bool *out_skip,
                                  bool *out_is_typedef) {
    *out_skip = false;
    *out_is_typedef = false;
    out_name[0] = '\0';
    *out_kind = INFO_ENT_BLOCK;

    if (hdr[0] == '\0') {
        *out_skip = true;
        return true;
    }
    if (is_json) {
        const char *q1 = strchr(hdr, '"');
        if (q1 != NULL) {
            const char *q2 = strchr(q1 + 1, '"');
            if (q2 != NULL && q2 > q1 + 1) {
                info_entity__copy_slice(out_name, name_cap, q1 + 1, (size_t)(q2 - (q1 + 1)));
                *out_kind = INFO_ENT_BLOCK;
                return true;
            }
        }
        *out_skip = true;
        return true;
    }

    size_t hlen = strlen(hdr);
    if (strncmp(hdr, "typedef ", 8U) == 0 || strstr(hdr, " typedef ") != NULL) {
        *out_is_typedef = true;
    }

    size_t i = 0U;
    if (is_ident_start_u8((unsigned char)hdr[0])) {
        while (i < hlen && is_ident_cont_u8((unsigned char)hdr[i])) {
            i++;
        }
        char lead[INFO_ENTITY_NAME_CAP];
        info_entity__copy_slice(lead, sizeof(lead), hdr, i);
        if (is_control_kw(lead)) {
            *out_skip = true;
            return true;
        }
    }

    char tok[INFO_ENTITY_NAME_CAP];
    char last_type_name[INFO_ENTITY_NAME_CAP];
    last_type_name[0] = '\0';
    bool saw_type_kw = false;
    bool saw_func_kw = false;
    size_t fn_paren_pos = 0U;
    bool has_fn_paren = false;
    int pdepth = 0;

    for (size_t p = 0U; p < hlen; p++) {
        unsigned char ch = (unsigned char)hdr[p];
        if (ch == (unsigned char)'"' || ch == (unsigned char)'\'') {
            unsigned char q = ch;
            p++;
            while (p < hlen) {
                if (hdr[p] == '\\' && p + 1U < hlen) {
                    p += 2U;
                    continue;
                }
                if ((unsigned char)hdr[p] == q) {
                    break;
                }
                p++;
            }
            continue;
        }
        if (ch == (unsigned char)'(') {
            if (pdepth == 0) {
                if (saw_func_kw && !has_fn_paren) {
                    char prev_id[INFO_ENTITY_NAME_CAP];
                    if (grab_prev_ident(hdr, p, prev_id, sizeof(prev_id)) &&
                        strcmp(prev_id, "func") == 0) {
                        pdepth++;
                        continue;
                    }
                }
                if (!has_fn_paren) {
                    char cand[INFO_ENTITY_NAME_CAP];
                    if (grab_prev_ident(hdr, p, cand, sizeof(cand)) && !is_control_kw(cand) &&
                        strcmp(cand, "__attribute__") != 0 && strcmp(cand, "where") != 0) {
                        fn_paren_pos = p;
                        has_fn_paren = true;
                    }
                }
            }
            pdepth++;
            continue;
        }
        if (ch == (unsigned char)')') {
            if (pdepth > 0) {
                pdepth--;
            }
            continue;
        }
        if (pdepth == 0 && is_ident_start_u8(ch)) {
            size_t ts = p;
            while (p + 1U < hlen && is_ident_cont_u8((unsigned char)hdr[p + 1U])) {
                p++;
            }
            info_entity__copy_slice(tok, sizeof(tok), hdr + ts, p - ts + 1U);
            if (strcmp(tok, "fn") == 0 || strcmp(tok, "func") == 0 ||
                strcmp(tok, "function") == 0) {
                saw_func_kw = true;
            } else if (is_type_kw(tok)) {
                saw_type_kw = true;
                size_t k = p + 1U;
                while (k < hlen && is_space_u8((unsigned char)hdr[k])) {
                    k++;
                }
                if (k < hlen && hdr[k] == '<') {
                    int ang = 0;
                    while (k < hlen) {
                        if (hdr[k] == '<') {
                            ang++;
                        } else if (hdr[k] == '>') {
                            ang--;
                            if (ang == 0) {
                                k++;
                                break;
                            }
                        }
                        k++;
                    }
                    while (k < hlen && is_space_u8((unsigned char)hdr[k])) {
                        k++;
                    }
                }
                if (k < hlen && is_ident_start_u8((unsigned char)hdr[k])) {
                    size_t ns = k;
                    while (k < hlen && is_ident_cont_u8((unsigned char)hdr[k])) {
                        k++;
                    }
                    info_entity__copy_slice(last_type_name, sizeof(last_type_name), hdr + ns,
                                            k - ns);
                }
            }
        }
    }

    if (saw_type_kw && (!saw_func_kw && (!has_fn_paren || *out_is_typedef))) {
        *out_kind = INFO_ENT_TYPE;
        if (last_type_name[0] != '\0') {
            info_entity__copy_cstr(out_name, name_cap, last_type_name);
        }
        return true;
    }
    if (has_fn_paren) {
        char fn_name[INFO_ENTITY_NAME_CAP];
        if (grab_prev_ident(hdr, fn_paren_pos, fn_name, sizeof(fn_name)) &&
            !is_control_kw(fn_name)) {
            *out_kind = INFO_ENT_FN;
            info_entity__copy_cstr(out_name, name_cap, fn_name);
            return true;
        }
    }
    if (last_type_name[0] != '\0') {
        *out_kind = INFO_ENT_TYPE;
        info_entity__copy_cstr(out_name, name_cap, last_type_name);
        return true;
    }
    size_t tail = hlen;
    while (tail > 0U && (is_space_u8((unsigned char)hdr[tail - 1U]) || hdr[tail - 1U] == '=' ||
                         hdr[tail - 1U] == ':')) {
        tail--;
    }
    char fb[INFO_ENTITY_NAME_CAP];
    if (grab_prev_ident(hdr, tail, fb, sizeof(fb)) && !is_control_kw(fb)) {
        info_entity__copy_cstr(out_name, name_cap, fb);
    } else {
        info_entity__copy_slice(out_name, name_cap, hdr, (hlen < 32U) ? hlen : 32U);
    }
    *out_kind = INFO_ENT_BLOCK;
    return true;
}

static size_t grab_typedef_alias(const uint8_t *buf, size_t len, size_t close_brace_pos,
                                 char *out_alias, size_t cap) {
    size_t limit = (close_brace_pos + 128U < len) ? (close_brace_pos + 128U) : len;
    size_t i = close_brace_pos + 1U;
    char last_id[INFO_ENTITY_NAME_CAP];
    last_id[0] = '\0';
    while (i < limit) {
        uint8_t c = buf[i];
        if (c == (uint8_t)';') {
            if (last_id[0] != '\0') {
                info_entity__copy_cstr(out_alias, cap, last_id);
            }
            return i;
        }
        if (is_ident_start_u8((unsigned char)c)) {
            size_t s = i;
            while (i < limit && is_ident_cont_u8((unsigned char)buf[i])) {
                i++;
            }
            info_entity__copy_slice(last_id, sizeof(last_id), (const char *)(buf + s), i - s);
            continue;
        }
        if (c == (uint8_t)'{' || c == (uint8_t)'}') {
            break;
        }
        i++;
    }
    return close_brace_pos;
}

typedef struct {
    bool active;
    bool is_wrapper;
    bool is_typedef;
    bool is_type;
    size_t start_off;
    uint32_t start_line;
    char name[INFO_ENTITY_NAME_CAP];
    char sig[INFO_ENTITY_SIG_CAP];
    info_entity_kind_t kind;
} brace_frame_t;

static bool extract_brace(emit_ctx_t *ctx, const line_map_t *lm) {
    const uint8_t *buf = ctx->buf;
    size_t len = ctx->len;
    bool is_json = eq_ci(path_ext(ctx->rel_path), ".json");
    brace_frame_t frames[ENT_MAX_NEST];
    memset(frames, 0, sizeof(frames));
    uint32_t depth = 0U;
    uint32_t eff_depth = 0U;
    int pdepth = 0;
    bool in_dq = false;
    bool in_sq = false;
    bool esc = false;
    bool in_lc = false;
    bool in_bc = false;
    size_t last_top_end = 0U;
    bool json_root_seen = false;

    for (size_t i = 0U; i < len; i++) {
        uint8_t c = buf[i];
        if (in_lc) {
            if (c == (uint8_t)'\n') {
                in_lc = false;
            }
            continue;
        }
        if (in_bc) {
            if (c == (uint8_t)'*' && i + 1U < len && buf[i + 1U] == (uint8_t)'/') {
                in_bc = false;
                i++;
            }
            continue;
        }
        if (in_dq || in_sq) {
            if (esc) {
                esc = false;
            } else if (c == (uint8_t)'\\') {
                esc = true;
            } else if ((in_dq && c == (uint8_t)'"') || (in_sq && c == (uint8_t)'\'')) {
                in_dq = false;
                in_sq = false;
            }
            continue;
        }
        if (c == (uint8_t)'/' && i + 1U < len) {
            if (buf[i + 1U] == (uint8_t)'/') {
                in_lc = true;
                i++;
                continue;
            }
            if (buf[i + 1U] == (uint8_t)'*') {
                in_bc = true;
                i++;
                continue;
            }
        }
        if (c == (uint8_t)'"') {
            in_dq = true;
            continue;
        }
        if (c == (uint8_t)'\'') {
            in_sq = true;
            continue;
        }
        if (c == (uint8_t)'(') {
            pdepth++;
            continue;
        }
        if (c == (uint8_t)')') {
            if (pdepth > 0) {
                pdepth--;
            }
            continue;
        }
        if (c == (uint8_t)'{' && pdepth == 0) {
            if (depth >= ENT_MAX_NEST) {
                depth++;
                continue;
            }
            brace_frame_t *fr = &frames[depth];
            memset(fr, 0, sizeof(*fr));
            size_t hstart = find_header_start(buf, i, (eff_depth == 0U) ? last_top_end : 0U);
            char hdr_clean[512];
            strip_header_comments(buf + hstart, i - hstart, hdr_clean, sizeof(hdr_clean));

            if (is_json && !json_root_seen && depth == 0U) {
                json_root_seen = true;
                fr->is_wrapper = true;
                depth++;
                continue;
            }
            if (eff_depth == 0U && is_extern_c_wrapper(hdr_clean)) {
                fr->is_wrapper = true;
                depth++;
                continue;
            }
            bool outer_is_type = false;
            if (eff_depth == 1U) {
                for (uint32_t d = depth; d > 0U; d--) {
                    if (!frames[d - 1U].is_wrapper) {
                        outer_is_type = frames[d - 1U].is_type;
                        break;
                    }
                }
            }
            if (eff_depth == 0U || (eff_depth == 1U && outer_is_type)) {
                char nm[INFO_ENTITY_NAME_CAP];
                info_entity_kind_t kind = INFO_ENT_BLOCK;
                bool skip = false;
                bool is_td = false;
                classify_brace_header(hdr_clean, is_json, nm, sizeof(nm), &kind, &skip, &is_td);
                if (!skip) {
                    fr->active = true;
                    fr->is_typedef = is_td;
                    fr->is_type = (kind == INFO_ENT_TYPE);
                    fr->start_off = hstart;
                    fr->start_line = line_of_offset(lm, hstart);
                    fr->kind = kind;
                    if (nm[0] == '\0') {
                        snprintf(nm, sizeof(nm), "anon_L%" PRIu32, fr->start_line);
                    }
                    info_entity__copy_cstr(fr->name, sizeof(fr->name), nm);
                    collapse_ws_copy(fr->sig, sizeof(fr->sig), (const uint8_t *)hdr_clean,
                                     strlen(hdr_clean));
                }
            }
            depth++;
            eff_depth++;
            continue;
        }
        if (c == (uint8_t)'}' && pdepth == 0 && depth > 0U) {
            depth--;
            if (depth >= ENT_MAX_NEST) {
                continue;
            }
            brace_frame_t *fr = &frames[depth];
            if (fr->is_wrapper) {
                fr->is_wrapper = false;
                continue;
            }
            if (eff_depth > 0U) {
                eff_depth--;
            }
            if (fr->active) {
                size_t end_pos = i;
                if (fr->is_typedef) {
                    end_pos = grab_typedef_alias(buf, len, i, fr->name, sizeof(fr->name));
                    if (fr->sig[0] == '\0' || strstr(fr->sig, fr->name) == NULL) {
                        char tsig[INFO_ENTITY_SIG_CAP];
                        snprintf(tsig, sizeof(tsig), "typedef %s", fr->name);
                        info_entity__copy_cstr(fr->sig, sizeof(fr->sig), tsig);
                    }
                }
                uint32_t end_line = line_of_offset(lm, end_pos);
                size_t blen = (end_pos >= fr->start_off) ? (end_pos - fr->start_off + 1U) : 0U;
                if (!emit_entity(ctx, fr->name, fr->sig, fr->start_line, end_line, fr->start_off,
                                 blen, fr->kind)) {
                    return false;
                }
                if (eff_depth == 0U) {
                    last_top_end = end_pos + 1U;
                }
                fr->active = false;
            }
        }
    }
    return true;
}

/* ============================================================================
 * Topology 2: INDENT extractor (Python / Lean / YAML / Makefile)
 * ============================================================================ */

typedef enum {
    IND_LANG_PY = 0,
    IND_LANG_LEAN = 1,
    IND_LANG_YAML = 2,
    IND_LANG_MAKE = 3
} ind_lang_t;

static ind_lang_t detect_ind_lang(const char *rel_path) {
    const char *base = info_entity__path_basename(rel_path);
    const char *ext = path_ext(rel_path);
    if (eq_ci(base, "Makefile") || eq_ci(base, "makefile") || eq_ci(base, "GNUmakefile")) {
        return IND_LANG_MAKE;
    }
    if (eq_ci(ext, ".lean")) {
        return IND_LANG_LEAN;
    }
    if (eq_ci(ext, ".yml") || eq_ci(ext, ".yaml")) {
        return IND_LANG_YAML;
    }
    return IND_LANG_PY;
}

static uint32_t line_indent(const uint8_t *line, size_t len, bool *out_blank) {
    uint32_t ind = 0U;
    size_t i = 0U;
    while (i < len) {
        if (line[i] == (uint8_t)' ') {
            ind++;
            i++;
        } else if (line[i] == (uint8_t)'\t') {
            ind += 4U;
            i++;
        } else {
            break;
        }
    }
    while (i < len && line[i] == (uint8_t)'\r') {
        i++;
    }
    *out_blank = (i >= len);
    return ind;
}

static bool match_kw_ident(const char *s, const char *kw, char *out_name, size_t cap) {
    size_t klen = strlen(kw);
    if (strncmp(s, kw, klen) != 0 || !is_space_u8((unsigned char)s[klen])) {
        return false;
    }
    size_t i = klen;
    while (s[i] != '\0' && is_space_u8((unsigned char)s[i])) {
        i++;
    }
    if (!is_ident_start_u8((unsigned char)s[i])) {
        return false;
    }
    size_t start = i;
    while (s[i] != '\0' && (is_ident_cont_u8((unsigned char)s[i]) || s[i] == '.')) {
        i++;
    }
    info_entity__copy_slice(out_name, cap, s + start, i - start);
    return true;
}

static bool parse_indent_opener(ind_lang_t lang, const char *trimmed, uint32_t indent,
                                char *out_name, size_t name_cap, info_entity_kind_t *out_kind,
                                bool *out_is_end) {
    *out_is_end = false;
    if (lang == IND_LANG_PY) {
        const char *p = trimmed;
        if (strncmp(p, "async ", 6U) == 0) {
            p += 6U;
            while (*p == ' ' || *p == '\t') {
                p++;
            }
        }
        if (match_kw_ident(p, "def", out_name, name_cap)) {
            *out_kind = INFO_ENT_FN;
            return true;
        }
        if (match_kw_ident(p, "class", out_name, name_cap)) {
            *out_kind = INFO_ENT_TYPE;
            return true;
        }
        return false;
    }
    if (lang == IND_LANG_LEAN) {
        const char *p = trimmed;
        if (strncmp(p, "end ", 4U) == 0 || strcmp(p, "end") == 0) {
            *out_is_end = true;
            return false;
        }
        static const char *const k_mods[] = {"private ", "protected ", "noncomputable ", "partial ",
                                             "unsafe ",  "scoped ",    "local ",         NULL};
        bool stripped = true;
        while (stripped) {
            stripped = false;
            if (p[0] == '@' && p[1] == '[') {
                const char *rb = strchr(p, ']');
                if (rb != NULL) {
                    p = rb + 1;
                    while (*p == ' ' || *p == '\t') {
                        p++;
                    }
                    stripped = true;
                }
            }
            for (size_t i = 0U; k_mods[i] != NULL; i++) {
                size_t ml = strlen(k_mods[i]);
                if (strncmp(p, k_mods[i], ml) == 0) {
                    p += ml;
                    while (*p == ' ' || *p == '\t') {
                        p++;
                    }
                    stripped = true;
                }
            }
        }
        if (match_kw_ident(p, "theorem", out_name, name_cap) ||
            match_kw_ident(p, "lemma", out_name, name_cap)) {
            *out_kind = INFO_ENT_RULE;
            return true;
        }
        if (match_kw_ident(p, "def", out_name, name_cap) ||
            match_kw_ident(p, "abbrev", out_name, name_cap)) {
            *out_kind = INFO_ENT_FN;
            return true;
        }
        if (match_kw_ident(p, "structure", out_name, name_cap) ||
            match_kw_ident(p, "inductive", out_name, name_cap) ||
            match_kw_ident(p, "class", out_name, name_cap) ||
            match_kw_ident(p, "instance", out_name, name_cap)) {
            *out_kind = INFO_ENT_TYPE;
            return true;
        }
        if (match_kw_ident(p, "namespace", out_name, name_cap) ||
            match_kw_ident(p, "section", out_name, name_cap)) {
            *out_kind = INFO_ENT_SECTION;
            return true;
        }
        return false;
    }
    if (lang == IND_LANG_MAKE) {
        if (indent != 0U) {
            return false;
        }
        size_t i = 0U;
        while (trimmed[i] != '\0' &&
               (is_ident_cont_u8((unsigned char)trimmed[i]) || trimmed[i] == '.' ||
                trimmed[i] == '-' || trimmed[i] == '/')) {
            i++;
        }
        if (i == 0U || trimmed[i] != ':') {
            return false;
        }
        if (trimmed[i + 1U] == '=') {
            return false;
        }
        info_entity__copy_slice(out_name, name_cap, trimmed, i);
        if (strcmp(out_name, ".PHONY") == 0) {
            return false;
        }
        *out_kind = INFO_ENT_RULE;
        return true;
    }
    if (indent != 0U) {
        return false;
    }
    size_t i = 0U;
    while (trimmed[i] != '\0' && (is_ident_cont_u8((unsigned char)trimmed[i]) ||
                                  trimmed[i] == '-' || trimmed[i] == '.')) {
        i++;
    }
    if (i == 0U || trimmed[i] != ':') {
        return false;
    }
    if (trimmed[i + 1U] != '\0' && !is_space_u8((unsigned char)trimmed[i + 1U])) {
        return false;
    }
    info_entity__copy_slice(out_name, name_cap, trimmed, i);
    *out_kind = INFO_ENT_BLOCK;
    return true;
}

typedef struct {
    bool active;
    uint32_t indent;
    uint32_t start_line;
    uint32_t last_nonempty_line;
    info_entity_kind_t kind;
    char name[INFO_ENTITY_NAME_CAP];
    char sig[INFO_ENTITY_SIG_CAP];
} ind_frame_t;

static bool flush_ind_frame(emit_ctx_t *ctx, const line_map_t *lm, ind_frame_t *fr) {
    if (!fr->active) {
        return true;
    }
    uint32_t el =
        (fr->last_nonempty_line >= fr->start_line) ? fr->last_nonempty_line : fr->start_line;
    size_t boff = lm->starts[fr->start_line];
    size_t bend = lm->starts[el + 1U];
    fr->active = false;
    return emit_entity(ctx, fr->name, fr->sig, fr->start_line, el, boff,
                       (bend >= boff) ? (bend - boff) : 0U, fr->kind);
}

static bool extract_indent(emit_ctx_t *ctx, const line_map_t *lm) {
    ind_lang_t lang = detect_ind_lang(ctx->rel_path);
    ind_frame_t stack[2];
    uint32_t sp = 0U;
    memset(stack, 0, sizeof(stack));

    for (uint32_t ln = 1U; ln <= lm->n_lines; ln++) {
        size_t s = lm->starts[ln];
        size_t e = lm->starts[ln + 1U];
        size_t llen = e - s;
        if (llen > 0U && ctx->buf[e - 1U] == (uint8_t)'\n') {
            llen--;
        }
        bool blank = false;
        uint32_t ind = line_indent(ctx->buf + s, llen, &blank);
        if (blank) {
            continue;
        }
        size_t tpos = 0U;
        while (tpos < llen &&
               (ctx->buf[s + tpos] == (uint8_t)' ' || ctx->buf[s + tpos] == (uint8_t)'\t')) {
            tpos++;
        }
        size_t tlen = llen - tpos;
        if (tlen > 0U && ctx->buf[s + tpos + tlen - 1U] == (uint8_t)'\r') {
            tlen--;
        }
        char trimmed[512];
        info_entity__copy_slice(trimmed, sizeof(trimmed), (const char *)(ctx->buf + s + tpos),
                                tlen);
        bool is_cmt = (lang == IND_LANG_LEAN)
                          ? (strncmp(trimmed, "--", 2U) == 0 || strncmp(trimmed, "/-", 2U) == 0)
                          : (trimmed[0] == '#');
        if (is_cmt) {
            continue;
        }

        char nm[INFO_ENTITY_NAME_CAP];
        info_entity_kind_t kind = INFO_ENT_BLOCK;
        bool is_end = false;
        bool is_opener = parse_indent_opener(lang, trimmed, ind, nm, sizeof(nm), &kind, &is_end);

        if (lang == IND_LANG_LEAN) {
            if (is_opener || is_end) {
                while (sp > 0U && ind <= stack[sp - 1U].indent) {
                    if (!flush_ind_frame(ctx, lm, &stack[sp - 1U])) {
                        return false;
                    }
                    sp--;
                }
            }
        } else {
            while (sp > 0U && ind <= stack[sp - 1U].indent) {
                if (!flush_ind_frame(ctx, lm, &stack[sp - 1U])) {
                    return false;
                }
                sp--;
            }
        }

        if (is_opener && sp < 2U) {
            if (sp > 0U) {
                stack[sp - 1U].last_nonempty_line = ln;
            }
            if (sp == 0U || (lang == IND_LANG_PY && stack[0].kind == INFO_ENT_TYPE) ||
                (lang == IND_LANG_LEAN && stack[0].kind == INFO_ENT_SECTION)) {
                ind_frame_t *fr = &stack[sp++];
                memset(fr, 0, sizeof(*fr));
                fr->active = true;
                fr->indent = ind;
                fr->start_line = ln;
                fr->last_nonempty_line = ln;
                fr->kind = kind;
                info_entity__copy_cstr(fr->name, sizeof(fr->name), nm);
                collapse_ws_copy(fr->sig, sizeof(fr->sig), (const uint8_t *)trimmed,
                                 strlen(trimmed));
                continue;
            }
        }

        for (uint32_t k = 0U; k < sp; k++) {
            stack[k].last_nonempty_line = ln;
        }
    }

    while (sp > 0U) {
        if (!flush_ind_frame(ctx, lm, &stack[sp - 1U])) {
            return false;
        }
        sp--;
    }
    return true;
}

/* ============================================================================
 * Topology 3: HEADING / Hunk extractor (Markdown / RST / TXT / Unified Diff)
 * ============================================================================ */

static bool is_diff_content(const char *rel_path, const uint8_t *buf, size_t len) {
    const char *ext = path_ext(rel_path);
    if (eq_ci(ext, ".diff") || eq_ci(ext, ".patch")) {
        return true;
    }
    return starts_with_u8(buf, len, 0U, "diff --git ");
}

static bool extract_heading_or_hunk(emit_ctx_t *ctx, const line_map_t *lm) {
    if (lm->n_lines == 0U) {
        return true;
    }
    bool is_diff = is_diff_content(ctx->rel_path, ctx->buf, ctx->len);
    bool in_fence = false;
    char fence_ch = '`';
    size_t fence_len = 0U;

    bool have_cur = false;
    uint32_t cur_start = 1U;
    uint32_t cur_last = 1U;
    info_entity_kind_t cur_kind = is_diff ? INFO_ENT_HUNK : INFO_ENT_SECTION;
    char cur_name[INFO_ENTITY_NAME_CAP];
    char cur_sig[INFO_ENTITY_SIG_CAP];
    char cur_diff_file[INFO_ENTITY_NAME_CAP];
    cur_name[0] = '\0';
    cur_sig[0] = '\0';
    cur_diff_file[0] = '\0';

    for (uint32_t ln = 1U; ln <= lm->n_lines; ln++) {
        size_t s = lm->starts[ln];
        size_t e = lm->starts[ln + 1U];
        size_t llen = e - s;
        if (llen > 0U && ctx->buf[e - 1U] == (uint8_t)'\n') {
            llen--;
        }
        if (llen > 0U && ctx->buf[s + llen - 1U] == (uint8_t)'\r') {
            llen--;
        }
        char line[512];
        info_entity__copy_slice(line, sizeof(line), (const char *)(ctx->buf + s), llen);

        if (is_diff) {
            if (strncmp(line, "diff --git ", 11U) == 0) {
                if (have_cur && cur_kind == INFO_ENT_HUNK) {
                    size_t bo = lm->starts[cur_start];
                    size_t be = lm->starts[cur_last + 1U];
                    if (!emit_entity(ctx, cur_name, cur_sig, cur_start, cur_last, bo, be - bo,
                                     cur_kind)) {
                        return false;
                    }
                    have_cur = false;
                }
                const char *bpos = strstr(line + 11U, " b/");
                if (bpos != NULL) {
                    info_entity__copy_cstr(cur_diff_file, sizeof(cur_diff_file), bpos + 3);
                } else {
                    info_entity__copy_cstr(cur_diff_file, sizeof(cur_diff_file), line + 11U);
                }
                continue;
            }
            if (strncmp(line, "@@ ", 3U) == 0) {
                if (have_cur) {
                    size_t bo = lm->starts[cur_start];
                    size_t be = lm->starts[cur_last + 1U];
                    if (!emit_entity(ctx, cur_name, cur_sig, cur_start, cur_last, bo, be - bo,
                                     cur_kind)) {
                        return false;
                    }
                }
                have_cur = true;
                cur_start = ln;
                cur_last = ln;
                cur_kind = INFO_ENT_HUNK;
                if (cur_diff_file[0] != '\0') {
                    snprintf(cur_name, sizeof(cur_name), "%s@L%" PRIu32, cur_diff_file, ln);
                } else {
                    snprintf(cur_name, sizeof(cur_name), "hunk_L%" PRIu32, ln);
                }
                info_entity__copy_cstr(cur_sig, sizeof(cur_sig), line);
                continue;
            }
            if (have_cur) {
                cur_last = ln;
            }
            continue;
        }

        size_t p = 0U;
        while (p < 3U && line[p] == ' ') {
            p++;
        }
        if (line[p] == '`' || line[p] == '~') {
            char ch = line[p];
            size_t run = 0U;
            while (line[p + run] == ch) {
                run++;
            }
            if (run >= 3U) {
                if (!in_fence) {
                    in_fence = true;
                    fence_ch = ch;
                    fence_len = run;
                } else if (ch == fence_ch && run >= fence_len) {
                    in_fence = false;
                }
                if (have_cur) {
                    cur_last = ln;
                }
                continue;
            }
        }

        if (!in_fence && line[0] == '#') {
            size_t h = 0U;
            while (h < 6U && line[h] == '#') {
                h++;
            }
            if (h >= 1U && h <= 6U && (line[h] == ' ' || line[h] == '\t')) {
                if (have_cur) {
                    size_t bo = lm->starts[cur_start];
                    size_t be = lm->starts[cur_last + 1U];
                    if (!emit_entity(ctx, cur_name, cur_sig, cur_start, cur_last, bo, be - bo,
                                     INFO_ENT_SECTION)) {
                        return false;
                    }
                }
                const char *title = line + h;
                while (*title == ' ' || *title == '\t') {
                    title++;
                }
                have_cur = true;
                cur_start = ln;
                cur_last = ln;
                cur_kind = INFO_ENT_SECTION;
                info_entity__copy_cstr(cur_name, sizeof(cur_name),
                                       (*title != '\0') ? title : "section");
                info_entity__copy_cstr(cur_sig, sizeof(cur_sig), line);
                continue;
            }
        }
        if (have_cur && line[0] != '\0') {
            cur_last = ln;
        }
    }

    if (have_cur) {
        size_t bo = lm->starts[cur_start];
        size_t be = lm->starts[cur_last + 1U];
        return emit_entity(ctx, cur_name, cur_sig, cur_start, cur_last, bo, be - bo, cur_kind);
    }
    if (!is_diff && ctx->len > 0U) {
        const char *bname = info_entity__path_basename(ctx->rel_path);
        return emit_entity(ctx, bname, bname, 1U, lm->n_lines, 0U, ctx->len, INFO_ENT_SECTION);
    }
    return true;
}

/* ============================================================================
 * Public Extraction
 * ============================================================================ */

bool info_entity_extract_buf(const char *rel_path, const uint8_t *buf, size_t len,
                             info_topo_t topo_hint, info_entity_index_t *idx) {
    if (rel_path == NULL || idx == NULL || (len > 0U && buf == NULL)) {
        return false;
    }
    if (len == 0U || len > INFO_ENTITY_MAX_FILE_BYTES || !info_entity__is_text_blob(buf, len)) {
        return true;
    }
    info_topo_t topo =
        (topo_hint == INFO_TOPO_AUTO) ? detect_topology(rel_path, buf, len) : topo_hint;
    if (idx->graph_ready) {
        invalidate_graph(idx);
    }
    uint32_t fi = 0U;
    if (!add_file_slot(idx, rel_path, buf, len, topo, &fi)) {
        return false;
    }
    line_map_t lm;
    if (!line_map_build(idx->files[fi].buf, idx->files[fi].len, &lm)) {
        return false;
    }
    emit_ctx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.idx = idx;
    ctx.rel_path = idx->files[fi].path;
    ctx.file_idx = fi;
    ctx.buf = idx->files[fi].buf;
    ctx.len = idx->files[fi].len;
    ctx.topo = topo;

    bool ok = false;
    if (topo == INFO_TOPO_BRACE) {
        ok = extract_brace(&ctx, &lm);
    } else if (topo == INFO_TOPO_INDENT) {
        ok = extract_indent(&ctx, &lm);
    } else {
        ok = extract_heading_or_hunk(&ctx, &lm);
    }
    free(ctx.norm_scratch);
    free(lm.starts);
    return ok;
}

/* ============================================================================
 * Entity Diff
 * ============================================================================ */

void info_entity_diff_free(info_entity_diff_t *d) {
    if (d == NULL) {
        return;
    }
    free(d->items);
    memset(d, 0, sizeof(*d));
}

static uint64_t hash_ent_key(const info_entity_t *e) {
    uint64_t h = flow_fnv1a64_bytes(e->path, strlen(e->path));
    h ^= flow_fnv1a64_bytes(e->name, strlen(e->name)) * UINT64_C(0x9E3779B97F4A7C15);
    h ^= (uint64_t)e->kind * UINT64_C(0xBF58476D1CE4E5B9);
    return h;
}

static int cmp_diff_item(const void *pa, const void *pb) {
    const info_entity_diff_item_t *a = (const info_entity_diff_item_t *)pa;
    const info_entity_diff_item_t *b = (const info_entity_diff_item_t *)pb;
    const char *ap = (a->path[0] != '\0') ? a->path : a->old_path;
    const char *bp = (b->path[0] != '\0') ? b->path : b->old_path;
    int pc = strcmp(ap, bp);
    if (pc != 0) {
        return pc;
    }
    uint32_t al = (a->start_line != 0U) ? a->start_line : a->old_start_line;
    uint32_t bl = (b->start_line != 0U) ? b->start_line : b->old_start_line;
    if (al != bl) {
        return (al < bl) ? -1 : 1;
    }
    if (a->kind != b->kind) {
        return (a->kind < b->kind) ? -1 : 1;
    }
    return strcmp(a->name, b->name);
}

static bool push_diff_item(info_entity_diff_t *d, uint32_t *cap,
                           const info_entity_diff_item_t *it) {
    info_entity_diff_item_t *ni = (info_entity_diff_item_t *)info_entity__grow_array(
        d->items, cap, d->count + 1U, sizeof(*d->items), INFO_ENTITY_MAX_ENTITIES * 2U);
    if (ni == NULL) {
        return false;
    }
    d->items = ni;
    d->items[d->count++] = *it;
    return true;
}

static void fill_diff_new(info_entity_diff_item_t *it, info_entity_diff_kind_t k,
                          const info_entity_t *e) {
    memset(it, 0, sizeof(*it));
    it->kind = k;
    it->ent_kind = e->kind;
    info_entity__copy_cstr(it->path, sizeof(it->path), e->path);
    info_entity__copy_cstr(it->name, sizeof(it->name), e->name);
    it->start_line = e->start_line;
    it->end_line = e->end_line;
    it->delta_bytes = (int64_t)e->byte_len;
}

static void fill_diff_old(info_entity_diff_item_t *it, const info_entity_t *e) {
    memset(it, 0, sizeof(*it));
    it->kind = INFO_EDIFF_REMOVED;
    it->ent_kind = e->kind;
    info_entity__copy_cstr(it->old_path, sizeof(it->old_path), e->path);
    info_entity__copy_cstr(it->old_name, sizeof(it->old_name), e->name);
    it->old_start_line = e->start_line;
    it->old_end_line = e->end_line;
    it->delta_bytes = -(int64_t)e->byte_len;
}

static void fill_diff_pair(info_entity_diff_item_t *it, info_entity_diff_kind_t k,
                           const info_entity_t *ea, const info_entity_t *eb) {
    memset(it, 0, sizeof(*it));
    it->kind = k;
    it->ent_kind = eb->kind;
    info_entity__copy_cstr(it->path, sizeof(it->path), eb->path);
    info_entity__copy_cstr(it->old_path, sizeof(it->old_path), ea->path);
    info_entity__copy_cstr(it->name, sizeof(it->name), eb->name);
    info_entity__copy_cstr(it->old_name, sizeof(it->old_name), ea->name);
    it->start_line = eb->start_line;
    it->end_line = eb->end_line;
    it->old_start_line = ea->start_line;
    it->old_end_line = ea->end_line;
    it->delta_bytes = (int64_t)eb->byte_len - (int64_t)ea->byte_len;
}

bool info_entity_diff_indices(const info_entity_index_t *a, const info_entity_index_t *b,
                              info_entity_diff_t *out) {
    if (a == NULL || b == NULL || out == NULL) {
        return false;
    }
    memset(out, 0, sizeof(*out));
    uint32_t na = a->count;
    uint32_t nb = b->count;
    size_t na_alloc = (na > 0U) ? (size_t)na : 1U;
    size_t nb_alloc = (nb > 0U) ? (size_t)nb : 1U;
    bool *used_a = (bool *)calloc(na_alloc, sizeof(bool));
    bool *used_b = (bool *)calloc(nb_alloc, sizeof(bool));
    uint32_t hsz = next_pow2_u32((nb > 0U ? nb : 1U) * 2U);
    uint32_t hmask = hsz - 1U;
    uint32_t *heads = (uint32_t *)malloc((size_t)hsz * sizeof(uint32_t));
    uint32_t *nexts = (uint32_t *)malloc(nb_alloc * sizeof(uint32_t));
    if (used_a == NULL || used_b == NULL || heads == NULL || nexts == NULL) {
        free(used_a);
        free(used_b);
        free(heads);
        free(nexts);
        return false;
    }
    for (uint32_t i = 0U; i < hsz; i++) {
        heads[i] = UINT32_MAX;
    }
    for (uint32_t j = 0U; j < nb; j++) {
        uint32_t slot = (uint32_t)(hash_ent_key(&b->entities[j]) & (uint64_t)hmask);
        nexts[j] = heads[slot];
        heads[slot] = j;
    }

    uint32_t dcap = 0U;
    bool ok = true;
    for (uint32_t i = 0U; i < na && ok; i++) {
        const info_entity_t *ea = &a->entities[i];
        uint32_t slot = (uint32_t)(hash_ent_key(ea) & (uint64_t)hmask);
        uint32_t best = UINT32_MAX;
        for (uint32_t j = heads[slot]; j != UINT32_MAX; j = nexts[j]) {
            if (used_b[j]) {
                continue;
            }
            const info_entity_t *eb = &b->entities[j];
            if (eb->kind == ea->kind && strcmp(eb->path, ea->path) == 0 &&
                strcmp(eb->name, ea->name) == 0) {
                if (eb->raw_fnv64 == ea->raw_fnv64) {
                    best = j;
                    break;
                }
                if (best == UINT32_MAX) {
                    best = j;
                }
            }
        }
        if (best != UINT32_MAX) {
            used_a[i] = true;
            used_b[best] = true;
            const info_entity_t *eb = &b->entities[best];
            if (ea->raw_fnv64 == eb->raw_fnv64) {
                out->unchanged_count++;
            } else {
                info_entity_diff_item_t it;
                info_entity_diff_kind_t k = (ea->norm_fnv64 == eb->norm_fnv64)
                                                ? INFO_EDIFF_MOD_COSMETIC
                                                : INFO_EDIFF_MOD_SEMANTIC;
                fill_diff_pair(&it, k, ea, eb);
                ok = push_diff_item(out, &dcap, &it);
                if (k == INFO_EDIFF_MOD_COSMETIC) {
                    out->mod_cosmetic_count++;
                } else {
                    out->mod_semantic_count++;
                }
            }
        }
    }

    for (uint32_t i = 0U; i < hsz; i++) {
        heads[i] = UINT32_MAX;
    }
    for (uint32_t j = 0U; j < nb; j++) {
        if (!used_b[j] && b->entities[j].byte_len >= ENT_MIN_MOVE_BYTES) {
            uint32_t slot = (uint32_t)(b->entities[j].norm_fnv64 & (uint64_t)hmask);
            nexts[j] = heads[slot];
            heads[slot] = j;
        }
    }
    for (uint32_t i = 0U; i < na && ok; i++) {
        if (used_a[i] || a->entities[i].byte_len < ENT_MIN_MOVE_BYTES) {
            continue;
        }
        const info_entity_t *ea = &a->entities[i];
        uint32_t slot = (uint32_t)(ea->norm_fnv64 & (uint64_t)hmask);
        for (uint32_t j = heads[slot]; j != UINT32_MAX; j = nexts[j]) {
            if (!used_b[j] && b->entities[j].norm_fnv64 == ea->norm_fnv64 &&
                b->entities[j].kind == ea->kind) {
                used_a[i] = true;
                used_b[j] = true;
                info_entity_diff_item_t it;
                fill_diff_pair(&it, INFO_EDIFF_MOVED_RENAMED, ea, &b->entities[j]);
                ok = push_diff_item(out, &dcap, &it);
                out->moved_renamed_count++;
                break;
            }
        }
    }

    for (uint32_t i = 0U; i < na && ok; i++) {
        if (!used_a[i]) {
            info_entity_diff_item_t it;
            fill_diff_old(&it, &a->entities[i]);
            ok = push_diff_item(out, &dcap, &it);
            out->removed_count++;
        }
    }
    for (uint32_t j = 0U; j < nb && ok; j++) {
        if (!used_b[j]) {
            info_entity_diff_item_t it;
            fill_diff_new(&it, INFO_EDIFF_ADDED, &b->entities[j]);
            ok = push_diff_item(out, &dcap, &it);
            out->added_count++;
        }
    }

    free(used_a);
    free(used_b);
    free(heads);
    free(nexts);
    if (!ok) {
        info_entity_diff_free(out);
        return false;
    }
    if (out->count > 1U) {
        qsort(out->items, out->count, sizeof(*out->items), cmp_diff_item);
    }
    out->epistemic_state = INFO_EPIST_EXACT;
    return true;
}

/* ============================================================================
 * Impact Graph (CSR caller->callee, reverse callee->caller, inverted tokens)
 * ============================================================================ */

typedef struct {
    uint32_t from;
    uint32_t to;
} edge_pair_t;

typedef struct {
    uint64_t hash;
    uint32_t eid;
} tok_post_t;

static int cmp_tok_post(const void *pa, const void *pb) {
    const tok_post_t *a = (const tok_post_t *)pa;
    const tok_post_t *b = (const tok_post_t *)pb;
    if (a->hash != b->hash) {
        return (a->hash < b->hash) ? -1 : 1;
    }
    return (a->eid < b->eid) ? -1 : ((a->eid > b->eid) ? 1 : 0);
}

static bool build_csr_from_edges(uint32_t n_nodes, const edge_pair_t *edges, uint32_t n_edges,
                                 bool reverse, uint32_t **out_off, uint32_t **out_dst) {
    size_t dst_alloc = (n_edges > 0U) ? (size_t)n_edges : 1U;
    uint32_t *off = (uint32_t *)calloc((size_t)n_nodes + 1U, sizeof(uint32_t));
    uint32_t *dst = (uint32_t *)malloc(dst_alloc * sizeof(uint32_t));
    if (off == NULL || dst == NULL) {
        free(off);
        free(dst);
        return false;
    }
    for (uint32_t i = 0U; i < n_edges; i++) {
        uint32_t u = reverse ? edges[i].to : edges[i].from;
        off[u + 1U]++;
    }
    for (uint32_t i = 0U; i < n_nodes; i++) {
        off[i + 1U] += off[i];
    }
    uint32_t *cur = (uint32_t *)malloc(((size_t)n_nodes + 1U) * sizeof(uint32_t));
    if (cur == NULL) {
        free(off);
        free(dst);
        return false;
    }
    memcpy(cur, off, ((size_t)n_nodes + 1U) * sizeof(uint32_t));
    for (uint32_t i = 0U; i < n_edges; i++) {
        uint32_t u = reverse ? edges[i].to : edges[i].from;
        uint32_t v = reverse ? edges[i].from : edges[i].to;
        dst[cur[u]++] = v;
    }
    free(cur);
    *out_off = off;
    *out_dst = dst;
    return true;
}

static bool is_code_caller_kind(info_entity_kind_t k) {
    return k == INFO_ENT_FN || k == INFO_ENT_TYPE || k == INFO_ENT_RULE || k == INFO_ENT_BLOCK;
}

bool info_entity_build_graph(info_entity_index_t *idx) {
    if (idx == NULL) {
        return false;
    }
    invalidate_graph(idx);
    uint32_t n = idx->count;
    if (n == 0U) {
        idx->graph_ready = true;
        return true;
    }

    uint32_t hsz = next_pow2_u32(n * 2U);
    uint32_t hmask = hsz - 1U;
    uint32_t *heads = (uint32_t *)malloc((size_t)hsz * sizeof(uint32_t));
    uint32_t *nexts = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
    uint32_t *seen_gen = (uint32_t *)calloc(n, sizeof(uint32_t));
    if (heads == NULL || nexts == NULL || seen_gen == NULL) {
        free(heads);
        free(nexts);
        free(seen_gen);
        return false;
    }
    for (uint32_t i = 0U; i < hsz; i++) {
        heads[i] = UINT32_MAX;
    }
    for (uint32_t i = 0U; i < n; i++) {
        nexts[i] = UINT32_MAX;
        const info_entity_t *e = &idx->entities[i];
        if ((e->kind != INFO_ENT_FN && e->kind != INFO_ENT_TYPE) || strcmp(e->name, "main") == 0) {
            continue;
        }
        size_t nl = strlen(e->name);
        if (nl < INFO_ENT_MIN_IDENT || nl > INFO_ENT_MAX_IDENT) {
            continue;
        }
        uint64_t h = flow_fnv1a64_bytes(e->name, nl);
        uint32_t slot = (uint32_t)(h & (uint64_t)hmask);
        nexts[i] = heads[slot];
        heads[slot] = i;
    }

    edge_pair_t *edges = NULL;
    uint32_t edge_n = 0U;
    uint32_t edge_cap = 0U;
    tok_post_t *posts = NULL;
    uint32_t post_n = 0U;
    uint32_t post_cap = 0U;
    uint32_t max_edges = n * 64U;
    if (max_edges < 4096U) {
        max_edges = 4096U;
    }
    uint32_t max_posts = n * 128U;
    if (max_posts < 8192U) {
        max_posts = 8192U;
    }

    bool ok = true;
    uint32_t gen = 0U;
    for (uint32_t eid = 0U; eid < n && ok; eid++) {
        const info_entity_t *e = &idx->entities[eid];
        if (e->file_idx >= idx->file_count) {
            continue;
        }
        const info_entity_file_t *f = &idx->files[e->file_idx];
        if (e->byte_off > f->len || e->byte_len > f->len - e->byte_off) {
            continue;
        }
        const uint8_t *body = f->buf + e->byte_off;
        size_t blen = e->byte_len;
        bool is_caller = is_code_caller_kind(e->kind);
        bool in_lc = false;
        bool in_bc = false;
        bool in_dq = false;
        bool in_sq = false;
        bool esc = false;
        bool hash_cmt = (e->topo == INFO_TOPO_INDENT);
        gen++;
        if (gen == 0U) {
            memset(seen_gen, 0, (size_t)n * sizeof(uint32_t));
            gen = 1U;
        }

        for (size_t i = 0U; i < blen && ok; i++) {
            uint8_t c = body[i];
            if (is_caller) {
                if (in_lc) {
                    if (c == (uint8_t)'\n') {
                        in_lc = false;
                    }
                    continue;
                }
                if (in_bc) {
                    if (c == (uint8_t)'*' && i + 1U < blen && body[i + 1U] == (uint8_t)'/') {
                        in_bc = false;
                        i++;
                    }
                    continue;
                }
                if (in_dq || in_sq) {
                    if (esc) {
                        esc = false;
                    } else if (c == (uint8_t)'\\') {
                        esc = true;
                    } else if ((in_dq && c == (uint8_t)'"') || (in_sq && c == (uint8_t)'\'')) {
                        in_dq = false;
                        in_sq = false;
                    }
                    continue;
                }
                if (c == (uint8_t)'/' && i + 1U < blen) {
                    if (body[i + 1U] == (uint8_t)'/') {
                        in_lc = true;
                        i++;
                        continue;
                    }
                    if (body[i + 1U] == (uint8_t)'*') {
                        in_bc = true;
                        i++;
                        continue;
                    }
                }
                if (hash_cmt && c == (uint8_t)'#') {
                    in_lc = true;
                    continue;
                }
                if (c == (uint8_t)'"') {
                    in_dq = true;
                    continue;
                }
                if (c == (uint8_t)'\'') {
                    in_sq = true;
                    continue;
                }
            }
            if (!is_ident_start_u8((unsigned char)c)) {
                continue;
            }
            size_t ts = i;
            while (i + 1U < blen && is_ident_cont_u8((unsigned char)body[i + 1U])) {
                i++;
            }
            size_t tlen = i - ts + 1U;
            if (tlen < INFO_ENT_MIN_IDENT || tlen > INFO_ENT_MAX_IDENT) {
                continue;
            }
            uint64_t h = flow_fnv1a64_bytes(body + ts, tlen);
            if (post_n < max_posts) {
                tok_post_t *np = (tok_post_t *)info_entity__grow_array(
                    posts, &post_cap, post_n + 1U, sizeof(*posts), max_posts);
                if (np == NULL) {
                    ok = false;
                    break;
                }
                posts = np;
                posts[post_n].hash = h;
                posts[post_n].eid = eid;
                post_n++;
            }
            if (!is_caller) {
                continue;
            }
            uint32_t slot = (uint32_t)(h & (uint64_t)hmask);
            for (uint32_t callee = heads[slot]; callee != UINT32_MAX; callee = nexts[callee]) {
                if (callee == eid || seen_gen[callee] == gen) {
                    continue;
                }
                const info_entity_t *ce = &idx->entities[callee];
                const char *cname = ce->name;
                if (strlen(cname) == tlen && memcmp(cname, body + ts, tlen) == 0) {
                    if (strncmp(ce->sig, "static ", 7U) == 0 && e->file_idx != ce->file_idx) {
                        continue;
                    }
                    seen_gen[callee] = gen;
                    if (edge_n < max_edges) {
                        edge_pair_t *ne = (edge_pair_t *)info_entity__grow_array(
                            edges, &edge_cap, edge_n + 1U, sizeof(*edges), max_edges);
                        if (ne == NULL) {
                            ok = false;
                            break;
                        }
                        edges = ne;
                        edges[edge_n].from = eid;
                        edges[edge_n].to = callee;
                        edge_n++;
                    }
                }
            }
        }
    }

    free(heads);
    free(nexts);
    free(seen_gen);

    if (ok) {
        ok = build_csr_from_edges(n, edges, edge_n, false, &idx->fwd_off, &idx->fwd_dst) &&
             build_csr_from_edges(n, edges, edge_n, true, &idx->rev_off, &idx->rev_dst);
        idx->fwd_edge_count = edge_n;
        idx->rev_edge_count = edge_n;
    }
    free(edges);

    if (ok && post_n > 0U) {
        qsort(posts, post_n, sizeof(*posts), cmp_tok_post);
        uint32_t uniq_h = 0U;
        uint32_t uniq_p = 0U;
        for (uint32_t i = 0U; i < post_n; i++) {
            if (i == 0U || posts[i].hash != posts[i - 1U].hash) {
                uniq_h++;
                uniq_p++;
            } else if (posts[i].eid != posts[i - 1U].eid) {
                uniq_p++;
            }
        }
        uint64_t *th = (uint64_t *)malloc((size_t)uniq_h * sizeof(uint64_t));
        uint32_t *to = (uint32_t *)malloc(((size_t)uniq_h + 1U) * sizeof(uint32_t));
        uint32_t *te = (uint32_t *)malloc((size_t)uniq_p * sizeof(uint32_t));
        if (th == NULL || to == NULL || te == NULL) {
            free(th);
            free(to);
            free(te);
            ok = false;
        } else {
            uint32_t hi = 0U;
            uint32_t pi = 0U;
            for (uint32_t i = 0U; i < post_n; i++) {
                if (i == 0U || posts[i].hash != posts[i - 1U].hash) {
                    if (i > 0U) {
                        hi++;
                    }
                    th[hi] = posts[i].hash;
                    to[hi] = pi;
                    te[pi++] = posts[i].eid;
                } else if (posts[i].eid != posts[i - 1U].eid) {
                    te[pi++] = posts[i].eid;
                }
            }
            to[uniq_h] = pi;
            idx->tok_hashes = th;
            idx->tok_off = to;
            idx->tok_eids = te;
            idx->tok_count = uniq_h;
            idx->tok_post_count = pi;
        }
    }
    free(posts);
    if (!ok) {
        invalidate_graph(idx);
        return false;
    }
    idx->graph_ready = true;
    return true;
}

void info_entity_impact_free(info_impact_result_t *r) {
    if (r == NULL) {
        return;
    }
    free(r->defs);
    free(r->hits);
    memset(r, 0, sizeof(*r));
}

static bool match_symbol_def(const char *ent_name, const char *sym) {
    if (strcmp(ent_name, sym) == 0) {
        return true;
    }
    size_t el = strlen(ent_name);
    size_t sl = strlen(sym);
    if (el > sl + 1U && strcmp(ent_name + el - sl, sym) == 0 && ent_name[el - sl - 1U] == '.') {
        return true;
    }
    if (el > sl + 2U && strcmp(ent_name + el - sl, sym) == 0 && ent_name[el - sl - 1U] == ':' &&
        ent_name[el - sl - 2U] == ':') {
        return true;
    }
    return false;
}

static int cmp_impact_hit(const void *pa, const void *pb) {
    const info_impact_hit_t *a = (const info_impact_hit_t *)pa;
    const info_impact_hit_t *b = (const info_impact_hit_t *)pb;
    if (a->hop != b->hop) {
        return (a->hop < b->hop) ? -1 : 1;
    }
    int pc = strcmp(a->path, b->path);
    if (pc != 0) {
        return pc;
    }
    return (a->start_line < b->start_line) ? -1 : ((a->start_line > b->start_line) ? 1 : 0);
}

bool info_entity_impact(const info_entity_index_t *idx, const char *symbol, uint32_t max_hops,
                        info_impact_result_t *out) {
    if (idx == NULL || symbol == NULL || symbol[0] == '\0' || out == NULL || !idx->graph_ready) {
        return false;
    }
    memset(out, 0, sizeof(*out));
    info_entity__copy_cstr(out->target, sizeof(out->target), symbol);
    uint32_t hops = (max_hops == 0U) ? 2U : ((max_hops > 3U) ? 3U : max_hops);
    uint32_t n = idx->count;
    if (n == 0U) {
        out->epistemic_state = INFO_EPIST_ABSENT;
        return true;
    }

    uint32_t *visited = (uint32_t *)calloc(n, sizeof(uint32_t));
    uint32_t *queue = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
    uint32_t *qhop = (uint32_t *)malloc((size_t)n * sizeof(uint32_t));
    bool ok = (visited != NULL && queue != NULL && qhop != NULL);
    if (!ok) {
        free(visited);
        free(queue);
        free(qhop);
        return false;
    }

    uint32_t def_cap = 0U;
    uint32_t qh = 0U;
    uint32_t qt = 0U;
    for (uint32_t i = 0U; i < n && ok; i++) {
        const info_entity_t *e = &idx->entities[i];
        if (!is_code_caller_kind(e->kind)) {
            continue;
        }
        if (match_symbol_def(e->name, symbol)) {
            info_entity_t *nd = (info_entity_t *)info_entity__grow_array(
                out->defs, &def_cap, out->def_count + 1U, sizeof(*out->defs), n);
            if (nd == NULL) {
                ok = false;
                break;
            }
            out->defs = nd;
            out->defs[out->def_count++] = *e;
            visited[i] = 1U;
            queue[qt] = i;
            qhop[qt] = 0U;
            qt++;
        }
    }

    if (ok && out->def_count == 0U) {
        out->epistemic_state = INFO_EPIST_ABSENT;
    } else if (ok) {
        uint32_t hit_cap = 0U;
        while (qh < qt && ok) {
            uint32_t u = queue[qh];
            uint32_t h = qhop[qh];
            qh++;
            if (h >= hops || strcmp(idx->entities[u].name, "main") == 0) {
                continue;
            }
            uint32_t beg = idx->rev_off[u];
            uint32_t end = idx->rev_off[u + 1U];
            for (uint32_t k = beg; k < end; k++) {
                uint32_t caller = idx->rev_dst[k];
                if (visited[caller] != 0U) {
                    continue;
                }
                visited[caller] = 1U;
                info_impact_hit_t *nh = (info_impact_hit_t *)info_entity__grow_array(
                    out->hits, &hit_cap, out->hit_count + 1U, sizeof(*out->hits), n);
                if (nh == NULL) {
                    ok = false;
                    break;
                }
                out->hits = nh;
                const info_entity_t *ce = &idx->entities[caller];
                info_impact_hit_t *hit = &out->hits[out->hit_count++];
                memset(hit, 0, sizeof(*hit));
                hit->entity_idx = caller;
                hit->hop = h + 1U;
                info_entity__copy_cstr(hit->path, sizeof(hit->path), ce->path);
                info_entity__copy_cstr(hit->name, sizeof(hit->name), ce->name);
                hit->start_line = ce->start_line;
                hit->end_line = ce->end_line;
                info_entity__copy_cstr(hit->via_name, sizeof(hit->via_name), idx->entities[u].name);
                queue[qt] = caller;
                qhop[qt] = h + 1U;
                qt++;
            }
        }
        if (ok) {
            if (out->hit_count > 1U) {
                qsort(out->hits, out->hit_count, sizeof(*out->hits), cmp_impact_hit);
            }
            out->epistemic_state = INFO_EPIST_EXACT;
        }
    }

    free(visited);
    free(queue);
    free(qhop);
    if (!ok) {
        info_entity_impact_free(out);
    }
    return ok;
}

/* ============================================================================
 * Doc/Git 2-Hop Concept Search + INFO CMI Reranking
 * ============================================================================ */

void info_entity_concept_free(info_concept_result_t *r) {
    if (r == NULL) {
        return;
    }
    free(r->hits);
    free(r->rendered_text);
    memset(r, 0, sizeof(*r));
}

static bool is_stopword(const char *w) {
    static const char *const k_stop[] = {
        "the",    "and",   "for",  "with",  "how",   "what", "from",  "that",  "this", "into",
        "does",   "are",   "was",  "not",   "but",   "use",  "via",   "can",   "all",  "get",
        "set",    "has",   "have", "when",  "where", "who",  "why",   "which", "will", "would",
        "should", "could", "may",  "might", "about", "over", "under", "also",  "only", "than",
        "then",   "its",   "our",  "your",  "their", "been", "being", "were",  "one",  "two",
        "new",    "add",   "fix",  "ref",   "src",   "out",  "var",   NULL};
    for (size_t i = 0U; k_stop[i] != NULL; i++) {
        if (strcmp(w, k_stop[i]) == 0) {
            return true;
        }
    }
    return false;
}

static void stem_word(const char *in, char *out, size_t cap) {
    size_t len = strlen(in);
    info_entity__copy_slice(out, cap, in, len);
    if (len < 5U) {
        return;
    }
    static const char *const k_suf[] = {"ation", "ition", "ment", "ness", "tion", "sion", "ence",
                                        "ance",  "able",  "ible", "ing",  "ers",  "al",   "ed",
                                        "er",    "es",    "ly",   "ty",   NULL};
    if (len > 5U && strcmp(out + len - 3U, "ies") == 0) {
        out[len - 3U] = 'y';
        out[len - 2U] = '\0';
        return;
    }
    for (size_t i = 0U; k_suf[i] != NULL; i++) {
        size_t sl = strlen(k_suf[i]);
        if (len > sl + 3U && strcmp(out + len - sl, k_suf[i]) == 0) {
            out[len - sl] = '\0';
            return;
        }
    }
    if (len > 4U && out[len - 1U] == 's' && out[len - 2U] != 's') {
        out[len - 1U] = '\0';
    }
}

static bool terms_match(const char *a, const char *astem, const char *b, const char *bstem) {
    if (strcmp(a, b) == 0) {
        return true;
    }
    size_t asl = strlen(astem);
    size_t bsl = strlen(bstem);
    if (asl >= 4U && asl == bsl && strcmp(astem, bstem) == 0) {
        return true;
    }
    size_t al = strlen(a);
    size_t bl = strlen(b);
    if (al >= 5U && bl >= 5U && strncmp(a, b, 5U) == 0) {
        return true;
    }
    return false;
}

static bool next_lower_term(const char *text, size_t len, size_t *io_pos, char out_w[40],
                            char out_st[40]) {
    size_t i = *io_pos;
    while (i < len) {
        while (i < len && !info_entity__is_alpha_u8((unsigned char)text[i]) &&
               !info_entity__is_digit_u8((unsigned char)text[i])) {
            i++;
        }
        if (i >= len) {
            *io_pos = len;
            return false;
        }
        size_t start = i;
        while (i < len) {
            unsigned char c = (unsigned char)text[i];
            if (!info_entity__is_alpha_u8(c) && !info_entity__is_digit_u8(c)) {
                break;
            }
            if (i > start && is_upper_u8(c)) {
                unsigned char prev = (unsigned char)text[i - 1U];
                bool next_lower = (i + 1U < len) && !is_upper_u8((unsigned char)text[i + 1U]) &&
                                  info_entity__is_alpha_u8((unsigned char)text[i + 1U]);
                if (!is_upper_u8(prev) || next_lower) {
                    break;
                }
            }
            i++;
        }
        size_t tl = i - start;
        if (tl < INFO_ENT_MIN_IDENT) {
            continue;
        }
        size_t cl = (tl < 39U) ? tl : 39U;
        for (size_t k = 0U; k < cl; k++) {
            out_w[k] = (char)to_lower_u8((unsigned char)text[start + k]);
        }
        out_w[cl] = '\0';
        stem_word(out_w, out_st, 40U);
        *io_pos = i;
        return true;
    }
    *io_pos = len;
    return false;
}

uint32_t info_entity__tokenize_lower_terms(const char *text, size_t len, bool filter_stop,
                                           info_ent_qterm_t *out, uint32_t max_out) {
    uint32_t count = 0U;
    size_t pos = 0U;
    char w[40];
    char st[40];
    while (count < max_out && next_lower_term(text, len, &pos, w, st)) {
        if (filter_stop && is_stopword(w)) {
            continue;
        }
        bool dup = false;
        for (uint32_t d = 0U; d < count; d++) {
            if (strcmp(out[d].word, w) == 0) {
                dup = true;
                break;
            }
        }
        if (dup) {
            continue;
        }
        info_entity__copy_cstr(out[count].word, sizeof(out[count].word), w);
        info_entity__copy_cstr(out[count].stem, sizeof(out[count].stem), st);
        count++;
    }
    return count;
}

static uint32_t count_query_overlap_off(const info_ent_qterm_t *qt, uint32_t qn,
                                        const uint8_t *text, size_t len, size_t *first_off_out) {
    uint32_t hits = 0U;
    bool seen[INFO_ENT_MAX_Q_TERMS];
    memset(seen, 0, sizeof(seen));
    size_t pos = 0U;
    bool got_off = false;
    char w[40];
    char st[40];
    while (hits < qn) {
        size_t prev_pos = pos;
        if (!next_lower_term((const char *)text, len, &pos, w, st)) {
            break;
        }
        for (uint32_t q = 0U; q < qn; q++) {
            if (!seen[q] && terms_match(qt[q].word, qt[q].stem, w, st)) {
                seen[q] = true;
                hits++;
                if (first_off_out != NULL && !got_off) {
                    *first_off_out = prev_pos;
                    got_off = true;
                }
            }
        }
    }
    return hits;
}

uint32_t info_entity__count_query_overlap(const info_ent_qterm_t *qt, uint32_t qn,
                                          const uint8_t *text, size_t len) {
    return count_query_overlap_off(qt, qn, text, len, NULL);
}

static bool is_generic_bridge_word(const char *low) {
    static const char *const k_gen[] = {
        "static",  "const",    "void",     "char",     "int",     "long",    "short",   "bool",
        "uint8_t", "uint16_t", "uint32_t", "uint64_t", "int32_t", "int64_t", "size_t",  "return",
        "struct",  "typedef",  "enum",     "union",    "extern",  "inline",  "true",    "false",
        "null",    "auto",     "build",    "test",     "tests",   "make",    "main",    "pure",
        "code",    "file",     "files",    "line",     "lines",   "data",    "json",    "text",
        "pass",    "fail",     "default",  "self",     "none",    "class",   "import",  "async",
        "await",   "public",   "private",  "local",    "index",   "pack",    "diff",    "query",
        "check",   "status",   "error",    "result",   "value",   "count",   "length",  "state",
        "config",  "clean",    "strict",   "flag",     "flags",   "mode",    "type",    "name",
        "path",    "root",     "dir",      "out",      "src",     "csrc",    "include", "readme",
        "license", NULL};
    for (size_t i = 0U; k_gen[i] != NULL; i++) {
        if (strcmp(low, k_gen[i]) == 0) {
            return true;
        }
    }
    return false;
}

static bool is_code_pref_kind(info_entity_kind_t k) {
    return k == INFO_ENT_FN || k == INFO_ENT_TYPE || k == INFO_ENT_RULE;
}

static void add_bridge_term(info_ent_bridge_term_t *tbl, uint32_t *count, uint32_t max_cap,
                            const char *raw, uint32_t source, uint32_t weight) {
    size_t n = strlen(raw);
    if (n < INFO_ENT_MIN_IDENT || n >= INFO_ENTITY_BRIDGE_CAP) {
        return;
    }
    char low[INFO_ENTITY_BRIDGE_CAP];
    for (size_t i = 0U; i < n; i++) {
        low[i] = (char)to_lower_u8((unsigned char)raw[i]);
    }
    low[n] = '\0';
    if (is_stopword(low) || is_generic_bridge_word(low)) {
        return;
    }
    for (uint32_t i = 0U; i < *count; i++) {
        if (strcmp(tbl[i].lower, low) == 0) {
            if (weight > tbl[i].weight) {
                tbl[i].weight = weight;
                tbl[i].source = source;
            }
            return;
        }
    }
    if (*count >= max_cap) {
        return;
    }
    info_ent_bridge_term_t *bt = &tbl[(*count)++];
    info_entity__copy_cstr(bt->term, sizeof(bt->term), raw);
    info_entity__copy_cstr(bt->lower, sizeof(bt->lower), low);
    bt->source = source;
    bt->weight = weight;
    bt->df = 0U;
}

static bool has_ident_signal(const char *id) {
    size_t len = strlen(id);
    if (len < 5U) {
        return false;
    }
    for (size_t i = 0U; i < len; i++) {
        unsigned char c = (unsigned char)id[i];
        if (c == (unsigned char)'_') {
            return true;
        }
        if (i > 0U && is_upper_u8(c)) {
            unsigned char prev = (unsigned char)id[i - 1U];
            if (prev >= (unsigned char)'a' && prev <= (unsigned char)'z') {
                return true;
            }
            if (is_upper_u8(prev) && i + 1U < len && id[i + 1U] >= 'a' && id[i + 1U] <= 'z') {
                return true;
            }
        }
    }
    return false;
}

static bool is_known_code_symbol_or_file(const info_entity_index_t *idx, const char *id) {
    for (uint32_t i = 0U; i < idx->count; i++) {
        const info_entity_t *e = &idx->entities[i];
        if (is_code_caller_kind(e->kind) && strcmp(e->name, id) == 0) {
            return true;
        }
    }
    size_t il = strlen(id);
    for (uint32_t i = 0U; i < idx->file_count; i++) {
        const char *base = info_entity__path_basename(idx->files[i].path);
        const char *dot = strrchr(base, '.');
        size_t bl = (dot != NULL) ? (size_t)(dot - base) : strlen(base);
        if (bl == il && strncmp(base, id, il) == 0) {
            return true;
        }
    }
    return false;
}

static void maybe_add_bridge_ident(const info_entity_index_t *idx, const char *id, uint32_t source,
                                   uint32_t base_weight, bool in_backtick,
                                   info_ent_bridge_term_t *tbl, uint32_t *count, uint32_t max_cap) {
    bool known = is_known_code_symbol_or_file(idx, id);
    size_t id_len = strlen(id);
    if (!known && id_len > 0U && id[id_len - 1U] == '_') {
        return;
    }
    if (!known && !has_ident_signal(id)) {
        return;
    }
    uint32_t w = base_weight + (in_backtick ? 2U : 1U) + (known ? 2U : 0U);
    add_bridge_term(tbl, count, max_cap, id, source, w);
}

void info_entity__harvest_bridge_idents(const info_entity_index_t *idx, const uint8_t *text,
                                        size_t len, uint32_t source, uint32_t base_weight,
                                        info_ent_bridge_term_t *tbl, uint32_t *count,
                                        uint32_t max_cap) {
    for (size_t i = 0U; i < len; i++) {
        if (text[i] != (uint8_t)'`') {
            continue;
        }
        size_t s = i + 1U;
        size_t e = s;
        while (e < len && text[e] != (uint8_t)'`' && text[e] != (uint8_t)'\n' &&
               (e - s) < INFO_ENTITY_BRIDGE_CAP - 1U) {
            e++;
        }
        if (e < len && text[e] == (uint8_t)'`' && e > s) {
            char inside[INFO_ENTITY_BRIDGE_CAP];
            info_entity__copy_slice(inside, sizeof(inside), (const char *)(text + s), e - s);
            size_t il = strlen(inside);
            for (size_t p = 0U; p < il; p++) {
                if (!is_ident_start_u8((unsigned char)inside[p])) {
                    continue;
                }
                size_t ts = p;
                while (p + 1U < il && is_ident_cont_u8((unsigned char)inside[p + 1U])) {
                    p++;
                }
                char id[INFO_ENTITY_BRIDGE_CAP];
                info_entity__copy_slice(id, sizeof(id), inside + ts, p - ts + 1U);
                maybe_add_bridge_ident(idx, id, source, base_weight, true, tbl, count, max_cap);
            }
            i = e;
        }
    }

    for (size_t i = 0U; i < len; i++) {
        if (!is_ident_start_u8((unsigned char)text[i])) {
            continue;
        }
        size_t s = i;
        while (i + 1U < len && is_ident_cont_u8((unsigned char)text[i + 1U])) {
            i++;
        }
        size_t tl = i - s + 1U;
        if (tl < INFO_ENT_MIN_IDENT || tl >= INFO_ENTITY_BRIDGE_CAP) {
            continue;
        }
        char id[INFO_ENTITY_BRIDGE_CAP];
        info_entity__copy_slice(id, sizeof(id), (const char *)(text + s), tl);
        maybe_add_bridge_ident(idx, id, source, base_weight, false, tbl, count, max_cap);
    }
}

static bool is_test_or_bench_path(const char *path) {
    if (path == NULL) {
        return false;
    }
    if (strncmp(path, "tests/", 6U) == 0 || strstr(path, "/tests/") != NULL) {
        return true;
    }
    return strncmp(info_entity__path_basename(path), "bench_", 6U) == 0;
}

static size_t find_leading_comment_start(const uint8_t *buf, size_t byte_off, info_topo_t topo) {
    if (byte_off == 0U || topo == INFO_TOPO_HEADING) {
        return byte_off;
    }
    size_t min_off = (byte_off > ENT_LEAD_CMT_CAP) ? (byte_off - ENT_LEAD_CMT_CAP) : 0U;
    size_t pos = byte_off;
    while (pos > min_off && (buf[pos - 1U] == (uint8_t)' ' || buf[pos - 1U] == (uint8_t)'\t')) {
        pos--;
    }
    if (pos == 0U || buf[pos - 1U] != (uint8_t)'\n') {
        return byte_off;
    }
    size_t line_end = pos - 1U;
    size_t cmt_start = byte_off;
    bool in_bc = false;
    while (line_end > min_off) {
        size_t ls = line_end;
        while (ls > min_off && buf[ls - 1U] != (uint8_t)'\n') {
            ls--;
        }
        size_t ts = ls;
        while (ts < line_end && (buf[ts] == (uint8_t)' ' || buf[ts] == (uint8_t)'\t')) {
            ts++;
        }
        size_t te = line_end;
        while (te > ts && (buf[te - 1U] == (uint8_t)' ' || buf[te - 1U] == (uint8_t)'\t' ||
                           buf[te - 1U] == (uint8_t)'\r')) {
            te--;
        }
        if (ts == te) {
            break;
        }
        size_t tlen = te - ts;
        bool is_cmt = false;
        if (in_bc) {
            is_cmt = true;
            for (size_t k = ts; k + 1U < te; k++) {
                if (buf[k] == (uint8_t)'/' && buf[k + 1U] == (uint8_t)'*') {
                    in_bc = false;
                    break;
                }
            }
        } else if (topo == INFO_TOPO_BRACE) {
            if (tlen >= 2U && buf[ts] == (uint8_t)'/' &&
                (buf[ts + 1U] == (uint8_t)'/' || buf[ts + 1U] == (uint8_t)'*')) {
                is_cmt = true;
            } else if (tlen >= 2U && buf[te - 2U] == (uint8_t)'*' && buf[te - 1U] == (uint8_t)'/') {
                bool has_open = false;
                for (size_t k = ts; k + 1U < te; k++) {
                    if (buf[k] == (uint8_t)'/' && buf[k + 1U] == (uint8_t)'*') {
                        has_open = true;
                        break;
                    }
                }
                if (!has_open) {
                    is_cmt = true;
                    in_bc = true;
                }
            }
        } else if (topo == INFO_TOPO_INDENT) {
            if (buf[ts] == (uint8_t)'#' ||
                (tlen >= 2U && buf[ts] == (uint8_t)'-' && buf[ts + 1U] == (uint8_t)'-') ||
                (tlen >= 2U && buf[ts] == (uint8_t)'/' && buf[ts + 1U] == (uint8_t)'-')) {
                is_cmt = true;
            }
        }
        if (!is_cmt) {
            break;
        }
        cmt_start = ls;
        if (ls <= min_off) {
            break;
        }
        line_end = ls - 1U;
    }
    return cmt_start;
}

static bool is_md_table_line(const uint8_t *line, size_t len) {
    size_t i = 0U;
    while (i < len && (line[i] == (uint8_t)' ' || line[i] == (uint8_t)'\t')) {
        i++;
    }
    return i < len && line[i] == (uint8_t)'|';
}

static void harvest_doc_section_lines(const info_entity_index_t *idx, const uint8_t *text,
                                      size_t len, const info_ent_qterm_t *qterms, uint32_t qn,
                                      info_ent_bridge_term_t *tbl, uint32_t *count,
                                      uint32_t max_cap) {
    bool has_multi_line = false;
    for (uint32_t pass = 0U; pass < 2U; pass++) {
        size_t pos = 0U;
        size_t prev_off = 0U;
        size_t prev_len = 0U;
        bool has_prev = false;
        uint32_t prev_w = 0U;
        while (pos < len) {
            size_t ls = pos;
            const uint8_t *nl = (const uint8_t *)memchr(text + pos, '\n', len - pos);
            size_t ll = (nl != NULL) ? (size_t)(nl - (text + pos)) : (len - pos);
            pos = (nl != NULL) ? (ls + ll + 1U) : len;
            bool tbl_row = is_md_table_line(text + ls, ll);
            uint32_t ov = info_entity__count_query_overlap(qterms, qn, text + ls, ll);
            if (pass == 0U && ov >= 2U) {
                has_multi_line = true;
            }
            if (pass == 1U && has_multi_line && tbl_row) {
                has_prev = false;
                prev_w = 0U;
                continue;
            }
            bool active = (pass == 0U) ? (ov >= 2U) : (ov == 1U);
            if (!tbl_row && prev_w > 0U && ll > 0U) {
                info_entity__harvest_bridge_idents(idx, text + ls, ll, 1U, prev_w, tbl, count,
                                                   max_cap);
            }
            if (active) {
                if (!tbl_row && ov >= 2U && has_prev && prev_len > 0U) {
                    info_entity__harvest_bridge_idents(idx, text + prev_off, prev_len, 1U, ov, tbl,
                                                       count, max_cap);
                }
                if (ll > 0U) {
                    info_entity__harvest_bridge_idents(idx, text + ls, ll, 1U, ov * 2U, tbl, count,
                                                       max_cap);
                }
                prev_w = (!tbl_row && ov >= 2U) ? ov : 0U;
            } else {
                prev_w = 0U;
            }
            if (tbl_row) {
                has_prev = false;
                prev_len = 0U;
            } else {
                prev_off = ls;
                prev_len = ll;
                has_prev = true;
            }
        }
    }
}

typedef struct {
    uint32_t eid;
    uint32_t score;
} seed_pick_t;

static int cmp_seed_desc(const void *pa, const void *pb) {
    const seed_pick_t *a = (const seed_pick_t *)pa;
    const seed_pick_t *b = (const seed_pick_t *)pb;
    if (a->score != b->score) {
        return (a->score > b->score) ? -1 : 1;
    }
    return (a->eid < b->eid) ? -1 : ((a->eid > b->eid) ? 1 : 0);
}

static bool buf_contains_ident_ci(const uint8_t *hay, size_t hlen, const char *needle_low,
                                  size_t *first_off_out) {
    size_t nlen = strlen(needle_low);
    if (nlen == 0U || hlen < nlen) {
        return false;
    }
    bool allow_us_bound = (nlen >= 6U && strchr(needle_low, '_') != NULL);
    for (size_t i = 0U; i <= hlen - nlen; i++) {
        if (to_lower_u8(hay[i]) != (unsigned char)needle_low[0]) {
            continue;
        }
        if (i > 0U) {
            unsigned char left = hay[i - 1U];
            if (is_ident_cont_u8(left) && !(allow_us_bound && left == (unsigned char)'_')) {
                continue;
            }
        }
        if (i + nlen < hlen) {
            unsigned char right = hay[i + nlen];
            if (is_ident_cont_u8(right) && !(allow_us_bound && right == (unsigned char)'_')) {
                continue;
            }
        }
        bool match = true;
        for (size_t k = 1U; k < nlen; k++) {
            if (to_lower_u8(hay[i + k]) != (unsigned char)needle_low[k]) {
                match = false;
                break;
            }
        }
        if (match) {
            if (first_off_out != NULL) {
                *first_off_out = i;
            }
            return true;
        }
    }
    return false;
}

static uint32_t filter_bridges_idf(const info_entity_index_t *idx, info_ent_bridge_term_t *bridges,
                                   uint32_t bridge_n) {
    uint32_t max_df = idx->count / 12U;
    if (max_df < 16U) {
        max_df = 16U;
    }
    uint32_t kept = 0U;
    for (uint32_t b = 0U; b < bridge_n; b++) {
        info_ent_bridge_term_t bt = bridges[b];
        uint32_t df = 0U;
        for (uint32_t i = 0U; i < idx->count; i++) {
            const info_entity_t *e = &idx->entities[i];
            if (e->file_idx >= idx->file_count) {
                continue;
            }
            const info_entity_file_t *f = &idx->files[e->file_idx];
            if (e->byte_off > f->len || e->byte_len > f->len - e->byte_off) {
                continue;
            }
            size_t slen = (e->byte_len < ENT_BODY_SCAN_CAP) ? e->byte_len : ENT_BODY_SCAN_CAP;
            size_t lead_off = find_leading_comment_start(f->buf, e->byte_off, e->topo);
            size_t eval_len = (e->byte_off - lead_off) + slen;
            if (eq_ci(e->name, bt.term) ||
                buf_contains_ident_ci((const uint8_t *)e->sig, strlen(e->sig), bt.lower, NULL) ||
                buf_contains_ident_ci(f->buf + lead_off, eval_len, bt.lower, NULL)) {
                df++;
                if (df > max_df) {
                    break;
                }
            }
        }
        if (df == 0U || df > max_df) {
            continue;
        }
        uint32_t idf = (df <= 2U) ? 6U : ((df <= 5U) ? 4U : ((df <= 10U) ? 2U : 1U));
        bt.df = df;
        bt.weight *= idf;
        bridges[kept++] = bt;
    }
    return kept;
}

static void compute_centered_snip(const uint8_t *fbuf, size_t base_off, size_t total_len,
                                  bool has_hit, size_t hit_rel_off, size_t *out_off,
                                  size_t *out_len) {
    if (total_len <= ENT_MAX_SNIP_BYTES) {
        *out_off = base_off;
        *out_len = total_len;
        return;
    }
    if (!has_hit) {
        *out_off = base_off;
        *out_len = ENT_MAX_SNIP_BYTES;
        return;
    }
    size_t half = ENT_MAX_SNIP_BYTES / 2U;
    size_t rel = (hit_rel_off > half) ? (hit_rel_off - half) : 0U;
    size_t max_rel = total_len - ENT_MAX_SNIP_BYTES;
    if (rel > max_rel) {
        rel = max_rel;
    }
    if (rel > 0U) {
        size_t lim = rel + 160U;
        if (lim > hit_rel_off) {
            lim = hit_rel_off;
        }
        if (lim > max_rel) {
            lim = max_rel;
        }
        for (size_t p = rel; p < lim; p++) {
            if (fbuf[base_off + p] == (uint8_t)'\n') {
                rel = p + 1U;
                break;
            }
        }
        if (rel > max_rel) {
            rel = max_rel;
        }
    }
    *out_off = base_off + rel;
    *out_len = ENT_MAX_SNIP_BYTES;
}

typedef struct {
    uint32_t eid;
    uint32_t hop;
    uint32_t direct_terms;
    uint32_t recall_score;
    uint32_t tie_score;
    uint32_t start_line;
    uint64_t mi_bits_q12;
    uint64_t raw_bits_q12;
    uint64_t rank_score;
    char path[INFO_ENTITY_PATH_CAP];
    char bridge_term[INFO_ENTITY_BRIDGE_CAP];
    size_t snip_off;
    size_t snip_len;
} cand_t;

static int cmp_bridge_desc(const void *pa, const void *pb) {
    const info_ent_bridge_term_t *a = (const info_ent_bridge_term_t *)pa;
    const info_ent_bridge_term_t *b = (const info_ent_bridge_term_t *)pb;
    if (a->weight != b->weight) {
        return (a->weight > b->weight) ? -1 : 1;
    }
    if (a->df != b->df) {
        return (a->df < b->df) ? -1 : 1;
    }
    return strcmp(a->lower, b->lower);
}

static int cmp_cand_recall(const void *pa, const void *pb) {
    const cand_t *a = (const cand_t *)pa;
    const cand_t *b = (const cand_t *)pb;
    if (a->recall_score != b->recall_score) {
        return (a->recall_score > b->recall_score) ? -1 : 1;
    }
    if (a->hop != b->hop) {
        return (a->hop < b->hop) ? -1 : 1;
    }
    if (a->tie_score != b->tie_score) {
        return (a->tie_score > b->tie_score) ? -1 : 1;
    }
    return (a->eid < b->eid) ? -1 : ((a->eid > b->eid) ? 1 : 0);
}

static int cmp_cand_rank(const void *pa, const void *pb) {
    const cand_t *a = (const cand_t *)pa;
    const cand_t *b = (const cand_t *)pb;
    if (a->rank_score != b->rank_score) {
        return (a->rank_score > b->rank_score) ? -1 : 1;
    }
    if (a->hop != b->hop) {
        return (a->hop < b->hop) ? -1 : 1;
    }
    int pc = strcmp(a->path, b->path);
    if (pc != 0) {
        return pc;
    }
    return (a->start_line < b->start_line) ? -1 : ((a->start_line > b->start_line) ? 1 : 0);
}

static const char *ent_kind_short(info_entity_kind_t k) {
    switch (k) {
    case INFO_ENT_FN:
        return "fn";
    case INFO_ENT_TYPE:
        return "type";
    case INFO_ENT_SECTION:
        return "section";
    case INFO_ENT_HUNK:
        return "hunk";
    case INFO_ENT_RULE:
        return "rule";
    default:
        return "block";
    }
}

static size_t append_bounded(char *dst, size_t cap, size_t cur, const char *src, size_t slen) {
    if (cur >= cap) {
        return cur;
    }
    size_t avail = cap - cur;
    size_t n = (slen < avail) ? slen : avail;
    if (n > 0U) {
        memcpy(dst + cur, src, n);
    }
    return cur + n;
}

static bool render_concept_results(const info_entity_index_t *idx, const cand_t *cands,
                                   uint32_t cand_n, size_t max_out_bytes,
                                   info_concept_result_t *out) {
    size_t cap = (max_out_bytes == 0U) ? ENT_DEFAULT_OUT_CAP : max_out_bytes;
    char *buf = (char *)calloc(cap + 1U, 1U);
    if (buf == NULL) {
        return false;
    }
    size_t cur = 0U;
    bool truncated = false;

    char hdr[192];
    int hn = snprintf(hdr, sizeof(hdr),
                      "[concept] hits=%" PRIu32 " corpus=%zuB qbits=%" PRIu64 ".%02" PRIu64
                      " doc=%" PRIu32 " git=%" PRIu32 "\n",
                      cand_n, out->raw_corpus_bytes, out->query_bits_q12 / 4096ULL,
                      ((out->query_bits_q12 % 4096ULL) * 100ULL) / 4096ULL,
                      out->doc_entities_scanned, out->git_commits_scanned);
    if (hn > 0) {
        if ((size_t)hn <= cap - cur) {
            cur = append_bounded(buf, cap, cur, hdr, (size_t)hn);
        } else {
            cur = append_bounded(buf, cap, cur, hdr, (size_t)hn);
            truncated = true;
        }
    }

    bool compact = (cap <= ENT_COMPACT_CAP);
    for (uint32_t i = 0U; i < cand_n && !truncated; i++) {
        const cand_t *c = &cands[i];
        const info_entity_t *e = &idx->entities[c->eid];
        char entry[1024];
        const char *br_src =
            (c->hop == 1U) ? "doc:"
                           : ((c->hop == 2U) ? "git:" : ((c->hop == 3U) ? "graph:" : "direct"));
        int en = 0;
        if (compact) {
            en = snprintf(entry, sizeof(entry),
                          "#%" PRIu32 " [hop=%" PRIu32 " %s%s] %s:%" PRIu32 "-%" PRIu32
                          " %s %s mi=%" PRIu64 ".%02" PRIu64 "b\n",
                          i + 1U, c->hop, br_src, c->bridge_term, e->path, e->start_line,
                          e->end_line, ent_kind_short(e->kind), e->name, c->mi_bits_q12 / 4096ULL,
                          ((c->mi_bits_q12 % 4096ULL) * 100ULL) / 4096ULL);
            if (en > 0 && (size_t)en < sizeof(entry) && e->sig[0] != '\0' &&
                strcmp(e->sig, e->name) != 0 && (size_t)en + 8U < ENT_COMPACT_HIT_CAP) {
                size_t sig_lim = ENT_COMPACT_HIT_CAP - (size_t)en - 3U;
                if (sig_lim > 96U) {
                    sig_lim = 96U;
                }
                int sn = snprintf(entry + en, sizeof(entry) - (size_t)en, "  %.*s\n", (int)sig_lim,
                                  e->sig);
                if (sn > 0) {
                    en += sn;
                }
            }
        } else {
            en = snprintf(entry, sizeof(entry),
                          "#%" PRIu32 " [hop=%" PRIu32 " %s%s] %s:%" PRIu32 "-%" PRIu32
                          " %s %s mi=%" PRIu64 ".%02" PRIu64 "b\n  %s\n",
                          i + 1U, c->hop, br_src, c->bridge_term, e->path, e->start_line,
                          e->end_line, ent_kind_short(e->kind), e->name, c->mi_bits_q12 / 4096ULL,
                          ((c->mi_bits_q12 % 4096ULL) * 100ULL) / 4096ULL, e->sig);
        }
        if (en <= 0) {
            continue;
        }
        size_t elen = ((size_t)en < sizeof(entry)) ? (size_t)en : (sizeof(entry) - 1U);
        if (compact && elen > ENT_COMPACT_HIT_CAP) {
            elen = ENT_COMPACT_HIT_CAP;
            entry[elen - 1U] = '\n';
            entry[elen] = '\0';
        }
        if (elen > cap - cur) {
            truncated = true;
            if (i == 0U && cur < cap) {
                cur = append_bounded(buf, cap, cur, entry, elen);
            }
            break;
        }
        cur = append_bounded(buf, cap, cur, entry, elen);
        if (!compact && e->file_idx < idx->file_count && c->snip_len > 0U && cur + 24U < cap) {
            const uint8_t *snip = idx->files[e->file_idx].buf + c->snip_off;
            const uint8_t *nl = (const uint8_t *)memchr(snip, '\n', c->snip_len);
            size_t rest_off = (nl != NULL) ? (size_t)(nl - snip) + 1U : c->snip_len;
            while (rest_off < c->snip_len && (snip[rest_off] == ' ' || snip[rest_off] == '\t' ||
                                              snip[rest_off] == '\n' || snip[rest_off] == '\r')) {
                rest_off++;
            }
            if (rest_off < c->snip_len) {
                size_t avail_ln = c->snip_len - rest_off;
                if (avail_ln > 120U) {
                    avail_ln = 120U;
                }
                const uint8_t *nl2 = (const uint8_t *)memchr(snip + rest_off, '\n', avail_ln);
                size_t bl = (nl2 != NULL) ? (size_t)(nl2 - (snip + rest_off)) : avail_ln;
                if (bl > 0U && bl + 6U <= cap - cur) {
                    char ex[132];
                    int xn = snprintf(ex, sizeof(ex), "  | %.*s\n", (int)bl,
                                      (const char *)(snip + rest_off));
                    if (xn > 0 && (size_t)xn <= cap - cur) {
                        cur = append_bounded(buf, cap, cur, ex, (size_t)xn);
                    }
                }
            }
        }
    }

    buf[cur] = '\0';
    out->rendered_text = buf;
    out->rendered_len = cur;
    out->epistemic_state =
        (cand_n == 0U) ? INFO_EPIST_ABSENT : (truncated ? INFO_EPIST_TRUNCATED : INFO_EPIST_EXACT);
    return true;
}

bool info_entity__concept_search_core(const info_entity_index_t *idx, const char *query,
                                      size_t max_out_bytes, const char *repo_dir,
                                      bool enable_git_hop, info_ent_git_bridge_fn git_fn,
                                      info_concept_result_t *out) {
    if (idx == NULL || query == NULL || out == NULL) {
        return false;
    }
    memset(out, 0, sizeof(*out));
    for (uint32_t i = 0U; i < idx->file_count; i++) {
        out->raw_corpus_bytes += idx->files[i].len;
    }
    info_ent_qterm_t qterms[INFO_ENT_MAX_Q_TERMS];
    uint32_t qn =
        info_entity__tokenize_lower_terms(query, strlen(query), true, qterms, INFO_ENT_MAX_Q_TERMS);
    if (qn == 0U) {
        qn = info_entity__tokenize_lower_terms(query, strlen(query), false, qterms,
                                               INFO_ENT_MAX_Q_TERMS);
    }
    if (qn == 0U || idx->count == 0U) {
        out->rendered_text = (char *)calloc(1U, 1U);
        out->epistemic_state = INFO_EPIST_ABSENT;
        return out->rendered_text != NULL;
    }

    info_ent_bridge_term_t doc_bridges[INFO_ENT_MAX_HALF_BR];
    uint32_t doc_bridge_n = 0U;
    info_ent_bridge_term_t git_bridges[INFO_ENT_MAX_HALF_BR];
    uint32_t git_bridge_n = 0U;
    info_ent_bridge_term_t bridges[INFO_ENT_MAX_BRIDGES];
    uint32_t bridge_n = 0U;
    info_ent_git_file_boost_t gfiles[INFO_ENT_MAX_GIT_FILES];
    uint32_t gfile_n = 0U;

    /* Hop 1A: Doc/Markdown bridge */
    seed_pick_t *doc_seeds = (seed_pick_t *)malloc((size_t)idx->count * sizeof(seed_pick_t));
    if (doc_seeds == NULL) {
        return false;
    }
    uint32_t dsn = 0U;
    bool any_multi_doc = false;
    for (uint32_t i = 0U; i < idx->count; i++) {
        const info_entity_t *e = &idx->entities[i];
        if (e->kind != INFO_ENT_SECTION) {
            continue;
        }
        out->doc_entities_scanned++;
        if (e->file_idx >= idx->file_count) {
            continue;
        }
        const info_entity_file_t *f = &idx->files[e->file_idx];
        if (e->byte_off > f->len || e->byte_len > f->len - e->byte_off) {
            continue;
        }
        uint32_t body_ov =
            info_entity__count_query_overlap(qterms, qn, f->buf + e->byte_off, e->byte_len);
        uint32_t sc = body_ov + info_entity__count_query_overlap(
                                    qterms, qn, (const uint8_t *)e->name, strlen(e->name));
        if (sc > 0U) {
            if (body_ov >= 2U) {
                any_multi_doc = true;
            }
            doc_seeds[dsn].eid = i;
            doc_seeds[dsn].score = sc;
            dsn++;
        }
    }
    if (dsn > 1U) {
        qsort(doc_seeds, dsn, sizeof(*doc_seeds), cmp_seed_desc);
    }
    uint32_t dtaken = 0U;
    uint32_t max_doc_ov = 0U;
    for (uint32_t i = 0U; i < dsn && dtaken < ENT_MAX_DOC_SEEDS; i++) {
        const info_entity_t *e = &idx->entities[doc_seeds[i].eid];
        const info_entity_file_t *f = &idx->files[e->file_idx];
        uint32_t body_ov =
            info_entity__count_query_overlap(qterms, qn, f->buf + e->byte_off, e->byte_len);
        if (any_multi_doc && body_ov < 2U) {
            continue;
        }
        if (body_ov > max_doc_ov) {
            max_doc_ov = body_ov;
        }
        harvest_doc_section_lines(idx, f->buf + e->byte_off, e->byte_len, qterms, qn, doc_bridges,
                                  &doc_bridge_n, INFO_ENT_MAX_HALF_BR);
        dtaken++;
    }
    if (doc_bridge_n == 0U) {
        max_doc_ov = 0U;
    }
    free(doc_seeds);

    /* Hop 1B: Optional Git Commit bridge (POSIX TU only) */
    uint32_t max_git_ov = 0U;
    if (enable_git_hop && repo_dir != NULL && git_fn != NULL) {
        git_fn(repo_dir, idx, qterms, qn, git_bridges, &git_bridge_n, INFO_ENT_MAX_HALF_BR, gfiles,
               &gfile_n, &out->git_commits_scanned, &max_git_ov);
        if (git_bridge_n == 0U && gfile_n == 0U) {
            max_git_ov = 0U;
        }
    }

    for (uint32_t b = 0U; b < doc_bridge_n; b++) {
        add_bridge_term(bridges, &bridge_n, INFO_ENT_MAX_BRIDGES, doc_bridges[b].term,
                        doc_bridges[b].source, doc_bridges[b].weight);
    }
    for (uint32_t b = 0U; b < git_bridge_n; b++) {
        add_bridge_term(bridges, &bridge_n, INFO_ENT_MAX_BRIDGES, git_bridges[b].term,
                        git_bridges[b].source, git_bridges[b].weight);
    }
    bridge_n = filter_bridges_idf(idx, bridges, bridge_n);

    /* Hop 2: Recall candidates across all entities. */
    cand_t *all = (cand_t *)calloc(idx->count, sizeof(cand_t));
    if (all == NULL) {
        return false;
    }
    uint32_t rec_n = 0U;
    for (uint32_t i = 0U; i < idx->count; i++) {
        const info_entity_t *e = &idx->entities[i];
        if (e->file_idx >= idx->file_count) {
            continue;
        }
        const info_entity_file_t *f = &idx->files[e->file_idx];
        if (e->byte_off > f->len || e->byte_len > f->len - e->byte_off) {
            continue;
        }
        size_t slen = (e->byte_len < ENT_BODY_SCAN_CAP) ? e->byte_len : ENT_BODY_SCAN_CAP;
        size_t lead_off = find_leading_comment_start(f->buf, e->byte_off, e->topo);
        size_t lead_len = e->byte_off - lead_off;
        const uint8_t *body = f->buf + lead_off;
        size_t eval_len = lead_len + slen;

        size_t first_q_off = 0U;
        uint32_t name_q =
            info_entity__count_query_overlap(qterms, qn, (const uint8_t *)e->name, strlen(e->name));
        uint32_t sig_q =
            info_entity__count_query_overlap(qterms, qn, (const uint8_t *)e->sig, strlen(e->sig));
        uint32_t body_q = count_query_overlap_off(qterms, qn, body, eval_len, &first_q_off);
        uint32_t direct_score = name_q * 12U + sig_q * 6U + body_q * 4U;

        uint32_t doc_score = 0U;
        uint32_t git_score = 0U;
        char best_doc_br[INFO_ENTITY_BRIDGE_CAP];
        char best_git_br[INFO_ENTITY_BRIDGE_CAP];
        best_doc_br[0] = '\0';
        best_git_br[0] = '\0';
        uint32_t best_dw = 0U;
        uint32_t best_gw = 0U;
        uint32_t best_hit_w = 0U;
        size_t best_hit_off = 0U;
        bool has_hit_off = false;

        for (uint32_t b = 0U; b < bridge_n; b++) {
            const info_ent_bridge_term_t *bt = &bridges[b];
            uint32_t w = 0U;
            size_t body_off = 0U;
            bool hit_in_body = false;
            if (eq_ci(e->name, bt->term)) {
                w = bt->weight * 10U + 20U;
            } else if (buf_contains_ident_ci((const uint8_t *)e->name, strlen(e->name), bt->lower,
                                             NULL)) {
                w = bt->weight * 7U + 12U;
            } else if (buf_contains_ident_ci((const uint8_t *)e->sig, strlen(e->sig), bt->lower,
                                             NULL)) {
                w = bt->weight * 5U + 8U;
            } else if (buf_contains_ident_ci(body, eval_len, bt->lower, &body_off)) {
                w = bt->weight * 3U + 4U;
                hit_in_body = true;
            }
            if (w == 0U) {
                continue;
            }
            if (hit_in_body && w > best_hit_w) {
                best_hit_w = w;
                best_hit_off = body_off;
                has_hit_off = true;
            }
            if (bt->source == 1U) {
                doc_score += w;
                if (w > best_dw) {
                    best_dw = w;
                    info_entity__copy_cstr(best_doc_br, sizeof(best_doc_br), bt->term);
                }
            } else {
                git_score += w;
                if (w > best_gw) {
                    best_gw = w;
                    info_entity__copy_cstr(best_git_br, sizeof(best_git_br), bt->term);
                }
            }
        }
        uint32_t raw_doc_score = (e->kind == INFO_ENT_SECTION) ? (doc_score / 2U) : doc_score;
        if (doc_score > 60U) {
            doc_score = 60U;
        }
        if (e->kind == INFO_ENT_SECTION) {
            doc_score /= 2U;
        }
        if (max_git_ov > max_doc_ov && doc_score > 24U) {
            doc_score = 24U;
        }
        bool file_git_hit = false;
        for (uint32_t g = 0U; g < gfile_n; g++) {
            if (strcmp(e->path, gfiles[g].path) == 0) {
                file_git_hit = true;
                uint32_t w = gfiles[g].weight * 4U;
                git_score += w;
                if (w > best_gw) {
                    best_gw = w;
                    info_entity__copy_cstr(best_git_br, sizeof(best_git_br), gfiles[g].term);
                }
                break;
            }
        }
        uint32_t raw_git_score = git_score;
        if (max_doc_ov > max_git_ov && git_score > 24U) {
            git_score = 24U;
        }
        if (direct_score == 0U && doc_score == 0U && git_score == 0U && !file_git_hit) {
            continue;
        }
        uint32_t hop = 0U;
        char br[INFO_ENTITY_BRIDGE_CAP];
        br[0] = '\0';
        if (direct_score > 0U && direct_score >= doc_score && direct_score >= git_score) {
            hop = 0U;
        } else if (doc_score > 0U && doc_score >= git_score) {
            hop = 1U;
            info_entity__copy_cstr(br, sizeof(br), best_doc_br);
        } else if (git_score > 0U || file_git_hit) {
            hop = 2U;
            info_entity__copy_cstr(br, sizeof(br), best_git_br);
        }
        uint32_t code_bonus = is_code_pref_kind(e->kind) ? 6U : 0U;
        uint32_t recall_score = direct_score + doc_score + git_score + code_bonus;
        uint32_t tie_score = direct_score + raw_doc_score + raw_git_score + code_bonus;
        if (is_test_or_bench_path(e->path)) {
            recall_score = (recall_score + 1U) / 2U;
            tie_score = (tie_score + 1U) / 2U;
        }
        cand_t *c = &all[rec_n++];
        c->eid = i;
        c->hop = hop;
        c->direct_terms = (body_q > name_q) ? body_q : name_q;
        c->recall_score = recall_score;
        c->tie_score = tie_score;
        c->start_line = e->start_line;
        info_entity__copy_cstr(c->path, sizeof(c->path), e->path);
        info_entity__copy_cstr(c->bridge_term, sizeof(c->bridge_term), br);
        compute_centered_snip(f->buf, lead_off, lead_len + e->byte_len,
                              has_hit_off || (body_q > 0U),
                              has_hit_off ? best_hit_off : first_q_off, &c->snip_off, &c->snip_len);
    }

    if (rec_n > 1U) {
        qsort(all, rec_n, sizeof(*all), cmp_cand_recall);
    }

    /* Optional Hop 3: 1-hop graph neighbors (with Wave 0 T3 boost/rescore fix). */
    if (idx->graph_ready && rec_n > 0U) {
        uint32_t *present = (uint32_t *)calloc(idx->count, sizeof(uint32_t));
        uint8_t *boosted = (uint8_t *)calloc(idx->count, 1U);
        if (present != NULL && boosted != NULL) {
            for (uint32_t i = 0U; i < rec_n; i++) {
                present[all[i].eid] = i + 1U;
            }
            uint32_t scan_lim = (rec_n < 24U) ? rec_n : 24U;
            uint32_t expanded = 0U;
            uint32_t orig_rec = rec_n;
            bool score_changed = false;
            for (uint32_t s = 0U; s < scan_lim && expanded < 12U && rec_n < idx->count; s++) {
                uint32_t u = all[s].eid;
                if (idx->entities[u].kind != INFO_ENT_FN ||
                    strcmp(idx->entities[u].name, "main") == 0) {
                    continue;
                }
                expanded++;
                for (uint32_t pass = 0U; pass < 2U; pass++) {
                    const uint32_t *off = (pass == 0U) ? idx->fwd_off : idx->rev_off;
                    const uint32_t *dst = (pass == 0U) ? idx->fwd_dst : idx->rev_dst;
                    for (uint32_t k = off[u]; k < off[u + 1U] && rec_n < idx->count; k++) {
                        uint32_t v = dst[k];
                        if (present[v] != 0U) {
                            uint32_t cidx = present[v] - 1U;
                            if (cidx < orig_rec && boosted[v] == 0U) {
                                boosted[v] = 1U;
                                all[cidx].recall_score += 6U;
                                score_changed = true;
                            }
                            continue;
                        }
                        present[v] = rec_n + 1U;
                        const info_entity_t *ve = &idx->entities[v];
                        cand_t *c = &all[rec_n++];
                        c->eid = v;
                        c->hop = 3U;
                        c->recall_score = all[s].recall_score / 2U + 1U;
                        c->tie_score = all[s].tie_score / 2U + 1U;
                        c->start_line = ve->start_line;
                        info_entity__copy_cstr(c->path, sizeof(c->path), ve->path);
                        info_entity__copy_cstr(c->bridge_term, sizeof(c->bridge_term),
                                               idx->entities[u].name);
                        c->snip_off = ve->byte_off;
                        c->snip_len =
                            (ve->byte_len < ENT_MAX_SNIP_BYTES) ? ve->byte_len : ENT_MAX_SNIP_BYTES;
                        if (ve->file_idx < idx->file_count &&
                            ve->byte_off <= idx->files[ve->file_idx].len &&
                            ve->byte_len <= idx->files[ve->file_idx].len - ve->byte_off) {
                            size_t vlead = find_leading_comment_start(idx->files[ve->file_idx].buf,
                                                                      ve->byte_off, ve->topo);
                            size_t vtot = (ve->byte_off - vlead) + ve->byte_len;
                            c->snip_off = vlead;
                            c->snip_len = (vtot < ENT_MAX_SNIP_BYTES) ? vtot : ENT_MAX_SNIP_BYTES;
                        }
                    }
                }
            }
            free(boosted);
            free(present);
            boosted = NULL;
            present = NULL;
            if (rec_n > orig_rec || score_changed) {
                qsort(all, rec_n, sizeof(*all), cmp_cand_recall);
            }
        }
        free(boosted);
        free(present);
    }

    if (rec_n > ENT_MAX_CANDIDATES) {
        cand_t *pool = (cand_t *)malloc(ENT_MAX_CANDIDATES * sizeof(*pool));
        uint8_t *picked = (uint8_t *)calloc(rec_n, 1U);
        if (pool != NULL && picked != NULL) {
            static const struct {
                uint32_t hop;
                uint32_t cap;
            } k_quotas[4] = {{0U, 8U}, {2U, 4U}, {1U, 8U}, {3U, 4U}};
            uint32_t pn = 0U;
            for (uint32_t q = 0U; q < 4U && pn < ENT_MAX_CANDIDATES; q++) {
                uint32_t taken = 0U;
                for (uint32_t i = 0U;
                     i < rec_n && taken < k_quotas[q].cap && pn < ENT_MAX_CANDIDATES; i++) {
                    if (picked[i] == 0U && all[i].hop == k_quotas[q].hop) {
                        pool[pn++] = all[i];
                        picked[i] = 1U;
                        taken++;
                    }
                }
            }
            for (uint32_t i = 0U; i < rec_n && pn < ENT_MAX_CANDIDATES; i++) {
                if (picked[i] == 0U) {
                    pool[pn++] = all[i];
                    picked[i] = 1U;
                }
            }
            memcpy(all, pool, (size_t)pn * sizeof(*all));
        }
        free(pool);
        free(picked);
    }
    uint32_t cand_n = (rec_n < ENT_MAX_CANDIDATES) ? rec_n : ENT_MAX_CANDIDATES;
    if (cand_n == 0U) {
        free(all);
        return render_concept_results(idx, NULL, 0U, max_out_bytes, out);
    }

    if (bridge_n > 1U) {
        qsort(bridges, bridge_n, sizeof(*bridges), cmp_bridge_desc);
    }

    uint32_t max_q_df = idx->count / 15U;
    if (max_q_df < 12U) {
        max_q_df = 12U;
    }
    char qctx[ENT_MAX_QCTX_BYTES + 1U];
    size_t qlen = 0U;
    size_t raw_qlen = strlen(query);
    if (raw_qlen > ENT_MAX_QCTX_BYTES / 2U) {
        raw_qlen = ENT_MAX_QCTX_BYTES / 2U;
    }
    memcpy(qctx, query, raw_qlen);
    qlen = raw_qlen;
    uint32_t br_added = 0U;
    for (uint32_t b = 0U; b < bridge_n && br_added < 8U; b++) {
        if (bridges[b].df == 0U || bridges[b].df > max_q_df) {
            continue;
        }
        size_t bl = strlen(bridges[b].term);
        if (qlen + 1U + bl >= ENT_MAX_QCTX_BYTES) {
            break;
        }
        qctx[qlen++] = ' ';
        memcpy(qctx + qlen, bridges[b].term, bl);
        qlen += bl;
        br_added++;
    }
    qctx[qlen] = '\0';

    info_codec_ws_t *ws = (info_codec_ws_t *)calloc(1U, sizeof(*ws));
    if (ws == NULL) {
        free(all);
        return false;
    }
    info_fast_mdl_t q_mdl;
    info_eval_fast_mdl(ws, (const uint8_t *)qctx, qlen, &q_mdl);
    out->query_bits_q12 = q_mdl.total_bits_q12;

    uint8_t joint[ENT_MAX_QCTX_BYTES + 1U + ENT_MAX_SNIP_BYTES];
    memcpy(joint, qctx, qlen);
    joint[qlen] = (uint8_t)'\n';

    for (uint32_t i = 0U; i < cand_n; i++) {
        cand_t *c = &all[i];
        const info_entity_t *e = &idx->entities[c->eid];
        const uint8_t *snip = idx->files[e->file_idx].buf + c->snip_off;
        info_fast_mdl_t e_mdl;
        info_eval_fast_mdl(ws, snip, c->snip_len, &e_mdl);
        memcpy(joint + qlen + 1U, snip, c->snip_len);
        info_fast_mdl_t qe_mdl;
        info_eval_fast_mdl(ws, joint, qlen + 1U + c->snip_len, &qe_mdl);
        uint64_t cond = (qe_mdl.total_bits_q12 > q_mdl.total_bits_q12)
                            ? (qe_mdl.total_bits_q12 - q_mdl.total_bits_q12)
                            : 0ULL;
        c->raw_bits_q12 = e_mdl.total_bits_q12;
        c->mi_bits_q12 = (e_mdl.total_bits_q12 > cond) ? (e_mdl.total_bits_q12 - cond) : 0ULL;
        bool is_code = is_code_pref_kind(e->kind);
        uint64_t eff_mi_q12 = (e->kind == INFO_ENT_SECTION && c->mi_bits_q12 > 0ULL)
                                  ? (c->mi_bits_q12 / 2ULL)
                                  : c->mi_bits_q12;
        uint64_t code_pref_q12 =
            (is_code && (c->mi_bits_q12 > 0ULL || c->hop == 0U || c->hop == 3U)) ? (24ULL * 4096ULL)
                                                                                 : 0ULL;
        uint64_t direct_bonus_q12 = (is_code && c->hop == 0U && c->direct_terms >= 2U)
                                        ? ((uint64_t)c->direct_terms * 8ULL * 4096ULL)
                                        : 0ULL;
        uint64_t recall_q12 = (uint64_t)c->recall_score * 4096ULL;
        c->rank_score = eff_mi_q12 + recall_q12 + code_pref_q12 + direct_bonus_q12;
    }
    free(ws);

    if (cand_n > 1U) {
        qsort(all, cand_n, sizeof(*all), cmp_cand_rank);
        cand_t *ord = (cand_t *)malloc((size_t)cand_n * sizeof(*ord));
        uint8_t *used = (uint8_t *)calloc((size_t)cand_n, 1U);
        if (ord != NULL && used != NULL) {
            uint32_t out_n = 0U;
            uint32_t code_n = 0U;
            uint32_t doc_n = 0U;
            for (uint32_t i = 0U; i < cand_n && code_n < 6U; i++) {
                if (is_code_pref_kind(idx->entities[all[i].eid].kind) &&
                    (all[i].mi_bits_q12 > 0ULL || all[i].hop == 0U || all[i].hop == 3U)) {
                    ord[out_n++] = all[i];
                    used[i] = 1U;
                    code_n++;
                }
            }
            for (uint32_t i = 0U; i < cand_n && doc_n < 2U; i++) {
                if (used[i] == 0U && idx->entities[all[i].eid].kind == INFO_ENT_SECTION &&
                    all[i].mi_bits_q12 > 0ULL) {
                    ord[out_n++] = all[i];
                    used[i] = 1U;
                    doc_n++;
                }
            }
            for (uint32_t i = 0U; i < cand_n; i++) {
                if (used[i] == 0U) {
                    ord[out_n++] = all[i];
                }
            }
            memcpy(all, ord, (size_t)cand_n * sizeof(*all));
        }
        free(ord);
        free(used);
    }

    out->hits = (info_concept_hit_t *)calloc(cand_n, sizeof(info_concept_hit_t));
    if (out->hits == NULL) {
        free(all);
        return false;
    }
    out->hit_count = cand_n;
    for (uint32_t i = 0U; i < cand_n; i++) {
        const cand_t *c = &all[i];
        const info_entity_t *e = &idx->entities[c->eid];
        info_concept_hit_t *h = &out->hits[i];
        info_entity__copy_cstr(h->path, sizeof(h->path), e->path);
        info_entity__copy_cstr(h->name, sizeof(h->name), e->name);
        info_entity__copy_cstr(h->sig, sizeof(h->sig), e->sig);
        h->start_line = e->start_line;
        h->end_line = e->end_line;
        h->kind = e->kind;
        h->hop = c->hop;
        h->mi_bits_q12 = c->mi_bits_q12;
        h->raw_bits_q12 = c->raw_bits_q12;
        info_entity__copy_cstr(h->bridge_term, sizeof(h->bridge_term), c->bridge_term);
        h->snippet_off = c->snip_off;
        h->snippet_len = c->snip_len;
    }

    bool ok = render_concept_results(idx, all, cand_n, max_out_bytes, out);
    free(all);
    if (!ok) {
        info_entity_concept_free(out);
    }
    return ok;
}

bool info_entity_concept_search_buf(const info_entity_index_t *idx, const char *query,
                                    size_t max_out_bytes, info_concept_result_t *out) {
    return info_entity__concept_search_core(idx, query, max_out_bytes, NULL, false, NULL, out);
}
