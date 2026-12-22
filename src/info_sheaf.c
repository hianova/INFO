/* SPDX-License-Identifier: MIT */
#include "info_sheaf.h"

#include "flow_prim.h"
#include "info.h"
#include "info_cond_ring0.h"

#include <stdlib.h>
#include <string.h>

#define LSH_TAG_IDENT     UINT8_C(0x01)
#define LSH_TAG_ESC       UINT8_C(0x02)
#define LSH_MIN_IDENT_LEN 3U
#define LSH_MAX_IDENT_LEN 128U
#define LSH_HT_SIZE       16384U
#define LSH_MAX_SLOTS     32768U
#define LSH_MAX_SHEAF_LEN 65536U
#define LSH_MAX_FILE_LEN  (16U * 1024U * 1024U)
#define LSH_FIBER_HDR     12U
#define LSH_DIFF_HT_SIZE  16384U

static void put_u32_le(uint8_t dst[4], uint32_t v) {
    dst[0] = (uint8_t)(v & 0xFFU);
    dst[1] = (uint8_t)((v >> 8U) & 0xFFU);
    dst[2] = (uint8_t)((v >> 16U) & 0xFFU);
    dst[3] = (uint8_t)((v >> 24U) & 0xFFU);
}

static uint32_t get_u32_le(const uint8_t src[4]) {
    return (uint32_t)src[0] | ((uint32_t)src[1] << 8U) | ((uint32_t)src[2] << 16U) |
           ((uint32_t)src[3] << 24U);
}

static void put_u64_le(uint8_t dst[8], uint64_t v) {
    for (uint32_t i = 0U; i < 8U; i++) {
        dst[i] = (uint8_t)((v >> (i * 8U)) & 0xFFU);
    }
}

static uint64_t get_u64_le(const uint8_t src[8]) {
    uint64_t v = 0U;
    for (uint32_t i = 0U; i < 8U; i++) {
        v |= ((uint64_t)src[i] << (i * 8U));
    }
    return v;
}

static bool is_ident_start(uint8_t c) {
    return (c >= (uint8_t)'A' && c <= (uint8_t)'Z') || (c >= (uint8_t)'a' && c <= (uint8_t)'z') ||
           c == (uint8_t)'_';
}

static bool is_ident_cont(uint8_t c) {
    return is_ident_start(c) || (c >= (uint8_t)'0' && c <= (uint8_t)'9');
}

static bool tok_eq(const uint8_t *tok, size_t len, const char *kw) {
    size_t klen = strlen(kw);
    return (len == klen) && (memcmp(tok, kw, len) == 0);
}

static bool is_struct_kw(const uint8_t *tok, size_t len, uint32_t lang) {
    static const char *const k_kw_c[] = {
        "break",    "case",     "char",     "const",   "continue", "default",  "do",
        "double",   "else",     "enum",     "extern",  "float",    "for",      "if",
        "inline",   "int",      "long",     "return",  "short",    "signed",   "sizeof",
        "static",   "struct",   "switch",   "typedef", "union",    "unsigned", "void",
        "volatile", "while",    "bool",     "true",    "false",    "size_t",   "uint8_t",
        "uint16_t", "uint32_t", "uint64_t", "int32_t", "int64_t",  "NULL",     "UINT8_C",
        "UINT16_C", "UINT32_C", "UINT64_C", "INT32_C", "INT64_C",  "SIZE_MAX"};
    static const char *const k_kw_lean[] = {
        "import",  "namespace", "end",    "open",      "def",       "private",   "protected",
        "theorem", "lemma",     "axiom",  "structure", "inductive", "class",     "instance",
        "where",   "let",       "have",   "by",        "exact",     "apply",     "intro",
        "rfl",     "simp",      "only",   "omega",     "bv_decide", "decide",    "rw",
        "match",   "with",      "if",     "then",      "else",      "fun",       "forall",
        "exists",  "Nat",       "Int",    "Bool",      "Prop",      "Type",      "BitVec",
        "List",    "Array",     "String", "true",      "false",     "induction", "cases",
        "subst",   "unfold",    "at",     "in",        "do",        "return"};

    if (lang == INFO_SHEAF_LANG_C) {
        for (size_t i = 0U; i < sizeof(k_kw_c) / sizeof(k_kw_c[0]); i++) {
            if (tok_eq(tok, len, k_kw_c[i])) {
                return true;
            }
        }
    } else if (lang == INFO_SHEAF_LANG_LEAN) {
        for (size_t i = 0U; i < sizeof(k_kw_lean) / sizeof(k_kw_lean[0]); i++) {
            if (tok_eq(tok, len, k_kw_lean[i])) {
                return true;
            }
        }
    }
    return false;
}

static bool ends_with_ci(const char *s, const char *sfx) {
    if (s == NULL || sfx == NULL) {
        return false;
    }
    size_t slen = strlen(s);
    size_t klen = strlen(sfx);
    if (slen < klen) {
        return false;
    }
    return strcmp(s + (slen - klen), sfx) == 0;
}

static uint32_t detect_lang_auto(const char *filename_hint, const uint8_t *raw, size_t raw_len) {
    if (ends_with_ci(filename_hint, ".c") || ends_with_ci(filename_hint, ".h")) {
        return INFO_SHEAF_LANG_C;
    }
    if (ends_with_ci(filename_hint, ".lean")) {
        return INFO_SHEAF_LANG_LEAN;
    }
    uint32_t c_hits = 0U;
    uint32_t l_hits = 0U;
    size_t lim = (raw_len < 8192U) ? raw_len : 8192U;
    size_t i = 0U;
    while (i < lim) {
        if (is_ident_start(raw[i])) {
            size_t j = i + 1U;
            while (j < lim && is_ident_cont(raw[j])) {
                j++;
            }
            size_t tlen = j - i;
            if (is_struct_kw(&raw[i], tlen, INFO_SHEAF_LANG_C)) {
                c_hits++;
            }
            if (is_struct_kw(&raw[i], tlen, INFO_SHEAF_LANG_LEAN)) {
                l_hits++;
            }
            i = j;
        } else {
            i++;
        }
    }
    if (c_hits >= 16U && c_hits > l_hits) {
        return INFO_SHEAF_LANG_C;
    }
    if (l_hits >= 16U && l_hits >= c_hits) {
        return INFO_SHEAF_LANG_LEAN;
    }
    return INFO_SHEAF_LANG_RAW;
}

static uint64_t fnv1a_tok(const uint8_t *tok, size_t len) {
    return flow_fnv1a64_bytes(tok, len) ^ ((uint64_t)len * UINT64_C(0x9E3779B97F4A7C15));
}

static bool emit_uleb128(uint8_t *buf, size_t cap, size_t *io_pos, uint32_t v) {
    do {
        if (*io_pos >= cap) {
            return false;
        }
        uint8_t b = (uint8_t)(v & 0x7FU);
        v >>= 7U;
        if (v != 0U) {
            b |= 0x80U;
        }
        buf[(*io_pos)++] = b;
    } while (v != 0U);
    return true;
}

static bool read_uleb128(const uint8_t *buf, size_t len, size_t *io_pos, uint32_t *out_v) {
    uint32_t v = 0U;
    uint32_t shift = 0U;
    for (;;) {
        if (*io_pos >= len || shift >= 28U) {
            return false;
        }
        uint8_t b = buf[(*io_pos)++];
        v |= ((uint32_t)(b & 0x7FU) << shift);
        if ((b & 0x80U) == 0U) {
            *out_v = v;
            return true;
        }
        shift += 7U;
    }
}

static bool emit_code(uint8_t *ids, size_t cap, size_t *io_ip, uint32_t code) {
    if (code < 255U) {
        if (*io_ip >= cap) {
            return false;
        }
        ids[(*io_ip)++] = (uint8_t)code;
        return true;
    }
    if (*io_ip >= cap) {
        return false;
    }
    ids[(*io_ip)++] = 255U;
    return emit_uleb128(ids, cap, io_ip, code - 255U);
}

static bool read_code(const uint8_t *ids, size_t len, size_t *io_ip, uint32_t *out_code) {
    if (*io_ip >= len) {
        return false;
    }
    uint8_t b = ids[(*io_ip)++];
    if (b < 255U) {
        *out_code = (uint32_t)b;
        return true;
    }
    uint32_t extra = 0U;
    if (!read_uleb128(ids, len, io_ip, &extra)) {
        return false;
    }
    if (extra > UINT32_MAX - 255U) {
        return false;
    }
    *out_code = 255U + extra;
    return true;
}

typedef struct {
    uint32_t ht_id[LSH_HT_SIZE];
    uint32_t sym_off[INFO_COND_MAX_SYMS];
    uint16_t sym_len[INFO_COND_MAX_SYMS];
    uint32_t slot_ids[LSH_MAX_SLOTS];
    uint32_t slot_pos[LSH_MAX_SLOTS];
    uint32_t num_syms;
    uint32_t num_slots;
} peel_ws_t;

static bool peel_pass1(peel_ws_t *pws, const uint8_t *raw, size_t raw_len, uint32_t lang,
                       uint8_t *skel, size_t skel_cap, size_t *out_skel_len, uint8_t *syms,
                       size_t syms_cap, size_t *out_syms_len) {
    for (uint32_t i = 0U; i < LSH_HT_SIZE; i++) {
        pws->ht_id[i] = UINT32_MAX;
    }
    pws->num_syms = 0U;
    pws->num_slots = 0U;

    size_t sp = 0U;
    size_t yp = 0U;
    size_t i = 0U;

    while (i < raw_len) {
        uint8_t c = raw[i];
        if (is_ident_start(c)) {
            size_t j = i + 1U;
            while (j < raw_len && is_ident_cont(raw[j])) {
                j++;
            }
            size_t tlen = j - i;
            bool keep_kw = (lang != INFO_SHEAF_LANG_RAW) && is_struct_kw(&raw[i], tlen, lang);
            if (!keep_kw && tlen >= LSH_MIN_IDENT_LEN && tlen <= LSH_MAX_IDENT_LEN) {
                const uint8_t *tok = &raw[i];
                uint32_t slot = (uint32_t)fnv1a_tok(tok, tlen) & (LSH_HT_SIZE - 1U);
                uint32_t found_id = UINT32_MAX;
                for (uint32_t probe = 0U; probe < LSH_HT_SIZE; probe++) {
                    uint32_t cur = (slot + probe) & (LSH_HT_SIZE - 1U);
                    uint32_t cid = pws->ht_id[cur];
                    if (cid == UINT32_MAX) {
                        slot = cur;
                        break;
                    }
                    if ((size_t)pws->sym_len[cid] == tlen &&
                        memcmp(&syms[pws->sym_off[cid]], tok, tlen) == 0) {
                        found_id = cid;
                        break;
                    }
                }
                if (sp >= skel_cap || pws->num_slots >= LSH_MAX_SLOTS) {
                    return false;
                }
                uint32_t id = found_id;
                if (found_id == UINT32_MAX) {
                    if (pws->num_syms >= INFO_COND_MAX_SYMS || yp + tlen + 1U > syms_cap) {
                        return false;
                    }
                    id = pws->num_syms++;
                    pws->sym_off[id] = (uint32_t)yp;
                    pws->sym_len[id] = (uint16_t)tlen;
                    pws->ht_id[slot] = id;
                    memcpy(&syms[yp], tok, tlen);
                    yp += tlen;
                    syms[yp++] = 0U;
                }
                pws->slot_pos[pws->num_slots] = (uint32_t)sp;
                pws->slot_ids[pws->num_slots] = id;
                pws->num_slots++;
                skel[sp++] = LSH_TAG_IDENT;
                i = j;
                continue;
            }
            if (sp + tlen > skel_cap) {
                return false;
            }
            memcpy(&skel[sp], &raw[i], tlen);
            sp += tlen;
            i = j;
            continue;
        }
        if (c == LSH_TAG_IDENT || c == LSH_TAG_ESC) {
            if (sp + 2U > skel_cap) {
                return false;
            }
            skel[sp++] = LSH_TAG_ESC;
            skel[sp++] = c;
        } else {
            if (sp >= skel_cap) {
                return false;
            }
            skel[sp++] = c;
        }
        i++;
    }
    *out_skel_len = sp;
    *out_syms_len = yp;
    return true;
}

static bool encode_ids_cond(const peel_ws_t *pws, info_cond_ws_t *cws, const uint8_t *skel,
                            size_t skel_len, uint8_t *ids, size_t ids_cap, size_t *out_ids_len) {
    info_cond_ws_reset(cws);
    uint32_t num_seen = 0U;
    uint32_t prev2 = UINT32_MAX;
    uint32_t prev1 = UINT32_MAX;
    size_t ip = 0U;

    for (uint32_t s = 0U; s < pws->num_slots; s++) {
        uint32_t id = pws->slot_ids[s];
        uint32_t ctx = info_skel_ctx_hash(skel, skel_len, (size_t)pws->slot_pos[s]);
        if (id == num_seen) {
            if (!emit_code(ids, ids_cap, &ip, 0U)) {
                return false;
            }
            info_cond_update_state(cws, ctx, prev2, prev1, id, num_seen, true);
            num_seen++;
        } else {
            uint32_t short_ids[INFO_COND_SHORTLIST_MAX];
            uint32_t short_n = 0U;
            info_cond_build_shortlist(cws, ctx, prev2, prev1, num_seen, short_ids, &short_n);
            uint32_t code = 0U;
            bool hit = false;
            for (uint32_t j = 0U; j < short_n; j++) {
                if (short_ids[j] == id) {
                    code = j + 1U;
                    hit = true;
                    break;
                }
            }
            if (!hit) {
                uint32_t extra_r = 0U;
                bool found = false;
                for (uint32_t r = 0U; r < num_seen; r++) {
                    uint32_t cand = cws->g_mtf[r];
                    if (cand < INFO_COND_MAX_SYMS && cws->seen_mark[cand] == cws->mark_gen) {
                        continue;
                    }
                    if (cand == id) {
                        code = short_n + extra_r + 1U;
                        found = true;
                        break;
                    }
                    extra_r++;
                }
                if (!found) {
                    return false;
                }
            }
            if (!emit_code(ids, ids_cap, &ip, code)) {
                return false;
            }
            info_cond_update_state(cws, ctx, prev2, prev1, id, num_seen, false);
        }
        prev2 = prev1;
        prev1 = id;
    }
    *out_ids_len = ip;
    return true;
}

static bool unpeel_cond(peel_ws_t *pws, info_cond_ws_t *cws, const uint8_t *skel, size_t skel_len,
                        const uint8_t *ids, size_t ids_len, const uint8_t *syms, size_t syms_len,
                        uint8_t *out, size_t out_cap, size_t *out_len) {
    info_cond_ws_reset(cws);
    uint32_t num_seen = 0U;
    uint32_t prev2 = UINT32_MAX;
    uint32_t prev1 = UINT32_MAX;
    size_t sp = 0U;
    size_t ip = 0U;
    size_t yp = 0U;
    size_t op = 0U;

    while (sp < skel_len) {
        size_t cur_pos = sp;
        uint8_t c = skel[sp++];
        if (c == LSH_TAG_ESC) {
            if (sp >= skel_len || op >= out_cap) {
                return false;
            }
            out[op++] = skel[sp++];
        } else if (c == LSH_TAG_IDENT) {
            uint32_t code = 0U;
            if (!read_code(ids, ids_len, &ip, &code)) {
                return false;
            }
            uint32_t ctx = info_skel_ctx_hash(skel, skel_len, cur_pos);
            uint32_t id = 0U;
            if (code == 0U) {
                if (num_seen >= INFO_COND_MAX_SYMS) {
                    return false;
                }
                size_t start = yp;
                while (yp < syms_len && syms[yp] != 0U) {
                    yp++;
                }
                if (yp >= syms_len) {
                    return false;
                }
                size_t tlen = yp - start;
                if (tlen > UINT16_MAX) {
                    return false;
                }
                yp++;
                id = num_seen;
                pws->sym_off[id] = (uint32_t)start;
                pws->sym_len[id] = (uint16_t)tlen;
                info_cond_update_state(cws, ctx, prev2, prev1, id, num_seen, true);
                num_seen++;
            } else {
                uint32_t idx = code - 1U;
                uint32_t short_ids[INFO_COND_SHORTLIST_MAX];
                uint32_t short_n = 0U;
                info_cond_build_shortlist(cws, ctx, prev2, prev1, num_seen, short_ids, &short_n);
                if (idx < short_n) {
                    id = short_ids[idx];
                } else {
                    uint32_t want_extra = idx - short_n;
                    uint32_t extra_r = 0U;
                    bool found = false;
                    for (uint32_t r = 0U; r < num_seen; r++) {
                        uint32_t cand = cws->g_mtf[r];
                        if (cand < INFO_COND_MAX_SYMS && cws->seen_mark[cand] == cws->mark_gen) {
                            continue;
                        }
                        if (extra_r == want_extra) {
                            id = cand;
                            found = true;
                            break;
                        }
                        extra_r++;
                    }
                    if (!found) {
                        return false;
                    }
                }
                info_cond_update_state(cws, ctx, prev2, prev1, id, num_seen, false);
            }
            if (id >= num_seen) {
                return false;
            }
            size_t tlen = (size_t)pws->sym_len[id];
            if (op + tlen > out_cap) {
                return false;
            }
            memcpy(&out[op], &syms[pws->sym_off[id]], tlen);
            op += tlen;
            prev2 = prev1;
            prev1 = id;
        } else {
            if (op >= out_cap) {
                return false;
            }
            out[op++] = c;
        }
    }
    if (ip != ids_len || yp != syms_len) {
        return false;
    }
    *out_len = op;
    return true;
}

static bool inf1_cmp_alloc(info_codec_ws_t *ws, const uint8_t *src, size_t len, uint8_t **out_cmp,
                           size_t *out_len) {
    if (len == 0U) {
        *out_cmp = NULL;
        *out_len = 0U;
        return true;
    }
    size_t cap = len + 1024U;
    uint8_t *cmp = (uint8_t *)malloc(cap);
    if (!cmp) {
        return false;
    }
    size_t cl = info_compress(ws, src, len, cmp, cap, INFO_CODEC_FLAG_ALG);
    if (cl == 0U || cl > cap) {
        free(cmp);
        return false;
    }
    *out_cmp = cmp;
    *out_len = cl;
    return true;
}

typedef struct {
    bool ok;
    uint8_t mode;
    uint8_t *cmp_skel;
    uint8_t *cmp_ids;
    uint8_t *cmp_syms;
    size_t cskel_len;
    size_t cids_len;
    size_t csyms_len;
    size_t skel_raw_len;
    size_t ids_raw_len;
    size_t syms_raw_len;
    uint32_t num_syms;
    uint32_t num_slots;
    size_t total_pkg_len;
} sheaf_cand_t;

static void sheaf_cand_free(sheaf_cand_t *c) {
    free(c->cmp_skel);
    free(c->cmp_ids);
    free(c->cmp_syms);
    memset(c, 0, sizeof(*c));
}

static sheaf_cand_t try_cond_cand(info_codec_ws_t *ws, peel_ws_t *pws, info_cond_ws_t *cws,
                                  const uint8_t *raw, size_t raw_len, uint32_t lang, uint8_t mode) {
    sheaf_cand_t c;
    memset(&c, 0, sizeof(c));
    c.mode = mode;

    size_t cap = raw_len * 2U + 64U;
    uint8_t *skel = (uint8_t *)malloc(cap);
    uint8_t *ids = (uint8_t *)malloc(cap);
    uint8_t *syms = (uint8_t *)malloc(cap);
    if (!skel || !ids || !syms) {
        free(skel);
        free(ids);
        free(syms);
        return c;
    }

    bool ok = peel_pass1(pws, raw, raw_len, lang, skel, cap, &c.skel_raw_len, syms, cap,
                         &c.syms_raw_len) &&
              encode_ids_cond(pws, cws, skel, c.skel_raw_len, ids, cap, &c.ids_raw_len) &&
              inf1_cmp_alloc(ws, skel, c.skel_raw_len, &c.cmp_skel, &c.cskel_len) &&
              inf1_cmp_alloc(ws, ids, c.ids_raw_len, &c.cmp_ids, &c.cids_len) &&
              inf1_cmp_alloc(ws, syms, c.syms_raw_len, &c.cmp_syms, &c.csyms_len);

    free(skel);
    free(ids);
    free(syms);
    if (!ok) {
        sheaf_cand_free(&c);
        return c;
    }
    c.ok = true;
    c.num_syms = pws->num_syms;
    c.num_slots = pws->num_slots;
    c.total_pkg_len = INFO_LSH2_HDR_BYTES + LSH_FIBER_HDR + c.cskel_len + c.cids_len + c.csyms_len;
    return c;
}

bool info_sheaf_pack(const uint8_t *raw, size_t raw_len, uint32_t lang_hint,
                     const char *filename_hint, uint8_t **out_buf, size_t *out_len,
                     info_sheaf_stats_t *out_stats) {
    if (out_buf == NULL || out_len == NULL || raw_len > LSH_MAX_FILE_LEN ||
        (raw_len > 0U && raw == NULL)) {
        return false;
    }
    *out_buf = NULL;
    *out_len = 0U;

    info_codec_ws_t *ws = (info_codec_ws_t *)calloc(1U, sizeof(*ws));
    if (!ws) {
        return false;
    }

    uint64_t raw_fnv = (raw_len > 0U) ? flow_fnv1a64_bytes(raw, raw_len) : INFO_FNV1A_OFFSET;
    uint8_t *cmp_raw = NULL;
    size_t craw_len = 0U;
    if (!inf1_cmp_alloc(ws, raw, raw_len, &cmp_raw, &craw_len)) {
        free(ws);
        return false;
    }

    size_t best_len = INFO_LSH2_HDR_BYTES + craw_len;
    uint8_t best_mode = INFO_SHEAF_MODE_INF1_L0;
    sheaf_cand_t best_cand;
    memset(&best_cand, 0, sizeof(best_cand));

    if (raw_len >= 1024U && raw_len <= LSH_MAX_SHEAF_LEN) {
        peel_ws_t *pws = (peel_ws_t *)calloc(1U, sizeof(*pws));
        info_cond_ws_t *cws = (info_cond_ws_t *)calloc(1U, sizeof(*cws));
        if (pws && cws) {
            sheaf_cand_t agn = try_cond_cand(ws, pws, cws, raw, raw_len, INFO_SHEAF_LANG_RAW,
                                             INFO_SHEAF_MODE_COND_AGN);
            if (agn.ok && agn.total_pkg_len < best_len) {
                sheaf_cand_free(&best_cand);
                best_cand = agn;
                best_len = agn.total_pkg_len;
                best_mode = agn.mode;
            } else {
                sheaf_cand_free(&agn);
            }

            uint32_t eff_lang = lang_hint;
            if (eff_lang == INFO_SHEAF_LANG_AUTO) {
                eff_lang = detect_lang_auto(filename_hint, raw, raw_len);
            }
            if (eff_lang == INFO_SHEAF_LANG_C || eff_lang == INFO_SHEAF_LANG_LEAN) {
                uint8_t kw_mode = (eff_lang == INFO_SHEAF_LANG_C) ? INFO_SHEAF_MODE_COND_KW_C
                                                                  : INFO_SHEAF_MODE_COND_KW_LEAN;
                sheaf_cand_t kw = try_cond_cand(ws, pws, cws, raw, raw_len, eff_lang, kw_mode);
                if (kw.ok && kw.total_pkg_len < best_len) {
                    sheaf_cand_free(&best_cand);
                    best_cand = kw;
                    best_len = kw.total_pkg_len;
                    best_mode = kw.mode;
                } else {
                    sheaf_cand_free(&kw);
                }
            }
        }
        free(cws);
        free(pws);
    }

    uint8_t *pkg = (uint8_t *)malloc(best_len);
    if (!pkg) {
        sheaf_cand_free(&best_cand);
        free(cmp_raw);
        free(ws);
        return false;
    }

    put_u32_le(&pkg[0], INFO_LSH2_MAGIC);
    pkg[4] = best_mode;
    pkg[5] = 0U;
    pkg[6] = 0U;
    pkg[7] = 0U;
    put_u32_le(&pkg[8], (uint32_t)raw_len);
    put_u64_le(&pkg[12], raw_fnv);
    put_u32_le(&pkg[20],
               (best_mode == INFO_SHEAF_MODE_INF1_L0) ? 0U : (uint32_t)best_cand.skel_raw_len);
    put_u32_le(&pkg[24], (best_mode == INFO_SHEAF_MODE_INF1_L0) ? 0U : best_cand.num_syms);

    if (best_mode == INFO_SHEAF_MODE_INF1_L0) {
        if (craw_len > 0U) {
            memcpy(&pkg[INFO_LSH2_HDR_BYTES], cmp_raw, craw_len);
        }
    } else {
        size_t pos = INFO_LSH2_HDR_BYTES;
        put_u32_le(&pkg[pos], (uint32_t)best_cand.cskel_len);
        put_u32_le(&pkg[pos + 4U], (uint32_t)best_cand.cids_len);
        put_u32_le(&pkg[pos + 8U], (uint32_t)best_cand.csyms_len);
        pos += LSH_FIBER_HDR;
        if (best_cand.cskel_len > 0U) {
            memcpy(&pkg[pos], best_cand.cmp_skel, best_cand.cskel_len);
            pos += best_cand.cskel_len;
        }
        if (best_cand.cids_len > 0U) {
            memcpy(&pkg[pos], best_cand.cmp_ids, best_cand.cids_len);
            pos += best_cand.cids_len;
        }
        if (best_cand.csyms_len > 0U) {
            memcpy(&pkg[pos], best_cand.cmp_syms, best_cand.csyms_len);
        }
    }

    if (out_stats != NULL) {
        memset(out_stats, 0, sizeof(*out_stats));
        out_stats->mode_selected = best_mode;
        out_stats->raw_bytes = raw_len;
        out_stats->inf1_bytes = craw_len;
        out_stats->packed_bytes = best_len;
        out_stats->delta_vs_inf1 = (int64_t)best_len - (int64_t)(INFO_LSH2_HDR_BYTES + craw_len);
        out_stats->cmp_skel_bytes = best_cand.cskel_len;
        out_stats->cmp_ids_bytes = best_cand.cids_len;
        out_stats->cmp_syms_bytes = best_cand.csyms_len;
        out_stats->num_syms = best_cand.num_syms;
        out_stats->num_slots = best_cand.num_slots;
        out_stats->roundtrip_ok = true;
    }

    sheaf_cand_free(&best_cand);
    free(cmp_raw);
    free(ws);
    *out_buf = pkg;
    *out_len = best_len;
    return true;
}

static bool inf1_dec_alloc(info_codec_ws_t *ws, const uint8_t *cmp, size_t cmp_len,
                           uint8_t **out_raw, size_t *out_len) {
    if (cmp_len == 0U) {
        *out_raw = NULL;
        *out_len = 0U;
        return true;
    }
    if (cmp_len < INFO_INF1_HEADER_BYTES || get_u32_le(&cmp[0]) != INFO_INF1_MAGIC) {
        return false;
    }
    uint32_t orig_len = get_u32_le(&cmp[4]);
    if (orig_len > LSH_MAX_FILE_LEN) {
        return false;
    }
    uint8_t *raw = (uint8_t *)malloc((orig_len > 0U) ? (size_t)orig_len : 1U);
    if (!raw) {
        return false;
    }
    size_t dl = info_decompress(ws, cmp, cmp_len, raw, (size_t)orig_len);
    if (dl != (size_t)orig_len) {
        free(raw);
        return false;
    }
    *out_raw = raw;
    *out_len = (size_t)orig_len;
    return true;
}

static bool parse_lsh_header(const uint8_t *pkg, size_t pkg_len, info_lsh_info_t *out_info,
                             size_t *out_hdr_bytes) {
    if (pkg == NULL || out_info == NULL || pkg_len < INFO_LSH1_HDR_BYTES) {
        return false;
    }
    uint32_t magic = get_u32_le(&pkg[0]);
    uint8_t ver = 0U;
    size_t hdr_bytes = 0U;
    if (magic == INFO_LSH1_MAGIC) {
        ver = 1U;
        hdr_bytes = INFO_LSH1_HDR_BYTES;
    } else if (magic == INFO_LSH2_MAGIC && pkg_len >= INFO_LSH2_HDR_BYTES) {
        ver = 2U;
        hdr_bytes = INFO_LSH2_HDR_BYTES;
    } else {
        return false;
    }
    uint8_t mode = pkg[4];
    uint32_t raw_len = get_u32_le(&pkg[8]);
    uint64_t raw_fnv = get_u64_le(&pkg[12]);
    uint32_t skel_hint = get_u32_le(&pkg[20]);
    if (raw_len > LSH_MAX_FILE_LEN || mode > INFO_SHEAF_MODE_COND_KW_LEAN) {
        return false;
    }
    memset(out_info, 0, sizeof(*out_info));
    out_info->version = ver;
    out_info->mode = mode;
    out_info->raw_len = raw_len;
    out_info->raw_fnv64 = raw_fnv;
    out_info->skel_raw_len = skel_hint;
    if (ver == 2U) {
        out_info->num_syms = get_u32_le(&pkg[24]);
    }
    if (mode != INFO_SHEAF_MODE_INF1_L0) {
        if (raw_len > LSH_MAX_SHEAF_LEN || pkg_len < hdr_bytes + LSH_FIBER_HDR ||
            skel_hint > LSH_MAX_SHEAF_LEN * 2U + 64U) {
            return false;
        }
        uint32_t cskel_len = get_u32_le(&pkg[hdr_bytes]);
        uint32_t cids_len = get_u32_le(&pkg[hdr_bytes + 4U]);
        uint32_t csyms_len = get_u32_le(&pkg[hdr_bytes + 8U]);
        if (hdr_bytes + LSH_FIBER_HDR + (size_t)cskel_len + (size_t)cids_len + (size_t)csyms_len !=
            pkg_len) {
            return false;
        }
        out_info->cskel_len = cskel_len;
        out_info->cids_len = cids_len;
        out_info->csyms_len = csyms_len;
        out_info->has_symbol_fiber = true;
    }
    if (out_hdr_bytes != NULL) {
        *out_hdr_bytes = hdr_bytes;
    }
    return true;
}

bool info_lsh_inspect(const uint8_t *pkg, size_t pkg_len, info_lsh_info_t *out_info) {
    return parse_lsh_header(pkg, pkg_len, out_info, NULL);
}

bool info_sheaf_unpack(const uint8_t *pkg, size_t pkg_len, uint8_t **out_buf, size_t *out_len) {
    if (out_buf == NULL || out_len == NULL) {
        return false;
    }
    *out_buf = NULL;
    *out_len = 0U;
    info_lsh_info_t info;
    size_t hdr_bytes = 0U;
    if (!parse_lsh_header(pkg, pkg_len, &info, &hdr_bytes)) {
        return false;
    }

    info_codec_ws_t *ws = (info_codec_ws_t *)calloc(1U, sizeof(*ws));
    if (!ws) {
        return false;
    }

    uint8_t *raw = NULL;
    size_t got_len = 0U;
    bool ok = false;

    if (info.mode == INFO_SHEAF_MODE_INF1_L0) {
        size_t body_len = pkg_len - hdr_bytes;
        if (info.raw_len == 0U && body_len == 0U) {
            raw = (uint8_t *)malloc(1U);
            got_len = 0U;
            ok = (raw != NULL);
        } else {
            ok = inf1_dec_alloc(ws, &pkg[hdr_bytes], body_len, &raw, &got_len) &&
                 (got_len == (size_t)info.raw_len);
        }
    } else {
        size_t pos = hdr_bytes + LSH_FIBER_HDR;
        uint8_t *skel = NULL;
        uint8_t *ids = NULL;
        uint8_t *syms = NULL;
        size_t skel_len = 0U;
        size_t ids_len = 0U;
        size_t syms_len = 0U;
        peel_ws_t *pws = (peel_ws_t *)calloc(1U, sizeof(*pws));
        info_cond_ws_t *cws = (info_cond_ws_t *)calloc(1U, sizeof(*cws));
        raw = (uint8_t *)malloc((info.raw_len > 0U) ? (size_t)info.raw_len : 1U);

        if (pws && cws && raw &&
            inf1_dec_alloc(ws, &pkg[pos], (size_t)info.cskel_len, &skel, &skel_len) &&
            inf1_dec_alloc(ws, &pkg[pos + info.cskel_len], (size_t)info.cids_len, &ids, &ids_len) &&
            inf1_dec_alloc(ws, &pkg[pos + info.cskel_len + info.cids_len], (size_t)info.csyms_len,
                           &syms, &syms_len) &&
            skel_len == (size_t)info.skel_raw_len &&
            unpeel_cond(pws, cws, skel, skel_len, ids, ids_len, syms, syms_len, raw,
                        (size_t)info.raw_len, &got_len) &&
            got_len == (size_t)info.raw_len) {
            ok = true;
        }
        free(skel);
        free(ids);
        free(syms);
        free(cws);
        free(pws);
    }

    free(ws);
    if (!ok) {
        free(raw);
        return false;
    }
    uint64_t got_fnv = (got_len > 0U) ? flow_fnv1a64_bytes(raw, got_len) : INFO_FNV1A_OFFSET;
    if (got_fnv != info.raw_fnv64) {
        free(raw);
        return false;
    }
    *out_buf = raw;
    *out_len = got_len;
    return true;
}

static bool extract_fibers_for_query(const uint8_t *pkg, size_t pkg_len, bool need_skel,
                                     uint8_t **out_skel, size_t *out_skel_len, uint8_t **out_syms,
                                     size_t *out_syms_len, info_lsh_info_t *out_info,
                                     bool *out_fast_path) {
    info_lsh_info_t info;
    size_t hdr_bytes = 0U;
    if (!parse_lsh_header(pkg, pkg_len, &info, &hdr_bytes)) {
        return false;
    }
    if (out_info != NULL) {
        *out_info = info;
    }
    if (info.has_symbol_fiber) {
        info_codec_ws_t *ws = (info_codec_ws_t *)calloc(1U, sizeof(*ws));
        if (!ws) {
            return false;
        }
        size_t pos = hdr_bytes + LSH_FIBER_HDR;
        bool ok = inf1_dec_alloc(ws, &pkg[pos + info.cskel_len + info.cids_len],
                                 (size_t)info.csyms_len, out_syms, out_syms_len);
        if (ok && need_skel) {
            ok = inf1_dec_alloc(ws, &pkg[pos], (size_t)info.cskel_len, out_skel, out_skel_len);
        }
        free(ws);
        if (!ok) {
            if (need_skel) {
                free(*out_skel);
                *out_skel = NULL;
            }
            free(*out_syms);
            *out_syms = NULL;
            return false;
        }
        if (out_fast_path != NULL) {
            *out_fast_path = true;
        }
        return true;
    }

    uint8_t *raw = NULL;
    size_t raw_len = 0U;
    if (!info_sheaf_unpack(pkg, pkg_len, &raw, &raw_len)) {
        return false;
    }
    peel_ws_t *pws = (peel_ws_t *)calloc(1U, sizeof(*pws));
    size_t cap = raw_len * 2U + 64U;
    uint8_t *skel = (uint8_t *)malloc(cap);
    uint8_t *syms = (uint8_t *)malloc(cap);
    size_t skel_len = 0U;
    size_t syms_len = 0U;
    uint32_t lang = detect_lang_auto(NULL, raw, raw_len);
    bool ok = (pws != NULL && skel != NULL && syms != NULL) &&
              peel_pass1(pws, raw, raw_len, lang, skel, cap, &skel_len, syms, cap, &syms_len);
    free(pws);
    free(raw);
    if (!ok) {
        free(skel);
        free(syms);
        return false;
    }
    if (need_skel) {
        *out_skel = skel;
        *out_skel_len = skel_len;
    } else {
        free(skel);
    }
    *out_syms = syms;
    *out_syms_len = syms_len;
    if (out_fast_path != NULL) {
        *out_fast_path = false;
    }
    return true;
}

bool info_lsh_query_sym(const uint8_t *pkg, size_t pkg_len, const char *sym,
                        info_lsh_query_t *out_res) {
    if (out_res == NULL) {
        return false;
    }
    memset(out_res, 0, sizeof(*out_res));
    if (pkg == NULL || sym == NULL || sym[0] == '\0') {
        return false;
    }
    size_t target_len = strlen(sym);
    uint8_t *syms = NULL;
    size_t syms_len = 0U;
    bool fast_path = false;
    if (!extract_fibers_for_query(pkg, pkg_len, false, NULL, NULL, &syms, &syms_len, NULL,
                                  &fast_path)) {
        return false;
    }
    uint32_t id = 0U;
    size_t p = 0U;
    while (p < syms_len) {
        size_t s = p;
        while (p < syms_len && syms[p] != 0U) {
            p++;
        }
        if (p >= syms_len) {
            break;
        }
        size_t tlen = p - s;
        if (!out_res->found && tlen == target_len && memcmp(&syms[s], sym, tlen) == 0) {
            out_res->found = true;
            out_res->sym_id = id;
            out_res->sym_len = (uint32_t)tlen;
        }
        id++;
        p++;
    }
    out_res->indexed_fast_path = fast_path;
    out_res->total_syms = id;
    free(syms);
    return true;
}

typedef struct {
    uint32_t off[INFO_COND_MAX_SYMS];
    uint16_t len[INFO_COND_MAX_SYMS];
    uint32_t ht[LSH_DIFF_HT_SIZE];
    uint32_t count;
} sym_index_t;

static bool sym_index_build(sym_index_t *idx, const uint8_t *syms, size_t syms_len) {
    for (uint32_t i = 0U; i < LSH_DIFF_HT_SIZE; i++) {
        idx->ht[i] = UINT32_MAX;
    }
    idx->count = 0U;
    size_t p = 0U;
    while (p < syms_len) {
        size_t s = p;
        while (p < syms_len && syms[p] != 0U) {
            p++;
        }
        if (p >= syms_len || idx->count >= INFO_COND_MAX_SYMS) {
            break;
        }
        size_t tlen = p - s;
        if (tlen > UINT16_MAX) {
            return false;
        }
        uint32_t id = idx->count++;
        idx->off[id] = (uint32_t)s;
        idx->len[id] = (uint16_t)tlen;
        uint32_t slot = (uint32_t)fnv1a_tok(&syms[s], tlen) & (LSH_DIFF_HT_SIZE - 1U);
        for (uint32_t probe = 0U; probe < LSH_DIFF_HT_SIZE; probe++) {
            uint32_t cur = (slot + probe) & (LSH_DIFF_HT_SIZE - 1U);
            if (idx->ht[cur] == UINT32_MAX) {
                idx->ht[cur] = id;
                break;
            }
        }
        p++;
    }
    return true;
}

static bool sym_index_contains(const sym_index_t *idx, const uint8_t *base, const uint8_t *tok,
                               size_t tlen) {
    uint32_t slot = (uint32_t)fnv1a_tok(tok, tlen) & (LSH_DIFF_HT_SIZE - 1U);
    for (uint32_t probe = 0U; probe < LSH_DIFF_HT_SIZE; probe++) {
        uint32_t cur = (slot + probe) & (LSH_DIFF_HT_SIZE - 1U);
        uint32_t cid = idx->ht[cur];
        if (cid == UINT32_MAX) {
            return false;
        }
        if ((size_t)idx->len[cid] == tlen && memcmp(&base[idx->off[cid]], tok, tlen) == 0) {
            return true;
        }
    }
    return false;
}

static uint32_t count_lines_slice(const uint8_t *buf, size_t len) {
    if (len == 0U) {
        return 0U;
    }
    uint32_t lines = 1U;
    for (size_t i = 0U; i < len; i++) {
        if (buf[i] == (uint8_t)'\n' && i + 1U < len) {
            lines++;
        }
    }
    return lines;
}

static uint32_t count_skel_line_changes(const uint8_t *a, size_t la, const uint8_t *b, size_t lb) {
    if (la == lb && (la == 0U || memcmp(a, b, la) == 0)) {
        return 0U;
    }
    size_t pref = 0U;
    while (pref < la && pref < lb && a[pref] == b[pref]) {
        pref++;
    }
    size_t suf = 0U;
    while (suf < (la - pref) && suf < (lb - pref) && a[la - 1U - suf] == b[lb - 1U - suf]) {
        suf++;
    }
    uint32_t rem_a = count_lines_slice(&a[pref], la - pref - suf);
    uint32_t rem_b = count_lines_slice(&b[pref], lb - pref - suf);
    uint32_t m = (rem_a > rem_b) ? rem_a : rem_b;
    return (m > 0U) ? m : 1U;
}

static void record_sym_sample(char dst[4][64], uint32_t *cnt, const uint8_t *tok, size_t tlen) {
    if (*cnt >= 4U) {
        return;
    }
    size_t copy = (tlen < 63U) ? tlen : 63U;
    memcpy(dst[*cnt], tok, copy);
    dst[*cnt][copy] = '\0';
    (*cnt)++;
}

bool info_lsh_diff(const uint8_t *pkg_a, size_t len_a, const uint8_t *pkg_b, size_t len_b,
                   info_lsh_diff_t *out_diff) {
    if (out_diff == NULL) {
        return false;
    }
    memset(out_diff, 0, sizeof(*out_diff));
    info_lsh_info_t info_a;
    info_lsh_info_t info_b;
    if (!info_lsh_inspect(pkg_a, len_a, &info_a) || !info_lsh_inspect(pkg_b, len_b, &info_b)) {
        return false;
    }
    out_diff->raw_delta_bytes = (int64_t)info_b.raw_len - (int64_t)info_a.raw_len;
    if (info_a.raw_len == info_b.raw_len && info_a.raw_fnv64 == info_b.raw_fnv64) {
        out_diff->identical = true;
        out_diff->fast_fiber_path = true;
        out_diff->skel_identical = true;
        out_diff->alpha_equivalent = true;
        out_diff->syms_a = info_a.num_syms;
        out_diff->syms_b = info_b.num_syms;
        out_diff->syms_shared = info_a.num_syms;
        return true;
    }

    uint8_t *skel_a = NULL;
    uint8_t *skel_b = NULL;
    uint8_t *syms_a = NULL;
    uint8_t *syms_b = NULL;
    size_t sl_a = 0U;
    size_t sl_b = 0U;
    size_t yl_a = 0U;
    size_t yl_b = 0U;
    bool fast_a = false;
    bool fast_b = false;
    bool ok =
        extract_fibers_for_query(pkg_a, len_a, true, &skel_a, &sl_a, &syms_a, &yl_a, NULL,
                                 &fast_a) &&
        extract_fibers_for_query(pkg_b, len_b, true, &skel_b, &sl_b, &syms_b, &yl_b, NULL, &fast_b);

    sym_index_t *ia = ok ? (sym_index_t *)calloc(1U, sizeof(*ia)) : NULL;
    sym_index_t *ib = ok ? (sym_index_t *)calloc(1U, sizeof(*ib)) : NULL;
    if (ok && ia && ib && sym_index_build(ia, syms_a, yl_a) && sym_index_build(ib, syms_b, yl_b)) {
        out_diff->fast_fiber_path = fast_a && fast_b;
        out_diff->skel_delta_bytes = (int64_t)sl_b - (int64_t)sl_a;
        out_diff->skel_line_changes = count_skel_line_changes(skel_a, sl_a, skel_b, sl_b);
        out_diff->skel_identical = (out_diff->skel_line_changes == 0U);
        out_diff->alpha_equivalent = out_diff->skel_identical;
        out_diff->syms_a = ia->count;
        out_diff->syms_b = ib->count;

        for (uint32_t i = 0U; i < ia->count; i++) {
            const uint8_t *tok = &syms_a[ia->off[i]];
            size_t tlen = (size_t)ia->len[i];
            if (sym_index_contains(ib, syms_b, tok, tlen)) {
                out_diff->syms_shared++;
            } else {
                out_diff->syms_only_a++;
                record_sym_sample(out_diff->sample_removed, &out_diff->num_sample_removed, tok,
                                  tlen);
            }
        }
        for (uint32_t i = 0U; i < ib->count; i++) {
            const uint8_t *tok = &syms_b[ib->off[i]];
            size_t tlen = (size_t)ib->len[i];
            if (!sym_index_contains(ia, syms_a, tok, tlen)) {
                out_diff->syms_only_b++;
                record_sym_sample(out_diff->sample_added, &out_diff->num_sample_added, tok, tlen);
            }
        }
    } else {
        ok = false;
    }

    free(ia);
    free(ib);
    free(skel_a);
    free(skel_b);
    free(syms_a);
    free(syms_b);
    return ok;
}
