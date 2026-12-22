/* SPDX-License-Identifier: MIT */
#include "info.h"
#include "info_bundle.h"
#include "info_cond_ring0.h"
#include "info_distill.h"
#include "info_entity.h"
#include "info_sheaf.h"

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

static int check(bool cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "INFO_HOST_TEST_FAIL: %s\n", msg);
        return 1;
    }
    return 0;
}

static bool write_file_bytes(const char *path, const void *data, size_t len) {
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    bool ok = (len == 0U) || (fwrite(data, 1U, len, fp) == len);
    if (fclose(fp) != 0) {
        ok = false;
    }
    return ok;
}

static int run_argv(char *const argv[]) {
    pid_t pid = fork();
    if (pid < 0) {
        return -1;
    }
    if (pid == 0) {
        execvp(argv[0], argv);
        _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            return -1;
        }
    }
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}

static void rm_rf_path(const char *path) {
    char *argv[4];
    char prog[] = "rm";
    char flag[] = "-rf";
    char arg[256];
    snprintf(arg, sizeof(arg), "%s", path);
    argv[0] = prog;
    argv[1] = flag;
    argv[2] = arg;
    argv[3] = NULL;
    (void)run_argv(argv);
}

static int test_cond_ws(void) {
    const uint8_t skel[] = "int fn(int a) {\n    return a + 1;\n}\n";
    uint32_t h0 = info_skel_ctx_hash(skel, sizeof(skel) - 1U, 4U);
    uint32_t h1 = info_skel_ctx_hash(skel, sizeof(skel) - 1U, 20U);
    if (check(h0 == info_skel_ctx_hash(skel, sizeof(skel) - 1U, 4U),
              "skel ctx hash deterministic") ||
        check(h0 != h1, "skel ctx hash distinguishes positions")) {
        return 1;
    }

    info_cond_ws_t *cws = (info_cond_ws_t *)calloc(1U, sizeof(*cws));
    if (check(cws != NULL, "alloc info_cond_ws_t")) {
        return 1;
    }
    info_cond_ws_reset(cws);

    /* Train trigram/bigram/skeleton/LRU state on (prev2=1, prev1=2) -> id=7. */
    info_cond_update_state(cws, h0, 0U, 0U, 1U, 0U, true);
    info_cond_update_state(cws, h0, 0U, 1U, 2U, 1U, true);
    info_cond_update_state(cws, h0, 1U, 2U, 7U, 2U, true);
    info_cond_update_state(cws, h1, 1U, 2U, 9U, 3U, true);

    uint32_t shortlist[INFO_COND_SHORTLIST_MAX];
    uint32_t out_n = 0U;
    info_cond_build_shortlist(cws, h0, 1U, 2U, 10U, shortlist, &out_n);

    bool has_7 = false;
    bool has_dup = false;
    for (uint32_t i = 0U; i < out_n; i++) {
        if (shortlist[i] == 7U) {
            has_7 = true;
        }
        for (uint32_t j = i + 1U; j < out_n; j++) {
            if (shortlist[i] == shortlist[j]) {
                has_dup = true;
            }
        }
    }
    free(cws);
    uint32_t null_out_n = 99U;
    info_cond_build_shortlist(NULL, h0, 1U, 2U, 10U, shortlist, &null_out_n);
    if (check(out_n > 0U && out_n <= INFO_COND_SHORTLIST_MAX, "shortlist count bounded") ||
        check(has_7, "shortlist recalls predicted id=7") ||
        check(!has_dup, "shortlist deduplicates candidates") ||
        check(null_out_n == 0U, "NULL cws zeros non-zero *out_n")) {
        return 1;
    }
    printf("  [PASS] T1 cond_ws\n");
    return 0;
}

static int test_lsh2_sheaf(void) {
    /* Repeated C helper body so conditional sheaf C keyword mode compresses cleanly. */
    const char *c_a = "/* alpha version */\n"
                      "static uint32_t compute_lane_sum(uint32_t left_val, uint32_t right_val) {\n"
                      "    uint32_t acc = left_val + right_val;\n"
                      "    if (acc > 100U) { return acc - 100U; }\n"
                      "    return acc;\n"
                      "}\n"
                      "static uint32_t compute_lane_prod(uint32_t left_val, uint32_t right_val) {\n"
                      "    uint32_t acc = left_val * right_val;\n"
                      "    if (acc > 100U) { return acc - 100U; }\n"
                      "    return acc;\n"
                      "}\n";
    /* Alpha-renamed comments + identifiers, identical structural skeleton. */
    const char *c_alpha =
        "/* beta version */\n"
        "static uint32_t compute_slot_sum(uint32_t lhs_num, uint32_t rhs_num) {\n"
        "    uint32_t tot = lhs_num + rhs_num;\n"
        "    if (tot > 100U) { return tot - 100U; }\n"
        "    return tot;\n"
        "}\n"
        "static uint32_t compute_slot_prod(uint32_t lhs_num, uint32_t rhs_num) {\n"
        "    uint32_t tot = lhs_num * rhs_num;\n"
        "    if (tot > 100U) { return tot - 100U; }\n"
        "    return tot;\n"
        "}\n";
    const char *c_struct =
        "static uint32_t compute_lane_sum(uint32_t left_val, uint32_t right_val) {\n"
        "    uint32_t acc = left_val ^ right_val;\n"
        "    for (uint32_t k = 0U; k < 4U; k++) { acc += k; }\n"
        "    return acc;\n"
        "}\n";
    const char *lean_src = "theorem add_zero_id (n : Nat) : n + 0 = n := by\n"
                           "  simp\n"
                           "def inc_val (x : Nat) : Nat := x + 1\n";

    uint8_t *pkg_a = NULL;
    uint8_t *pkg_alpha = NULL;
    uint8_t *pkg_struct = NULL;
    uint8_t *pkg_lean = NULL;
    uint8_t *pkg_auto = NULL;
    size_t len_a = 0U, len_alpha = 0U, len_struct = 0U, len_lean = 0U, len_auto = 0U;
    info_sheaf_stats_t st_a, st_lean, st_auto;
    memset(&st_a, 0, sizeof(st_a));
    memset(&st_lean, 0, sizeof(st_lean));
    memset(&st_auto, 0, sizeof(st_auto));

    if (check(info_sheaf_pack((const uint8_t *)c_a, strlen(c_a), INFO_SHEAF_LANG_C, "demo.c",
                              &pkg_a, &len_a, &st_a),
              "pack C sheaf A") ||
        check(info_sheaf_pack((const uint8_t *)c_alpha, strlen(c_alpha), INFO_SHEAF_LANG_C,
                              "demo.c", &pkg_alpha, &len_alpha, NULL),
              "pack C sheaf alpha") ||
        check(info_sheaf_pack((const uint8_t *)c_struct, strlen(c_struct), INFO_SHEAF_LANG_C,
                              "demo.c", &pkg_struct, &len_struct, NULL),
              "pack C sheaf struct") ||
        check(info_sheaf_pack((const uint8_t *)lean_src, strlen(lean_src), INFO_SHEAF_LANG_LEAN,
                              "Demo.lean", &pkg_lean, &len_lean, &st_lean),
              "pack Lean sheaf") ||
        check(info_sheaf_pack((const uint8_t *)c_a, strlen(c_a), INFO_SHEAF_LANG_AUTO,
                              "auto_hint.c", &pkg_auto, &len_auto, &st_auto),
              "pack auto C sheaf")) {
        free(pkg_a);
        free(pkg_alpha);
        free(pkg_struct);
        free(pkg_lean);
        free(pkg_auto);
        return 1;
    }

    uint8_t *raw_c = NULL, *raw_l = NULL;
    size_t raw_c_len = 0U, raw_l_len = 0U;
    bool rt_ok = info_sheaf_unpack(pkg_a, len_a, &raw_c, &raw_c_len) &&
                 (raw_c_len == strlen(c_a)) && (memcmp(raw_c, c_a, raw_c_len) == 0) &&
                 info_sheaf_unpack(pkg_lean, len_lean, &raw_l, &raw_l_len) &&
                 (raw_l_len == strlen(lean_src)) && (memcmp(raw_l, lean_src, raw_l_len) == 0);
    free(raw_c);
    free(raw_l);

    info_lsh_info_t inf_c, inf_l;
    memset(&inf_c, 0, sizeof(inf_c));
    memset(&inf_l, 0, sizeof(inf_l));
    bool inspect_ok = info_lsh_inspect(pkg_a, len_a, &inf_c) && (inf_c.raw_len == strlen(c_a)) &&
                      info_lsh_inspect(pkg_lean, len_lean, &inf_l) &&
                      (inf_l.raw_len == strlen(lean_src));

    info_lsh_query_t q_hit, q_miss;
    memset(&q_hit, 0, sizeof(q_hit));
    memset(&q_miss, 0, sizeof(q_miss));
    bool q_ok = info_lsh_query_sym(pkg_a, len_a, "compute_lane_prod", &q_hit) && q_hit.found &&
                info_lsh_query_sym(pkg_a, len_a, "nonexistent_sym_999", &q_miss) && !q_miss.found;

    info_lsh_diff_t d_same, d_alpha, d_struct;
    memset(&d_same, 0, sizeof(d_same));
    memset(&d_alpha, 0, sizeof(d_alpha));
    memset(&d_struct, 0, sizeof(d_struct));
    bool diff_ok = info_lsh_diff(pkg_a, len_a, pkg_a, len_a, &d_same) && d_same.identical &&
                   info_lsh_diff(pkg_a, len_a, pkg_alpha, len_alpha, &d_alpha) &&
                   !d_alpha.identical && d_alpha.alpha_equivalent && d_alpha.skel_identical &&
                   info_lsh_diff(pkg_a, len_a, pkg_struct, len_struct, &d_struct) &&
                   !d_struct.identical && !d_struct.alpha_equivalent;

    bool stats_ok = st_a.roundtrip_ok && st_lean.roundtrip_ok && st_auto.roundtrip_ok &&
                    (st_a.packed_bytes == len_a);

    free(pkg_a);
    free(pkg_alpha);
    free(pkg_struct);
    free(pkg_lean);
    free(pkg_auto);

    if (check(rt_ok && inspect_ok && q_ok && diff_ok && stats_ok,
              "LSH2 pack/unpack/inspect/query/diff invariants")) {
        return 1;
    }
    printf("  [PASS] T2 lsh2_sheaf (C+Lean+Auto)\n");
    return 0;
}

static bool has_bundle_path(const info_bundle_query_t *q, const char *rel_path) {
    for (uint32_t i = 0U; i < q->match_count; i++) {
        if (strcmp(q->paths[i], rel_path) == 0) {
            return true;
        }
    }
    return false;
}

static int test_lshb_bundle(void) {
    char dir_a[128], dir_b[128], dir_out[128];
    snprintf(dir_a, sizeof(dir_a), "build/test_host_lshb_a_%ld", (long)getpid());
    snprintf(dir_b, sizeof(dir_b), "build/test_host_lshb_b_%ld", (long)getpid());
    snprintf(dir_out, sizeof(dir_out), "build/test_host_lshb_out_%ld", (long)getpid());
    rm_rf_path(dir_a);
    rm_rf_path(dir_b);
    rm_rf_path(dir_out);

    if (check(mkdir(dir_a, 0755) == 0 && mkdir(dir_b, 0755) == 0, "mkdir lshb dirs")) {
        return 1;
    }

    char p_c1[256], p_h1[256], p_md1[256], p_sym[256], p_sub[256], p_subf[256];
    snprintf(p_c1, sizeof(p_c1), "%s/mod.c", dir_a);
    snprintf(p_h1, sizeof(p_h1), "%s/mod.h", dir_a);
    snprintf(p_md1, sizeof(p_md1), "%s/notes.md", dir_a);
    snprintf(p_sym, sizeof(p_sym), "%s/escape_link.txt", dir_a);
    snprintf(p_sub, sizeof(p_sub), "%s/sub", dir_a);
    snprintf(p_subf, sizeof(p_subf), "%s/sub/nested.txt", dir_a);

    const char *mod_h = "int bundle_target_fn(int x);\n";
    const char *mod_c = "#include \"mod.h\"\n"
                        "int bundle_target_fn(int x) {\n"
                        "    int local_acc = x * 3;\n"
                        "    return local_acc + 5;\n"
                        "}\n";
    const char *notes_md = "# Bundle Notes\nDescribes `bundle_target_fn`.\n";
    const char *nested_txt = "nested payload line\n";

    if (check(mkdir(p_sub, 0755) == 0 && write_file_bytes(p_h1, mod_h, strlen(mod_h)) &&
                  write_file_bytes(p_c1, mod_c, strlen(mod_c)) &&
                  write_file_bytes(p_md1, notes_md, strlen(notes_md)) &&
                  write_file_bytes(p_subf, nested_txt, strlen(nested_txt)),
              "write dir_a files")) {
        rm_rf_path(dir_a);
        rm_rf_path(dir_b);
        return 1;
    }
    /* Create a symlink inside dir_a; pack_dir_ex must skip it (O_NOFOLLOW/lstat). */
    (void)symlink("/etc/hosts", p_sym);

    /* dir_b: alpha-equivalent mod.c, unchanged mod.h, added extra.c, removed notes.md. */
    char pb_c[256], pb_h[256], pb_add[256];
    snprintf(pb_c, sizeof(pb_c), "%s/mod.c", dir_b);
    snprintf(pb_h, sizeof(pb_h), "%s/mod.h", dir_b);
    snprintf(pb_add, sizeof(pb_add), "%s/extra.c", dir_b);
    const char *mod_c_alpha = "#include \"mod.h\"\n"
                              "int bundle_target_fn(int y) {\n"
                              "    int renamed_acc = y * 3;\n"
                              "    return renamed_acc + 5;\n"
                              "}\n";
    const char *extra_c = "int extra_worker_fn(int z) { return z + 9; }\n";
    if (check(write_file_bytes(pb_h, mod_h, strlen(mod_h)) &&
                  write_file_bytes(pb_c, mod_c_alpha, strlen(mod_c_alpha)) &&
                  write_file_bytes(pb_add, extra_c, strlen(extra_c)),
              "write dir_b files")) {
        rm_rf_path(dir_a);
        rm_rf_path(dir_b);
        return 1;
    }

    uint8_t *b_cmp = NULL, *b_fast = NULL, *b_b = NULL;
    size_t l_cmp = 0U, l_fast = 0U, l_b = 0U;
    info_bundle_stats_t st_cmp, st_fast, st_insp;
    memset(&st_cmp, 0, sizeof(st_cmp));
    memset(&st_fast, 0, sizeof(st_fast));
    memset(&st_insp, 0, sizeof(st_insp));

    bool pack_ok =
        info_bundle_pack_dir(dir_a, &b_cmp, &l_cmp, &st_cmp) &&
        info_bundle_pack_dir_ex(dir_a, INFO_BUNDLE_IDX_FAST, &b_fast, &l_fast, &st_fast) &&
        info_bundle_pack_dir_ex(dir_b, INFO_BUNDLE_IDX_FAST, &b_b, &l_b, NULL);
    bool insp_ok = pack_ok && info_bundle_inspect(b_fast, l_fast, true, &st_insp) &&
                   (st_insp.num_files == 4U) && (st_insp.num_global_syms > 0U);

    info_bundle_query_t q_cmp, q_fast, q_miss, q_sym;
    memset(&q_cmp, 0, sizeof(q_cmp));
    memset(&q_fast, 0, sizeof(q_fast));
    memset(&q_miss, 0, sizeof(q_miss));
    memset(&q_sym, 0, sizeof(q_sym));
    bool q_ok = pack_ok && info_bundle_query_sym(b_cmp, l_cmp, "bundle_target_fn", &q_cmp) &&
                q_cmp.found && has_bundle_path(&q_cmp, "mod.c") &&
                info_bundle_query_sym(b_fast, l_fast, "bundle_target_fn", &q_fast) &&
                q_fast.found && (q_fast.file_chunks_decompressed == 0U) &&
                has_bundle_path(&q_fast, "mod.c") && has_bundle_path(&q_fast, "mod.h") &&
                info_bundle_query_sym(b_fast, l_fast, "escape_link", &q_sym) && !q_sym.found &&
                info_bundle_query_sym(b_fast, l_fast, "no_such_symbol_xyz", &q_miss) &&
                !q_miss.found;

    info_bundle_diff_t diff;
    memset(&diff, 0, sizeof(diff));
    bool diff_ok = pack_ok && info_bundle_diff(b_fast, l_fast, b_b, l_b, &diff) &&
                   !diff.identical && (diff.unchanged_count == 1U) && (diff.added_count == 1U) &&
                   (diff.removed_count == 2U) && (diff.modified_count == 1U);

    bool unpack_ok = pack_ok && info_bundle_unpack_dir(b_fast, l_fast, dir_out);
    if (unpack_ok) {
        char out_c[256];
        snprintf(out_c, sizeof(out_c), "%s/mod.c", dir_out);
        FILE *fp = fopen(out_c, "rb");
        char buf[256];
        size_t nr = (fp != NULL) ? fread(buf, 1U, sizeof(buf), fp) : 0U;
        if (fp != NULL) {
            (void)fclose(fp);
        }
        unpack_ok = (nr == strlen(mod_c)) && (memcmp(buf, mod_c, nr) == 0);
    }

    /* Unpack into /tmp/... (OS symlink ancestor on macOS) must succeed cleanly. */
    char tmp_out[128];
    snprintf(tmp_out, sizeof(tmp_out), "/tmp/info_host_unpack_%ld", (long)getpid());
    rm_rf_path(tmp_out);
    bool tmp_unpack_ok = pack_ok && info_bundle_unpack_dir(b_fast, l_fast, tmp_out);
    if (tmp_unpack_ok) {
        char tmp_subf[256];
        snprintf(tmp_subf, sizeof(tmp_subf), "%s/sub/nested.txt", tmp_out);
        FILE *fp = fopen(tmp_subf, "rb");
        char buf[64];
        size_t nr = (fp != NULL) ? fread(buf, 1U, sizeof(buf), fp) : 0U;
        if (fp != NULL) {
            (void)fclose(fp);
        }
        tmp_unpack_ok = (nr == strlen(nested_txt)) && (memcmp(buf, nested_txt, nr) == 0);
    }
    rm_rf_path(tmp_out);

    /* O_NOFOLLOW unpack defense: symlinked file or symlinked subdir beneath out_dir must fail. */
    char dir_trap[128], trap_file[256], trap_sink[256];
    snprintf(dir_trap, sizeof(dir_trap), "build/test_host_lshb_trap_%ld", (long)getpid());
    snprintf(trap_file, sizeof(trap_file), "%s/mod.c", dir_trap);
    snprintf(trap_sink, sizeof(trap_sink), "%s/sink.txt", dir_trap);
    rm_rf_path(dir_trap);
    bool trap_ok = false;
    if (mkdir(dir_trap, 0755) == 0 && write_file_bytes(trap_sink, "KEEP", 4U) &&
        symlink("sink.txt", trap_file) == 0) {
        trap_ok = pack_ok && !info_bundle_unpack_dir(b_fast, l_fast, dir_trap);
    }
    rm_rf_path(dir_trap);

    char dir_sub_trap[128], trap_subdir[256], trap_realdir[256];
    snprintf(dir_sub_trap, sizeof(dir_sub_trap), "build/test_host_lshb_subtrap_%ld",
             (long)getpid());
    snprintf(trap_subdir, sizeof(trap_subdir), "%s/sub", dir_sub_trap);
    snprintf(trap_realdir, sizeof(trap_realdir), "%s/real_sub", dir_sub_trap);
    rm_rf_path(dir_sub_trap);
    bool sub_trap_ok = false;
    if (mkdir(dir_sub_trap, 0755) == 0 && mkdir(trap_realdir, 0755) == 0 &&
        symlink("real_sub", trap_subdir) == 0) {
        sub_trap_ok = pack_ok && !info_bundle_unpack_dir(b_fast, l_fast, dir_sub_trap);
    }
    rm_rf_path(dir_sub_trap);

    /* Reject invalid/corrupt bundle buffer. */
    const uint8_t bad_buf[16] = {0};
    bool bad_ok = !info_bundle_inspect(bad_buf, sizeof(bad_buf), true, &st_insp) &&
                  !info_bundle_unpack_dir(bad_buf, sizeof(bad_buf), dir_out);

    free(b_cmp);
    free(b_fast);
    free(b_b);
    rm_rf_path(dir_a);
    rm_rf_path(dir_b);
    rm_rf_path(dir_out);

    if (check(pack_ok && insp_ok && q_ok && diff_ok && unpack_ok && tmp_unpack_ok && trap_ok &&
                  sub_trap_ok && bad_ok,
              "LSHB pack/inspect/query/diff/unpack & O_NOFOLLOW symlink defense")) {
        return 1;
    }
    printf("  [PASS] T3 lshb_bundle (COMPACT+FAST+O_NOFOLLOW)\n");
    return 0;
}

static bool has_entity_named(const info_entity_index_t *idx, const char *name,
                             info_entity_kind_t kind) {
    for (uint32_t i = 0U; i < idx->count; i++) {
        if (idx->entities[i].kind == kind && strcmp(idx->entities[i].name, name) == 0) {
            return true;
        }
    }
    return false;
}

static bool has_concept_hit(const info_concept_result_t *cr, const char *name, uint32_t hop) {
    for (uint32_t i = 0U; i < cr->hit_count; i++) {
        if (strcmp(cr->hits[i].name, name) == 0 && cr->hits[i].hop == hop) {
            return true;
        }
    }
    return false;
}

static int run_t3_hop3_boost_case(bool eight_high_decoys, bool *out_found_target) {
    char c_src[16384];
    size_t pos = 0U;
    int n = snprintf(c_src + pos, sizeof(c_src) - pos,
                     "int unrelated_helper(int x) {\n"
                     "    return x + 7;\n"
                     "}\n"
                     "int target_leaf(int b_target) {\n"
                     "    return b_target + 1;\n"
                     "}\n"
                     "int quartz_prism_lens_seed_a(int quartz, int prism, int lens) {\n"
                     "    return quartz + prism + lens + target_leaf(1);\n"
                     "}\n"
                     "int quartz_prism_lens_seed_b(int quartz, int prism, int lens) {\n"
                     "    return quartz + prism + lens + target_leaf(2);\n"
                     "}\n");
    if (n < 0 || (size_t)n >= sizeof(c_src) - pos) {
        return 1;
    }
    pos += (size_t)n;

    for (uint32_t i = 0U; i < 22U; i++) {
        const char *extra = (i < 5U) ? (eight_high_decoys ? "int b_target = 0; "
                                                          : "int b_target = 0; int b_high_x = 0; ")
                                     : "";
        n = snprintf(c_src + pos, sizeof(c_src) - pos,
                     "int quartz_prism_lens_fill_%02u(int quartz, int prism, int lens) {\n"
                     "    %sreturn quartz + prism + lens + %u;\n"
                     "}\n",
                     i, extra, i);
        if (n < 0 || (size_t)n >= sizeof(c_src) - pos) {
            return 1;
        }
        pos += (size_t)n;
    }

    uint32_t n_high = eight_high_decoys ? 8U : 1U;
    uint32_t n_mid = eight_high_decoys ? 0U : 7U;
    for (uint32_t i = 0U; i < n_high; i++) {
        n = snprintf(c_src + pos, sizeof(c_src) - pos,
                     "int high_decoy_%u(int b_high_x) {\n"
                     "    return b_high_x + %u;\n"
                     "}\n",
                     i, i);
        if (n < 0 || (size_t)n >= sizeof(c_src) - pos) {
            return 1;
        }
        pos += (size_t)n;
    }
    for (uint32_t i = 0U; i < n_mid; i++) {
        n = snprintf(c_src + pos, sizeof(c_src) - pos,
                     "int mid_decoy_%u(int val) {\n"
                     "    int b_mid_x = val + %u;\n"
                     "    return b_mid_x;\n"
                     "}\n",
                     i, i);
        if (n < 0 || (size_t)n >= sizeof(c_src) - pos) {
            return 1;
        }
        pos += (size_t)n;
    }

    const char *md_src = "# Overview\n"
                         "The quartz prism mentions `b_mid_x` in design notes.\n"
                         "The lens tracks b_target and `b_high_x` safely.\n";

    info_entity_index_t idx;
    memset(&idx, 0, sizeof(idx));
    if (check(info_entity_extract_buf("README.md", (const uint8_t *)md_src, strlen(md_src),
                                      INFO_TOPO_HEADING, &idx) &&
                  info_entity_extract_buf("core.c", (const uint8_t *)c_src, pos, INFO_TOPO_BRACE,
                                          &idx) &&
                  info_entity_build_graph(&idx),
              "extract+graph T3 hop3 boost")) {
        info_entity_index_free(&idx);
        return 1;
    }

    info_concept_result_t cr;
    memset(&cr, 0, sizeof(cr));
    if (check(info_entity_concept_search_buf(&idx, "quartz prism lens", 16384U, &cr),
              "concept search buf T3 hop3 boost")) {
        info_entity_index_free(&idx);
        return 1;
    }
    *out_found_target = has_concept_hit(&cr, "target_leaf", 1U);
    info_entity_concept_free(&cr);
    info_entity_index_free(&idx);
    return 0;
}

static int test_entity_engine(void) {
    /* 1. 3-topology extraction (brace, indent, heading/diff), diff_indices & impact. */
    const char *c_a = "int leaf_fn(int x) {\n    return x + 10;\n}\n"
                      "int mid_fn(int y) {\n    return leaf_fn(y) * 2;\n}\n"
                      "int top_fn(int z) {\n    return mid_fn(z) + 1;\n}\n";
    const char *c_b = "int leaf_fn(int x) {\n    /* cosmetic */\n    return  x + 10;\n}\n"
                      "int mid_fn(int y) {\n    return leaf_fn(y) * 3;\n}\n"
                      "int top_fn(int z) {\n    return mid_fn(z) + 1;\n}\n";
    const char *py_src = "class Worker:\n    def run_task(self, x):\n        return x + 1\n";
    const char *md_src = "# Guide\nText about `leaf_fn`.\n";
    const char *diff_src =
        "diff --git a/a.c b/a.c\n--- a/a.c\n+++ b/a.c\n@@ -1,2 +1,3 @@ int f\n int f(void){\n+return 1;\n }\n";

    info_entity_index_t ia, ib;
    memset(&ia, 0, sizeof(ia));
    memset(&ib, 0, sizeof(ib));
    if (check(info_entity_extract_buf("core.c", (const uint8_t *)c_a, strlen(c_a), INFO_TOPO_AUTO,
                                      &ia) &&
                  info_entity_extract_buf("worker.py", (const uint8_t *)py_src, strlen(py_src),
                                          INFO_TOPO_AUTO, &ia) &&
                  info_entity_extract_buf("GUIDE.md", (const uint8_t *)md_src, strlen(md_src),
                                          INFO_TOPO_AUTO, &ia) &&
                  info_entity_extract_buf("p.diff", (const uint8_t *)diff_src, strlen(diff_src),
                                          INFO_TOPO_AUTO, &ia) &&
                  info_entity_extract_buf("core.c", (const uint8_t *)c_b, strlen(c_b),
                                          INFO_TOPO_BRACE, &ib),
              "extract 3 topologies")) {
        info_entity_index_free(&ia);
        info_entity_index_free(&ib);
        return 1;
    }

    bool topo_ok = has_entity_named(&ia, "leaf_fn", INFO_ENT_FN) &&
                   has_entity_named(&ia, "Worker", INFO_ENT_TYPE) &&
                   has_entity_named(&ia, "run_task", INFO_ENT_FN) &&
                   has_entity_named(&ia, "Guide", INFO_ENT_SECTION) &&
                   has_entity_named(&ia, "a.c@L4", INFO_ENT_HUNK);

    info_entity_diff_t ed;
    memset(&ed, 0, sizeof(ed));
    bool ed_ok = info_entity_diff_indices(&ia, &ib, &ed) && (ed.mod_cosmetic_count == 1U) &&
                 (ed.mod_semantic_count == 1U) && (ed.unchanged_count == 1U);
    info_entity_diff_free(&ed);

    bool graph_ok = info_entity_build_graph(&ia);
    info_impact_result_t imp;
    memset(&imp, 0, sizeof(imp));
    bool h1 = false, h2 = false;
    bool imp_ok = graph_ok && info_entity_impact(&ia, "leaf_fn", 2U, &imp) &&
                  (imp.epistemic_state == INFO_EPIST_EXACT) && (imp.def_count == 1U);
    for (uint32_t i = 0U; i < imp.hit_count; i++) {
        if (imp.hits[i].hop == 1U && strcmp(imp.hits[i].name, "mid_fn") == 0) {
            h1 = true;
        }
        if (imp.hits[i].hop == 2U && strcmp(imp.hits[i].name, "top_fn") == 0) {
            h2 = true;
        }
    }
    info_entity_impact_free(&imp);
    bool abs_ok = info_entity_impact(&ia, "absent_symbol_xyz", 2U, &imp) &&
                  (imp.epistemic_state == INFO_EPIST_ABSENT) && (imp.def_count == 0U);
    info_entity_impact_free(&imp);
    info_entity_index_free(&ia);
    info_entity_index_free(&ib);

    if (check(topo_ok && ed_ok && imp_ok && h1 && h2 && abs_ok,
              "3 topologies + diff_indices + impact")) {
        return 1;
    }

    /* 2. T3 Hop 3 regression: single +6 boost + re-sort without appending new nodes. */
    bool found_promoted = false;
    bool found_overboosted = true;
    if (run_t3_hop3_boost_case(false, &found_promoted) != 0 ||
        run_t3_hop3_boost_case(true, &found_overboosted) != 0 ||
        check(found_promoted && !found_overboosted,
              "T3 Hop 3 single +6 boost & re-sort without new nodes")) {
        return 1;
    }

    /* 3. POSIX index_dir, diff_dirs, diff_git (incl. invalid rev rejection) & concept_search. */
    char repo[128], repo2[128];
    snprintf(repo, sizeof(repo), "build/test_host_git_%ld", (long)getpid());
    snprintf(repo2, sizeof(repo2), "build/test_host_dir2_%ld", (long)getpid());
    rm_rf_path(repo);
    rm_rf_path(repo2);
    if (check(mkdir(repo, 0755) == 0 && mkdir(repo2, 0755) == 0, "mkdir entity posix dirs")) {
        return 1;
    }

    char p_c[256], p_md[256], p2_c[256];
    snprintf(p_c, sizeof(p_c), "%s/core.c", repo);
    snprintf(p_md, sizeof(p_md), "%s/README.md", repo);
    snprintf(p2_c, sizeof(p2_c), "%s/core.c", repo2);

    const char *v1_c = "int calibrate_flux(int raw) {\n"
                       "    return (raw < 0) ? 0 : raw * 4;\n"
                       "}\n"
                       "int spin_idle(int n) { return n + 1; }\n";
    const char *v1_md = "# Thermal Calibration\n"
                        "Overheating drift is corrected using `calibrate_flux` during warmup.\n";
    const char *v2_c = "int calibrate_flux(int raw) {\n"
                       "    return (raw < 0) ? 0 : raw * 5 + 1;\n"
                       "}\n"
                       "int spin_idle(int n) { return n + 1; }\n"
                       "int renew_lease_tok(int slot, int ttl) {\n"
                       "    return (ttl <= 0) ? -1 : slot + ttl;\n"
                       "}\n";

    if (check(write_file_bytes(p_c, v1_c, strlen(v1_c)) &&
                  write_file_bytes(p_md, v1_md, strlen(v1_md)) &&
                  write_file_bytes(p2_c, v2_c, strlen(v2_c)),
              "write git/dir test files")) {
        rm_rf_path(repo);
        rm_rf_path(repo2);
        return 1;
    }

    char *g_init[] = {"git", "-C", repo, "init", "-q", NULL};
    char *g_user[] = {"git", "-C", repo, "config", "user.name", "Tester", NULL};
    char *g_mail[] = {"git", "-C", repo, "config", "user.email", "tester@example.invalid", NULL};
    char *g_add[] = {"git", "-C", repo, "add", ".", NULL};
    char *g_c1[] = {"git", "-C", repo, "commit", "-q", "-m", "Baseline", NULL};
    if (check(run_argv(g_init) == 0 && run_argv(g_user) == 0 && run_argv(g_mail) == 0 &&
                  run_argv(g_add) == 0 && run_argv(g_c1) == 0,
              "git init + commit 1")) {
        rm_rf_path(repo);
        rm_rf_path(repo2);
        return 1;
    }
    if (check(write_file_bytes(p_c, v2_c, strlen(v2_c)), "write v2 core.c")) {
        rm_rf_path(repo);
        rm_rf_path(repo2);
        return 1;
    }
    char *g_c2[] = {"git", "-C", repo, "commit",
                    "-q",  "-a", "-m", "Prevent session exhaustion via `renew_lease_tok`",
                    NULL};
    if (check(run_argv(g_c2) == 0, "git commit 2")) {
        rm_rf_path(repo);
        rm_rf_path(repo2);
        return 1;
    }

    info_entity_diff_t gd, dd;
    memset(&gd, 0, sizeof(gd));
    memset(&dd, 0, sizeof(dd));
    bool rev_reject_ok = !info_entity_diff_git(repo, "--evil-flag", "HEAD", &gd) &&
                         !info_entity_diff_git(repo, "; rm -rf /", "HEAD", &gd) &&
                         !info_entity_diff_git(repo, "a..b", "HEAD", &gd);
    bool git_diff_ok = info_entity_diff_git(repo, "HEAD~1", "HEAD", &gd) &&
                       (gd.mod_semantic_count == 1U) && (gd.added_count == 1U) &&
                       (gd.unchanged_count == 1U);
    info_entity_diff_free(&gd);

    bool dir_diff_ok = info_entity_diff_dirs(repo, repo2, &dd) && (dd.mod_semantic_count == 0U) &&
                       (dd.unchanged_count == 3U) && (dd.removed_count == 1U);
    info_entity_diff_free(&dd);

    info_entity_index_t idx_dir;
    memset(&idx_dir, 0, sizeof(idx_dir));
    bool idx_dir_ok = info_entity_index_dir(repo, &idx_dir) && info_entity_build_graph(&idx_dir);

    info_concept_result_t cr;
    memset(&cr, 0, sizeof(cr));
    bool cs_doc_ok =
        idx_dir_ok &&
        info_entity_concept_search(repo, &idx_dir, "overheating drift", 1024U, false, &cr) &&
        (cr.rendered_len <= 1024U) && (cr.query_bits_q12 > 0U);
    if (cs_doc_ok) {
        bool hit_fn = false;
        for (uint32_t i = 0U; i < cr.hit_count && i < 3U; i++) {
            if (strcmp(cr.hits[i].name, "calibrate_flux") == 0) {
                hit_fn = true;
            }
        }
        cs_doc_ok = hit_fn;
    }
    info_entity_concept_free(&cr);

    bool cs_git_ok =
        idx_dir_ok &&
        info_entity_concept_search(repo, &idx_dir, "session exhaustion", 1024U, true, &cr) &&
        (cr.git_commits_scanned >= 2U) && (cr.rendered_len <= 1024U);
    if (cs_git_ok) {
        bool hit_tok = false;
        for (uint32_t i = 0U; i < cr.hit_count && i < 3U; i++) {
            if (strcmp(cr.hits[i].name, "renew_lease_tok") == 0) {
                hit_tok = true;
            }
        }
        cs_git_ok = hit_tok;
    }
    info_entity_concept_free(&cr);

    bool cs_trunc_ok =
        idx_dir_ok &&
        info_entity_concept_search(repo, &idx_dir, "overheating drift", 96U, true, &cr) &&
        (cr.rendered_len <= 96U) && (cr.epistemic_state == INFO_EPIST_TRUNCATED);
    info_entity_concept_free(&cr);

    info_entity_index_free(&idx_dir);
    rm_rf_path(repo);
    rm_rf_path(repo2);

    if (check(rev_reject_ok, "entity diff_git rejects invalid revs") ||
        check(git_diff_ok, "entity diff_git HEAD~1..HEAD") ||
        check(dir_diff_ok, "entity diff_dirs") || check(cs_doc_ok, "entity concept_search doc") ||
        check(cs_git_ok, "entity concept_search git") ||
        check(cs_trunc_ok, "entity concept_search max_out_bytes truncation")) {
        return 1;
    }
    printf("  [PASS] T4 entity_engine (3-topo+T3+POSIX+git)\n");
    return 0;
}

static int test_distill_engine(void) {
    /* 1. info_buf_* primitives */
    info_buf_t b;
    memset(&b, 0, sizeof(b));
    if (check(info_buf_reserve(&b, 32U) && info_buf_append(&b, "abc", 3U) &&
                  info_buf_append_str(&b, "def") && info_buf_append_ch(&b, '!') && (b.len == 7U) &&
                  (memcmp(b.data, "abcdef!", 7U) == 0),
              "info_buf_* operations")) {
        info_buf_free(&b);
        return 1;
    }
    info_buf_free(&b);

    /* 2. info_host_* codec wrapper */
    info_host_ctx_t *ictx = info_host_create();
    if (check(ictx != NULL, "info_host_create")) {
        return 1;
    }
    const char *sample = "alpha beta gamma alpha beta gamma alpha beta gamma 12345\n";
    size_t slen = strlen(sample);
    uint64_t fast_bits = 0ULL, win_bits = 0ULL, win_max = 0ULL, spike_off = 0ULL;
    uint64_t cur_bits = 0ULL, cond_bits = 0ULL, cond_max = 0ULL;
    uint8_t *cmp = NULL, *dec = NULL;
    size_t cmp_len = 0U, dec_len = 0U;

    bool host_ok =
        info_host_eval_fast(ictx, (const uint8_t *)sample, slen, &fast_bits) &&
        (fast_bits > 0ULL) &&
        info_host_eval_window(ictx, NULL, 0U, (const uint8_t *)sample, slen, &win_bits, &win_max,
                              &spike_off) &&
        (win_bits > 0ULL) &&
        info_host_eval_cond(ictx, (const uint8_t *)"alpha beta ", 11U, (const uint8_t *)sample,
                            slen, &cur_bits, &cond_bits, &cond_max) &&
        (cur_bits > 0ULL) && (cond_bits > 0ULL) &&
        info_host_compress_inf1(ictx, (const uint8_t *)sample, slen, &cmp, &cmp_len) &&
        info_host_decompress_inf1(ictx, cmp, cmp_len, &dec, &dec_len) && (dec_len == slen) &&
        (memcmp(dec, sample, slen) == 0);
    free(cmp);
    free(dec);
    if (check(host_ok, "info_host_* eval + INF1 roundtrip")) {
        info_host_free(ictx);
        return 1;
    }

    /* 3. Build multi-line synthetic log w/ ANSI + CRLF + a distinct error spike for distill. */
    info_buf_t raw_log;
    memset(&raw_log, 0, sizeof(raw_log));
    for (uint32_t i = 0U; i < 60U; i++) {
        char line[160];
        int n = 0;
        if (i == 35U) {
            n = snprintf(
                line, sizeof(line),
                "\x1b[31mERROR: reactor_core_timeout fault_code=0xDEAD99 at line %u\x1b[0m\r\n",
                i + 1U);
        } else {
            n = snprintf(line, sizeof(line),
                         "[INFO] worker heartbeat tick=%03u status=OK queue_depth=0\r\n", i + 1U);
        }
        if (n <= 0 || !info_buf_append(&raw_log, line, (size_t)n)) {
            info_buf_free(&raw_log);
            info_host_free(ictx);
            return 1;
        }
    }

    /* Pure-buffer info_distill_buffer: ignores spill_dir, scrubs ANSI/CRLF, keeps query MI hit. */
    char spill_dir[128], gain_log[128];
    snprintf(spill_dir, sizeof(spill_dir), "build/test_host_spill_%ld", (long)getpid());
    snprintf(gain_log, sizeof(gain_log), "build/test_host_gain_%ld.jsonl", (long)getpid());
    rm_rf_path(spill_dir);
    (void)unlink(gain_log);

    info_distill_cfg_t cfg_pure;
    memset(&cfg_pure, 0, sizeof(cfg_pure));
    cfg_pure.max_out_bytes = 512U;
    cfg_pure.context_lines = 2U;
    cfg_pure.spill_dir = spill_dir;
    cfg_pure.emit_footer = true;
    cfg_pure.query = "reactor_core_timeout";

    info_buf_t out_pure;
    memset(&out_pure, 0, sizeof(out_pure));
    info_distill_stats_t st_pure;
    memset(&st_pure, 0, sizeof(st_pure));

    bool pure_ok =
        info_distill_buffer(ictx, raw_log.data, raw_log.len, &cfg_pure, &out_pure, &st_pure) &&
        st_pure.was_distilled && !st_pure.spilled && st_pure.query_used && st_pure.query_matched &&
        (st_pure.query_mi_bits_q12 > 0ULL) && (st_pure.scrubbed_bytes < st_pure.raw_bytes) &&
        (out_pure.len <= 512U) && (memchr(out_pure.data, '\x1b', out_pure.len) == NULL) &&
        (memchr(out_pure.data, '\r', out_pure.len) == NULL) &&
        (strstr((const char *)out_pure.data, "reactor_core_timeout") != NULL);

    /* Fail-closed NULL raw with non-zero raw_len + tight budget max_out_bytes=16 peak emission. */
    info_buf_t out_null, out_tight;
    memset(&out_null, 0, sizeof(out_null));
    memset(&out_tight, 0, sizeof(out_tight));
    info_distill_stats_t st_null, st_tight;
    memset(&st_null, 0, sizeof(st_null));
    memset(&st_tight, 0, sizeof(st_tight));
    bool null_raw_ok = !info_distill_buffer(ictx, NULL, 10U, &cfg_pure, &out_null, &st_null);

    info_distill_cfg_t cfg_tight;
    memset(&cfg_tight, 0, sizeof(cfg_tight));
    cfg_tight.max_out_bytes = 16U;
    cfg_tight.context_lines = 1U;
    cfg_tight.emit_footer = false;
    bool tight_ok =
        info_distill_buffer(ictx, raw_log.data, raw_log.len, &cfg_tight, &out_tight, &st_tight) &&
        st_tight.was_distilled && (out_tight.len > 0U) && (out_tight.len <= 16U) &&
        (st_tight.out_bytes == out_tight.len) && (st_tight.kept_lines >= 1U);

    /* POSIX info_distill_buffer_with_spill + info_spill_read_lines */
    info_buf_t out_spill, drill;
    memset(&out_spill, 0, sizeof(out_spill));
    memset(&drill, 0, sizeof(drill));
    info_distill_stats_t st_spill;
    memset(&st_spill, 0, sizeof(st_spill));

    bool spill_ok = info_distill_buffer_with_spill(ictx, raw_log.data, raw_log.len, &cfg_pure,
                                                   &out_spill, &st_spill) &&
                    st_spill.was_distilled && st_spill.spilled && (st_spill.spill_id[0] != '\0') &&
                    (st_spill.spill_inf1_bytes > 0U) &&
                    info_spill_read_lines(ictx, spill_dir, st_spill.spill_id, 35U, 37U, &drill) &&
                    (drill.len > 0U) &&
                    (strstr((const char *)drill.data, "reactor_core_timeout") != NULL);

    /* Bench + Gain ledger */
    info_buf_t bench_json, gain_json;
    memset(&bench_json, 0, sizeof(bench_json));
    memset(&gain_json, 0, sizeof(gain_json));
    uint32_t bench_pass = 0U, bench_tot = 0U;
    bool bench_ok = info_distill_run_bench(ictx, 1024U, &bench_json, &bench_pass, &bench_tot) &&
                    (bench_tot > 0U) && (bench_pass == bench_tot) && (bench_json.len > 0U);

    info_gain_summary_t gsum;
    memset(&gsum, 0, sizeof(gsum));
    bool gain_ok =
        info_gain_reset(gain_log) && info_gain_record(gain_log, &st_pure, 1200ULL, "pure") &&
        info_gain_record(gain_log, &st_spill, 1400ULL, "spill") &&
        info_gain_read_summary(gain_log, 3.0, &gain_json, &gsum) && (gsum.runs == 2ULL) &&
        (gsum.query_runs == 2ULL) && (gsum.spill_runs == 1ULL) &&
        (gsum.raw_bytes > gsum.out_bytes) && (gain_json.len > 0U) && info_gain_reset(gain_log);

    info_buf_free(&raw_log);
    info_buf_free(&out_pure);
    info_buf_free(&out_null);
    info_buf_free(&out_tight);
    info_buf_free(&out_spill);
    info_buf_free(&drill);
    info_buf_free(&bench_json);
    info_buf_free(&gain_json);
    info_host_free(ictx);
    rm_rf_path(spill_dir);
    (void)unlink(gain_log);

    if (check(pure_ok && null_raw_ok && tight_ok && spill_ok && bench_ok && gain_ok,
              "distill buffer + tight/NULL + spill + bench + gain ledger")) {
        return 1;
    }
    printf("  [PASS] T5 distill_engine (buffer+spill+gain)\n");
    return 0;
}

int main(void) {
    printf("Running INFO libinfo_host.a black-box acceptance tests...\n");
    if (test_cond_ws() != 0 || test_lsh2_sheaf() != 0 || test_lshb_bundle() != 0 ||
        test_entity_engine() != 0 || test_distill_engine() != 0) {
        return 1;
    }
    printf("INFO_HOST_TEST_PASS (5/5)\n");
    return 0;
}
