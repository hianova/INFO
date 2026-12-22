/* SPDX-License-Identifier: MIT */
#include "info.h"
#include "info_bundle.h"
#include "info_cond_ring0.h"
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

    /* Legacy LSH1 magic must be rejected after LSH1 retirement. */
    uint8_t lsh1_bad[INFO_LSH2_HDR_BYTES];
    memset(lsh1_bad, 0, sizeof(lsh1_bad));
    lsh1_bad[0] = (uint8_t)'L';
    lsh1_bad[1] = (uint8_t)'S';
    lsh1_bad[2] = (uint8_t)'H';
    lsh1_bad[3] = (uint8_t)'1';
    info_lsh_info_t inf_bad;
    uint8_t *raw_bad = NULL;
    size_t raw_bad_len = 0U;
    bool lsh1_rejected = !info_lsh_inspect(lsh1_bad, sizeof(lsh1_bad), &inf_bad) &&
                         !info_sheaf_unpack(lsh1_bad, sizeof(lsh1_bad), &raw_bad, &raw_bad_len);
    free(raw_bad);

    free(pkg_a);
    free(pkg_alpha);
    free(pkg_struct);
    free(pkg_lean);
    free(pkg_auto);

    if (check(rt_ok && inspect_ok && q_ok && diff_ok && stats_ok && lsh1_rejected,
              "LSH2 pack/unpack/inspect/query/diff invariants + LSH1 rejection")) {
        return 1;
    }
    printf("  [PASS] T2 lsh2_sheaf (C+Lean+Auto+LSH1-reject)\n");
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

int main(void) {
    printf("Running INFO libinfo_host.a black-box acceptance tests...\n");
    if (test_cond_ws() != 0 || test_lsh2_sheaf() != 0 || test_lshb_bundle() != 0) {
        return 1;
    }
    printf("INFO_HOST_TEST_PASS (3/3)\n");
    return 0;
}
