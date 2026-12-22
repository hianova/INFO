/* SPDX-License-Identifier: MIT */
#ifndef INFO_ENTITY_H
#define INFO_ENTITY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * INFO Entity Engine — 3-Topology Extractor, Entity Diff, Impact Graph &
 * Doc/Git 2-Hop Concept Search with INFO CMI Reranking
 * ============================================================================ */

#define INFO_ENTITY_PATH_CAP       256U
#define INFO_ENTITY_NAME_CAP       128U
#define INFO_ENTITY_SIG_CAP        192U
#define INFO_ENTITY_BRIDGE_CAP     64U
#define INFO_ENTITY_MAX_FILE_BYTES (2U * 1024U * 1024U)
#define INFO_ENTITY_MAX_FILES      4096U
#define INFO_ENTITY_MAX_ENTITIES   65536U

typedef enum {
    INFO_EPIST_EXACT = 0,
    INFO_EPIST_TRUNCATED = 1,
    INFO_EPIST_ABSENT = 2,
    INFO_EPIST_CONFLICT = 3
} info_epistemic_t;

typedef enum {
    INFO_TOPO_AUTO = 0,
    INFO_TOPO_BRACE = 1,
    INFO_TOPO_INDENT = 2,
    INFO_TOPO_HEADING = 3
} info_topo_t;

typedef enum {
    INFO_ENT_FN = 0,
    INFO_ENT_TYPE = 1,
    INFO_ENT_SECTION = 2,
    INFO_ENT_HUNK = 3,
    INFO_ENT_RULE = 4,
    INFO_ENT_BLOCK = 5
} info_entity_kind_t;

typedef struct {
    char path[INFO_ENTITY_PATH_CAP];
    char name[INFO_ENTITY_NAME_CAP];
    char sig[INFO_ENTITY_SIG_CAP];
    uint32_t file_idx;
    uint32_t start_line;
    uint32_t end_line;
    size_t byte_off;
    size_t byte_len;
    info_topo_t topo;
    info_entity_kind_t kind;
    uint64_t raw_fnv64;
    uint64_t norm_fnv64;
} info_entity_t;

typedef struct {
    char path[INFO_ENTITY_PATH_CAP];
    uint8_t *buf;
    size_t len;
    info_topo_t topo;
} info_entity_file_t;

typedef struct {
    info_entity_t *entities;
    uint32_t count;
    uint32_t cap;
    info_entity_file_t *files;
    uint32_t file_count;
    uint32_t file_cap;
    /* Internal directed call/use graph adjacency (CSR). */
    uint32_t *fwd_off;
    uint32_t *fwd_dst;
    uint32_t fwd_edge_count;
    uint32_t *rev_off;
    uint32_t *rev_dst;
    uint32_t rev_edge_count;
    /* Internal inverted token index (CSR sorted by FNV-1a-64 hash). */
    uint64_t *tok_hashes;
    uint32_t *tok_off;
    uint32_t *tok_eids;
    uint32_t tok_count;
    uint32_t tok_post_count;
    bool graph_ready;
} info_entity_index_t;

typedef enum {
    INFO_EDIFF_ADDED = 0,
    INFO_EDIFF_REMOVED = 1,
    INFO_EDIFF_MOD_SEMANTIC = 2,
    INFO_EDIFF_MOD_COSMETIC = 3,
    INFO_EDIFF_MOVED_RENAMED = 4
} info_entity_diff_kind_t;

typedef struct {
    info_entity_diff_kind_t kind;
    info_entity_kind_t ent_kind;
    char path[INFO_ENTITY_PATH_CAP];
    char old_path[INFO_ENTITY_PATH_CAP];
    char name[INFO_ENTITY_NAME_CAP];
    char old_name[INFO_ENTITY_NAME_CAP];
    uint32_t start_line;
    uint32_t end_line;
    uint32_t old_start_line;
    uint32_t old_end_line;
    int64_t delta_bytes;
} info_entity_diff_item_t;

typedef struct {
    info_entity_diff_item_t *items;
    uint32_t count;
    uint32_t added_count;
    uint32_t removed_count;
    uint32_t mod_semantic_count;
    uint32_t mod_cosmetic_count;
    uint32_t moved_renamed_count;
    uint32_t unchanged_count;
    info_epistemic_t epistemic_state;
} info_entity_diff_t;

typedef struct {
    uint32_t entity_idx;
    uint32_t hop;
    char path[INFO_ENTITY_PATH_CAP];
    char name[INFO_ENTITY_NAME_CAP];
    uint32_t start_line;
    uint32_t end_line;
    char via_name[INFO_ENTITY_NAME_CAP];
} info_impact_hit_t;

typedef struct {
    char target[INFO_ENTITY_NAME_CAP];
    uint32_t def_count;
    info_entity_t *defs;
    uint32_t hit_count;
    info_impact_hit_t *hits;
    info_epistemic_t epistemic_state;
} info_impact_result_t;

typedef struct {
    char path[INFO_ENTITY_PATH_CAP];
    char name[INFO_ENTITY_NAME_CAP];
    char sig[INFO_ENTITY_SIG_CAP];
    uint32_t start_line;
    uint32_t end_line;
    info_entity_kind_t kind;
    uint32_t hop; /* 0=direct, 1=doc-bridge, 2=git-bridge, 3=graph-neighbor */
    uint64_t mi_bits_q12;
    uint64_t raw_bits_q12;
    char bridge_term[INFO_ENTITY_BRIDGE_CAP];
    size_t snippet_off;
    size_t snippet_len;
} info_concept_hit_t;

typedef struct {
    info_concept_hit_t *hits;
    uint32_t hit_count;
    char *rendered_text;
    size_t rendered_len;
    size_t raw_corpus_bytes;
    uint64_t query_bits_q12;
    uint32_t git_commits_scanned;
    uint32_t doc_entities_scanned;
    info_epistemic_t epistemic_state;
} info_concept_result_t;

/* Pure buffer operations (zero POSIX/git calls) */
bool info_entity_extract_buf(const char *rel_path, const uint8_t *buf, size_t len,
                             info_topo_t topo_hint, info_entity_index_t *idx);

void info_entity_index_free(info_entity_index_t *idx);

bool info_entity_build_graph(info_entity_index_t *idx);

bool info_entity_diff_indices(const info_entity_index_t *a, const info_entity_index_t *b,
                              info_entity_diff_t *out);

void info_entity_diff_free(info_entity_diff_t *d);

bool info_entity_impact(const info_entity_index_t *idx, const char *symbol, uint32_t max_hops,
                        info_impact_result_t *out);

void info_entity_impact_free(info_impact_result_t *r);

bool info_entity_concept_search_buf(const info_entity_index_t *idx, const char *query,
                                    size_t max_out_bytes, info_concept_result_t *out);

void info_entity_concept_free(info_concept_result_t *r);

/* POSIX directory & git subprocess operations */
bool info_entity_index_dir(const char *dir_path, info_entity_index_t *out_idx);

bool info_entity_diff_dirs(const char *dir_a, const char *dir_b, info_entity_diff_t *out);

bool info_entity_diff_git(const char *repo_dir, const char *rev_a, const char *rev_b,
                          info_entity_diff_t *out);

bool info_entity_concept_search(const char *repo_dir, const info_entity_index_t *idx,
                                const char *query, size_t max_out_bytes, bool enable_git_hop,
                                info_concept_result_t *out);

#ifdef __cplusplus
}
#endif

#endif /* INFO_ENTITY_H */
