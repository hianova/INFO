/* SPDX-License-Identifier: MIT */
#ifndef INFO_ENTITY_INTERNAL_H
#define INFO_ENTITY_INTERNAL_H

#include "info_entity.h"

#define INFO_ENT_TEXT_PROBE    4096U
#define INFO_ENT_MIN_IDENT     3U
#define INFO_ENT_MAX_IDENT     128U
#define INFO_ENT_MAX_Q_TERMS   24U
#define INFO_ENT_MAX_BRIDGES   64U
#define INFO_ENT_MAX_GIT_FILES 64U
#define INFO_ENT_MAX_HALF_BR   (INFO_ENT_MAX_BRIDGES / 2U)

typedef struct {
    char word[40];
    char stem[40];
} info_ent_qterm_t;

typedef struct {
    char term[INFO_ENTITY_BRIDGE_CAP];
    char lower[INFO_ENTITY_BRIDGE_CAP];
    uint32_t source; /* 1=doc, 2=git */
    uint32_t weight;
    uint32_t df;
} info_ent_bridge_term_t;

typedef struct {
    char path[INFO_ENTITY_PATH_CAP];
    char term[INFO_ENTITY_BRIDGE_CAP];
    uint32_t weight;
} info_ent_git_file_boost_t;

bool info_entity__is_alpha_u8(unsigned char c);
bool info_entity__is_digit_u8(unsigned char c);
bool info_entity__is_text_blob(const uint8_t *buf, size_t len);
void info_entity__copy_slice(char *dst, size_t cap, const char *src, size_t src_len);
void info_entity__copy_cstr(char *dst, size_t cap, const char *src);
const char *info_entity__path_basename(const char *p);
bool info_entity__check_safe_rel(const char *rel, size_t len);
bool info_entity__should_skip_dir(const char *name);
void *info_entity__grow_array(void *ptr, uint32_t *cap, uint32_t need, size_t elem_sz,
                              uint32_t max_cap);
uint32_t info_entity__tokenize_lower_terms(const char *text, size_t len, bool filter_stop,
                                           info_ent_qterm_t *out, uint32_t max_out);
uint32_t info_entity__count_query_overlap(const info_ent_qterm_t *qt, uint32_t qn,
                                          const uint8_t *text, size_t len);
void info_entity__harvest_bridge_idents(const info_entity_index_t *idx, const uint8_t *text,
                                        size_t len, uint32_t source, uint32_t base_weight,
                                        info_ent_bridge_term_t *tbl, uint32_t *count,
                                        uint32_t max_cap);

typedef void (*info_ent_git_bridge_fn)(const char *repo_dir, const info_entity_index_t *idx,
                                       const info_ent_qterm_t *qterms, uint32_t qn,
                                       info_ent_bridge_term_t *bridges, uint32_t *bridge_n,
                                       uint32_t max_bridges, info_ent_git_file_boost_t *gfiles,
                                       uint32_t *gfile_n, uint32_t *out_commits_scanned,
                                       uint32_t *out_max_git_ov);

bool info_entity__concept_search_core(const info_entity_index_t *idx, const char *query,
                                      size_t max_out_bytes, const char *repo_dir,
                                      bool enable_git_hop, info_ent_git_bridge_fn git_fn,
                                      info_concept_result_t *out);

#endif /* INFO_ENTITY_INTERNAL_H */
