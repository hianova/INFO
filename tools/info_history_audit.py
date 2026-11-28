#!/usr/bin/env python3
"""
INFO v1.2.0 — Temporal Git History MDL & Buried-Invariant Audit
==================================================================
Companion to `info_ecosystem_audit.py` (Spatial MDL). Uses batched Git I/O
(`git cat-file --batch`) and parallelized Ring-0 `INFO` (`build/info` `eval-bpb`,
`alpha-ncd`, `eval-mdl-group --alpha`) to audit any Git repository along the time axis:
  1. Storage Amplification & Dead-Blob Baggage (`HEAD` vs reachable object store)
  2. Structural vs Alpha-Cosmetic Commit Entropy & Regime-Switch Surprise Spikes
  3. Cross-Revision Joint Alpha-MDL Redundancy (`eval-mdl-group --alpha`)
  4. Buried High-Density Orphaned Invariants (deleted structural files missing from `HEAD`)
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import itertools
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple


ROOT = Path(__file__).resolve().parent.parent
DEFAULT_INFO_BIN = ROOT / "build" / "info"

EXT_TO_LANG = {
    ".c": "c",
    ".h": "c",
    ".m": "c",
    ".mm": "c",
    ".cpp": "c",
    ".hpp": "c",
    ".rs": "c",
    ".ts": "c",
    ".js": "c",
    ".mjs": "c",
    ".lean": "lean",
    ".py": "py",
}
RAW_TEXT_EXTS = {
    ".md",
    ".txt",
    ".json",
    ".toml",
    ".yml",
    ".yaml",
    ".sh",
    ".css",
    ".html",
    ".sql",
}
ARCHIVE_SEGMENTS = frozenset(
    {"archive", "archived", "backup", "backups", "deprecated", "legacy", "old"}
)
MIN_TEXT_BLOB_BYTES = 64
MAX_TEXT_BLOB_BYTES = 256 * 1024
HEAD_CORPUS_CAP_BYTES = 96 * 1024


def detect_lang(path_str: str) -> Optional[str]:
    p = Path(path_str)
    ext = p.suffix.lower()
    if ext in EXT_TO_LANG:
        return EXT_TO_LANG[ext]
    if ext in RAW_TEXT_EXTS or p.name in {"Makefile", "README", "LICENSE"}:
        return "raw"
    return None


def is_text_path(path_str: str) -> bool:
    return detect_lang(path_str) is not None


def path_archive_weight(rel_path: str) -> float:
    parts = {part.lower() for part in Path(rel_path).parts[:-1]}
    return 0.25 if (parts & ARCHIVE_SEGMENTS) else 1.0


def count_structural_invariants(text: str, lang: str) -> float:
    if lang == "lean":
        thms = len(re.findall(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\b", text, re.M))
        types = len(re.findall(r"^\s*(?:structure|inductive|class|axiom)\b", text, re.M))
        defs = len(re.findall(r"^\s*(?:def|abbrev)\b", text, re.M))
        return thms * 4.0 + types * 2.5 + defs * 0.8
    if lang == "c":
        s_asserts = len(re.findall(r"\b(?:_Static_assert|static_assert)\b", text))
        inlines = len(re.findall(r"\bstatic\s+inline\b", text))
        structs = len(re.findall(r"\btypedef\s+struct\b", text))
        asserts = len(re.findall(r"\bassert\s*\(", text))
        return s_asserts * 3.0 + inlines * 2.0 + structs * 1.5 + asserts * 0.5
    if lang == "py":
        defs = len(re.findall(r"^\s*(?:def|class)\s+", text, re.M))
        asserts = len(re.findall(r"\bassert\b", text))
        return defs * 1.2 + asserts * 0.5
    return 0.0


def run_cmd(cmd: Sequence[str], cwd: Optional[Path] = None, timeout: int = 30) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        list(cmd),
        cwd=str(cwd) if cwd else None,
        capture_output=True,
        timeout=timeout,
        check=False,
    )


def git_lines(repo: Path, args: Sequence[str]) -> List[str]:
    cp = run_cmd(["git", "-C", str(repo), *args])
    if cp.returncode != 0:
        return []
    return [ln for ln in cp.stdout.decode("utf-8", errors="replace").splitlines() if ln]


def parse_ls_tree(repo: Path, treeish: str) -> List[Tuple[str, int, str]]:
    cp = run_cmd(["git", "-C", str(repo), "ls-tree", "-r", "-l", "-z", treeish])
    if cp.returncode != 0:
        return []
    out: List[Tuple[str, int, str]] = []
    for entry in cp.stdout.split(b"\x00"):
        if not entry:
            continue
        meta, _, rel_b = entry.partition(b"\t")
        parts = meta.decode("ascii", errors="replace").split()
        if len(parts) < 4 or parts[1] != "blob":
            continue
        sha = parts[2]
        size = int(parts[3]) if parts[3].isdigit() else 0
        out.append((sha, size, rel_b.decode("utf-8", errors="replace")))
    return out


def git_batch_blobs(repo: Path, shas: Sequence[str]) -> Dict[str, bytes]:
    """Fetch arbitrary Git blob SHAs in one `git cat-file --batch` call."""
    unique_shas = list(dict.fromkeys(s for s in shas if s))
    if not unique_shas:
        return {}
    stdin_data = ("\n".join(unique_shas) + "\n").encode("ascii")
    cp = subprocess.run(
        ["git", "-C", str(repo), "cat-file", "--batch"],
        input=stdin_data,
        capture_output=True,
        check=False,
    )
    if cp.returncode != 0:
        return {}
    buf = cp.stdout
    out: Dict[str, bytes] = {}
    pos = 0
    total = len(buf)
    while pos < total:
        nl = buf.find(b"\n", pos)
        if nl < 0:
            break
        hdr = buf[pos:nl].decode("ascii", errors="replace")
        pos = nl + 1
        parts = hdr.split()
        if len(parts) >= 3 and parts[1] == "blob" and parts[2].isdigit():
            sha = parts[0]
            sz = int(parts[2])
            out[sha] = buf[pos : pos + sz]
            pos += sz + 1
        elif len(parts) >= 2 and parts[1] == "missing":
            continue
        else:
            break
    return out


def vitanyi_ncd(la_q12: int, lb_q12: int, lba_q12: int, lab_q12: int) -> float:
    denom = max(1, max(la_q12, lb_q12))
    joint = min(la_q12 + lba_q12, lb_q12 + lab_q12)
    val = float(joint - min(la_q12, lb_q12)) / float(denom)
    return max(0.0, min(1.2, val))


def default_cache_dir(no_cache: bool) -> Optional[Path]:
    if no_cache or os.environ.get("INFO_NO_CACHE", "") not in ("", "0"):
        return None
    xdg = os.environ.get("XDG_CACHE_HOME", "").strip()
    base = Path(xdg) if xdg else Path.home() / ".cache"
    return base / "info-history-audit" / "v1"


class InfoRunner:
    """Thread-safe wrapper around INFO binary with optional content-addressed cache."""

    def __init__(self, info_bin: Path, tmp_dir: Path, cache_dir: Optional[Path]) -> None:
        self.info_bin = info_bin
        self.tmp_dir = tmp_dir
        self.cache_dir = cache_dir
        self._counter = itertools.count(1)
        st = info_bin.stat()
        self._bin_sig = f"{info_bin.resolve()}:{st.st_size}:{int(st.st_mtime)}".encode("utf-8")

    def _next_path(self, suffix: str) -> Path:
        return self.tmp_dir / f"t_{next(self._counter)}{suffix}"

    def _cache_get(self, op: str, parts: Sequence[bytes]) -> Optional[Dict[str, Any]]:
        if self.cache_dir is None:
            return None
        h = hashlib.sha256(self._bin_sig + b"\0" + op.encode("ascii"))
        for p in parts:
            h.update(b"\0")
            h.update(hashlib.sha256(p).digest())
        cf = self.cache_dir / f"{h.hexdigest()}.json"
        if cf.is_file():
            try:
                return json.loads(cf.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                return None
        return None

    def _cache_put(self, op: str, parts: Sequence[bytes], payload: Dict[str, Any]) -> None:
        if self.cache_dir is None:
            return
        h = hashlib.sha256(self._bin_sig + b"\0" + op.encode("ascii"))
        for p in parts:
            h.update(b"\0")
            h.update(hashlib.sha256(p).digest())
        try:
            self.cache_dir.mkdir(parents=True, exist_ok=True)
            cf = self.cache_dir / f"{h.hexdigest()}.json"
            tmp = self.cache_dir / f"tmp_{os.getpid()}_{next(self._counter)}.json"
            tmp.write_text(json.dumps(payload), encoding="utf-8")
            os.replace(tmp, cf)
        except OSError:
            pass

    def eval_bpb(self, data: bytes) -> Dict[str, Any]:
        cached = self._cache_get("bpb", [data])
        if cached is not None:
            return cached
        fp = self._next_path(".bin")
        jp = self._next_path(".json")
        fp.write_bytes(data)
        cp = run_cmd([str(self.info_bin), "eval-bpb", str(fp), "--out-json", str(jp)])
        if cp.returncode != 0 or not jp.exists():
            return {"orig_bytes": len(data), "bpb": 8.0, "comp_bytes": float(len(data))}
        d = json.loads(jp.read_text(encoding="utf-8"))
        orig = max(1, int(d.get("orig_bytes", len(data))))
        bits_q12 = int(d.get("total_bits_q12", 0))
        res = {
            "orig_bytes": orig,
            "total_bits_q12": bits_q12,
            "bpb": float(bits_q12) / (4096.0 * float(orig)),
            "comp_bytes": float(bits_q12) / (8.0 * 4096.0),
        }
        self._cache_put("bpb", [data], res)
        return res

    def alpha_ncd(self, a: bytes, b: bytes, lang: str) -> Dict[str, Any]:
        cached = self._cache_get("ancd", [lang.encode("ascii"), a, b])
        if cached is not None:
            return cached
        pa = self._next_path(".a")
        pb = self._next_path(".b")
        pj = self._next_path(".json")
        pa.write_bytes(a)
        pb.write_bytes(b)
        cp = run_cmd([str(self.info_bin), "alpha-ncd", str(pa), str(pb), "--lang", lang, "--out-json", str(pj)])
        if cp.returncode != 0 or not pj.exists():
            return {"raw_ncd": 1.0, "alpha_ncd": 1.0, "b_given_a_ratio": 1.0}
        d = json.loads(pj.read_text(encoding="utf-8"))
        raw_ncd = vitanyi_ncd(d["raw_la_q12"], d["raw_lb_q12"], d["raw_lba_q12"], d["raw_lab_q12"])
        alpha_ncd = vitanyi_ncd(d["alpha_la_q12"], d["alpha_lb_q12"], d["alpha_lba_q12"], d["alpha_lab_q12"])
        lb = max(1, int(d["alpha_lb_q12"]))
        res = {
            "raw_ncd": raw_ncd,
            "alpha_ncd": alpha_ncd,
            "b_given_a_ratio": min(1.2, max(0.0, float(d["alpha_lba_q12"]) / float(lb))),
            "alpha_lba_bytes": round(float(d["alpha_lba_q12"]) / (8.0 * 4096.0), 1),
        }
        self._cache_put("ancd", [lang.encode("ascii"), a, b], res)
        return res

    def eval_mdl_group(self, blobs: Sequence[bytes], lang: str, use_alpha: bool = True) -> Dict[str, Any]:
        slices = list(blobs[:16])
        key_parts = [lang.encode("ascii"), b"1" if use_alpha else b"0", *slices]
        cached = self._cache_get("mdlgrp", key_parts)
        if cached is not None:
            return cached
        files: List[Path] = []
        for idx, b in enumerate(slices):
            fp = self._next_path(f"_g{idx}.txt")
            fp.write_bytes(b)
            files.append(fp)
        jp = self._next_path(".json")
        cmd = [str(self.info_bin), "eval-mdl-group"]
        if use_alpha:
            cmd.append("--alpha")
        cmd.extend(["--lang", lang, "--out-json", str(jp), *(str(f) for f in files)])
        cp = run_cmd(cmd)
        if cp.returncode != 0 or not jp.exists():
            return {"count": len(slices), "sum_indep_bytes": 0.0, "seq_joint_bytes": 0.0, "redundancy_pct": 0.0}
        d = json.loads(jp.read_text(encoding="utf-8"))
        indep = int(d.get("sum_indep_bits_q12", 0))
        joint = int(d.get("seq_joint_bits_q12", 0))
        red = (float(indep - joint) / float(indep) * 100.0) if indep > 0 else 0.0
        res = {
            "count": int(d.get("count", len(slices))),
            "sum_indep_bytes": round(float(indep) / (8.0 * 4096.0), 1),
            "seq_joint_bytes": round(float(joint) / (8.0 * 4096.0), 1),
            "redundancy_pct": round(red, 2),
        }
        self._cache_put("mdlgrp", key_parts, res)
        return res


def measure_storage_baggage(repo: Path) -> Dict[str, Any]:
    head_entries = parse_ls_tree(repo, "HEAD")
    head_bytes = sum(sz for _, sz, _ in head_entries)
    head_blob_map: Dict[str, int] = {sha: sz for sha, sz, _ in head_entries}
    commits = git_lines(repo, ["rev-list", "--reverse", "HEAD"])
    total_hist_tree_bytes = sum(sum(sz for _, sz, _ in parse_ls_tree(repo, c)) for c in commits)

    rev_objs = run_cmd(["git", "-C", str(repo), "rev-list", "--objects", "--all"])
    all_blob_sizes: Dict[str, Tuple[int, str]] = {}
    if rev_objs.returncode == 0:
        shas_paths: List[Tuple[str, str]] = []
        for ln in rev_objs.stdout.decode("utf-8", errors="replace").splitlines():
            sha, _, rel = ln.partition(" ")
            shas_paths.append((sha, rel))
        path_map = {s: p for s, p in shas_paths}
        sha_input = ("\n".join(s for s, _ in shas_paths) + "\n").encode("utf-8")
        batch = subprocess.run(
            ["git", "-C", str(repo), "cat-file", "--batch-check=%(objecttype) %(objectname) %(objectsize)"],
            input=sha_input,
            capture_output=True,
            check=False,
        )
        for ln in batch.stdout.decode("utf-8", errors="replace").splitlines():
            parts = ln.split()
            if len(parts) == 3 and parts[0] == "blob":
                all_blob_sizes[parts[1]] = (int(parts[2]), path_map.get(parts[1], ""))

    unique_reachable_bytes = sum(sz for sz, _ in all_blob_sizes.values())
    dead_blobs = {s: v for s, v in all_blob_sizes.items() if s not in head_blob_map}
    dead_bytes = sum(sz for sz, _ in dead_blobs.values())

    kv: Dict[str, str] = {}
    for ln in git_lines(repo, ["count-objects", "-v"]):
        if ":" in ln:
            k, v = ln.split(":", 1)
            kv[k.strip()] = v.strip()
    git_disk_bytes = (int(kv.get("size", "0")) + int(kv.get("size-pack", "0"))) * 1024

    return {
        "commits": len(commits),
        "head_files": len(head_entries),
        "head_bytes": head_bytes,
        "snapshot_amplification": round(float(total_hist_tree_bytes) / float(max(1, head_bytes)), 2),
        "unique_reachable_blobs": len(all_blob_sizes),
        "unique_reachable_blob_bytes": unique_reachable_bytes,
        "dead_blobs": len(dead_blobs),
        "dead_blob_bytes": dead_bytes,
        "dead_blob_fraction": round(float(dead_bytes) / float(max(1, unique_reachable_bytes)), 4),
        "git_disk_bytes": git_disk_bytes,
    }


def analyze_commit_entropy(
    repo: Path, info: InfoRunner, max_transitions: int = 60
) -> Dict[str, Any]:
    commits = [ln.split("\t", 1) for ln in git_lines(repo, ["log", "--reverse", "--format=%H\t%s", "HEAD"])]
    candidate_edges: List[Tuple[str, str, str, str, str, str]] = []
    file_revisions: Dict[str, List[Tuple[str, str]]] = defaultdict(list)

    for idx in range(1, len(commits)):
        sha, subj = commits[idx]
        parent = commits[idx - 1][0]
        for ln in git_lines(repo, ["diff-tree", "-r", "-M", "--no-commit-id", parent, sha]):
            meta, _, paths_part = ln.partition("\t")
            cols = meta.lstrip(":").split()
            if len(cols) < 5:
                continue
            old_sha, new_sha, status = cols[2], cols[3], cols[4]
            rel_path = paths_part.split("\t")[-1]
            lang = detect_lang(rel_path)
            if not lang or not (status.startswith("M") or status.startswith("R")):
                continue
            if not file_revisions[rel_path]:
                file_revisions[rel_path].append((old_sha, lang))
            file_revisions[rel_path].append((new_sha, lang))
            if len(candidate_edges) < max_transitions:
                candidate_edges.append((sha[:8], subj[:72], rel_path, lang, old_sha, new_sha))

    # Fetch all referenced SHAs in one batched git cat-file call.
    needed_shas: List[str] = []
    for _, _, _, _, os_, ns_ in candidate_edges:
        needed_shas.extend((os_, ns_))
    ranked_files = sorted(
        file_revisions.items(),
        key=lambda kv: len(dict.fromkeys(s for s, _ in kv[1])),
        reverse=True,
    )[:5]
    for _, rev_list in ranked_files:
        for s, _ in rev_list:
            needed_shas.append(s)
    blobs = git_batch_blobs(repo, needed_shas)

    valid_edges = [
        e
        for e in candidate_edges
        if MIN_TEXT_BLOB_BYTES <= len(blobs.get(e[4], b"")) <= MAX_TEXT_BLOB_BYTES
        and MIN_TEXT_BLOB_BYTES <= len(blobs.get(e[5], b"")) <= MAX_TEXT_BLOB_BYTES
    ]

    workers = min(8, max(1, os.cpu_count() or 4))

    def eval_edge(edge: Tuple[str, str, str, str, str, str]) -> Dict[str, Any]:
        csha, subj, rel_path, lang, os_, ns_ = edge
        b_old, b_new = blobs[os_], blobs[ns_]
        r = info.alpha_ncd(b_old, b_new, lang)
        raw_n = float(r["raw_ncd"])
        alpha_n = float(r["alpha_ncd"])
        is_noise = raw_n >= 0.012 and (alpha_n <= 0.025 or alpha_n <= 0.45 * raw_n)
        return {
            "commit": csha,
            "subject": subj,
            "path": rel_path,
            "lang": lang,
            "raw_ncd": round(raw_n, 4),
            "alpha_ncd": round(alpha_n, 4),
            "alpha_lba_bytes": r.get("alpha_lba_bytes", 0.0),
            "class": "ALPHA_COSMETIC_NOISE" if is_noise else "STRUCTURAL_INNOVATION",
        }

    def eval_group(item: Tuple[str, List[Tuple[str, str]]]) -> Optional[Dict[str, Any]]:
        rel_path, rev_list = item
        uniq_shas = list(dict.fromkeys(s for s, _ in rev_list))
        rev_blobs = [
            blobs[s]
            for s in uniq_shas[:16]
            if MIN_TEXT_BLOB_BYTES <= len(blobs.get(s, b"")) <= MAX_TEXT_BLOB_BYTES
        ]
        if len(rev_blobs) < 2:
            return None
        jm = info.eval_mdl_group(rev_blobs, lang=rev_list[0][1], use_alpha=True)
        jm["path"] = rel_path
        jm["revisions"] = len(uniq_shas)
        return jm

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        transitions = list(ex.map(eval_edge, valid_edges))
        churn_groups = [g for g in ex.map(eval_group, ranked_files) if g is not None]

    cosmetic_cnt = sum(1 for t in transitions if t["class"] == "ALPHA_COSMETIC_NOISE")
    avg_raw = sum(t["raw_ncd"] for t in transitions) / float(max(1, len(transitions)))
    avg_alpha = sum(t["alpha_ncd"] for t in transitions) / float(max(1, len(transitions)))
    regime_switches = sorted(transitions, key=lambda t: t["alpha_lba_bytes"], reverse=True)[:5]

    return {
        "evaluated_transitions": len(transitions),
        "cosmetic_noise_count": cosmetic_cnt,
        "structural_count": len(transitions) - cosmetic_cnt,
        "mean_raw_ncd": round(avg_raw, 4),
        "mean_alpha_ncd": round(avg_alpha, 4),
        "regime_switches": regime_switches,
        "multi_revision_joint_mdl": churn_groups,
    }


def detect_orphaned_invariants(
    repo: Path, info: InfoRunner, top_k: int = 10, candidate_limit: int = 48
) -> List[Dict[str, Any]]:
    head_entries = parse_ls_tree(repo, "HEAD")
    head_paths = {p for _, _, p in head_entries}
    head_shas = {sha for sha, _, _ in head_entries}

    lang_corpora: Dict[str, bytearray] = defaultdict(bytearray)
    corpus_shas: List[Tuple[str, str]] = []
    corpus_est: Dict[str, int] = defaultdict(int)
    for sha, sz, rel in head_entries:
        lang = detect_lang(rel)
        if lang and MIN_TEXT_BLOB_BYTES <= sz <= MAX_TEXT_BLOB_BYTES and corpus_est[lang] < HEAD_CORPUS_CAP_BYTES:
            corpus_shas.append((sha, lang))
            corpus_est[lang] += sz
    corpus_blobs = git_batch_blobs(repo, [s for s, _ in corpus_shas])
    for sha, lang in corpus_shas:
        if len(lang_corpora[lang]) < HEAD_CORPUS_CAP_BYTES and sha in corpus_blobs:
            lang_corpora[lang].extend(corpus_blobs[sha])
            lang_corpora[lang].extend(b"\n")
    lang_refs = {lang: bytes(buf) for lang, buf in lang_corpora.items()}

    last_seen_deleted: Dict[str, Tuple[str, str, int]] = {}
    for csha in git_lines(repo, ["rev-list", "--reverse", "HEAD"]):
        for bsha, bsz, rel in parse_ls_tree(repo, csha):
            if rel not in head_paths and bsha not in head_shas:
                last_seen_deleted[rel] = (bsha, csha[:8], bsz)

    dedup_by_sha: Dict[str, Tuple[str, str, int, str]] = {}
    for rel, (bsha, csha, bsz) in last_seen_deleted.items():
        lang = detect_lang(rel)
        if not lang or not (MIN_TEXT_BLOB_BYTES <= bsz <= MAX_TEXT_BLOB_BYTES):
            continue
        prev = dedup_by_sha.get(bsha)
        if prev is None:
            dedup_by_sha[bsha] = (rel, csha, bsz, lang)
        else:
            prev_rank = (0 if path_archive_weight(prev[0]) > 0.5 else 1, len(prev[0]))
            cur_rank = (0 if path_archive_weight(rel) > 0.5 else 1, len(rel))
            if cur_rank < prev_rank:
                dedup_by_sha[bsha] = (rel, csha, bsz, lang)

    cand_blobs = git_batch_blobs(repo, list(dedup_by_sha.keys()))
    pre_ranked: List[Tuple[float, str, str, str, bytes]] = []
    for bsha, (rel, csha, bsz, lang) in dedup_by_sha.items():
        blob = cand_blobs.get(bsha, b"")
        if not blob:
            continue
        invs = count_structural_invariants(blob.decode("utf-8", errors="replace"), lang)
        arch_w = path_archive_weight(rel)
        heur_dens = (1.0 + invs) / max(0.5, float(bsz) / 1024.0)
        pre_score = heur_dens * arch_w * math.log2(1.0 + float(bsz) / 256.0)
        pre_ranked.append((pre_score, rel, csha, lang, blob))
    pre_ranked.sort(key=lambda x: x[0], reverse=True)

    selected = pre_ranked[: max(1, candidate_limit)]
    workers = min(8, max(1, os.cpu_count() or 4))

    def score_item(item: Tuple[float, str, str, str, bytes]) -> Dict[str, Any]:
        _, rel, csha, lang, blob = item
        bpb_info = info.eval_bpb(blob)
        ref_buf = lang_refs.get(lang, b"")
        if len(ref_buf) >= MIN_TEXT_BLOB_BYTES:
            novelty = float(info.alpha_ncd(ref_buf, blob, lang)["b_given_a_ratio"])
        else:
            novelty = 1.0
        comp_bytes = float(bpb_info["comp_bytes"])
        weighted_invs = count_structural_invariants(blob.decode("utf-8", errors="replace"), lang)
        arch_w = path_archive_weight(rel)
        inv_dens = (1.0 + weighted_invs) / max(0.5, comp_bytes / 1024.0)
        score = inv_dens * novelty * arch_w * math.log2(1.0 + comp_bytes / 256.0)
        return {
            "path": rel,
            "last_commit": csha,
            "lang": lang,
            "raw_bytes": len(blob),
            "compressed_bytes": round(comp_bytes, 1),
            "bpb": round(float(bpb_info["bpb"]), 3),
            "weighted_invariants": round(weighted_invs, 1),
            "invariant_density": round(inv_dens, 2),
            "novelty_vs_head": round(novelty, 4),
            "special_density_score": round(score, 1),
        }

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        scored = list(ex.map(score_item, selected))
    scored.sort(key=lambda r: r["special_density_score"], reverse=True)
    return scored[:top_k]


def render_markdown(report: Dict[str, Any]) -> str:
    st = report["storage"]
    en = report["entropy"]
    lines = [
        f"# INFO Temporal History MDL Audit: `{report['repo_name']}`",
        "",
        "## 1. Storage Amplification & Dead-Blob Baggage",
        f"- Commits: `{st['commits']}` | `HEAD` Bytes: `{st['head_bytes']:,}` | Snapshot Amp: `{st['snapshot_amplification']}x`",
        f"- Reachable Blobs: `{st['unique_reachable_blob_bytes']:,} B` | Dead Blobs: `{st['dead_blob_bytes']:,} B` (`{st['dead_blob_fraction'] * 100:.1f}%`) | `.git`: `{st['git_disk_bytes']:,} B`",
        "",
        "## 2. Commit Entropy & Multi-Revision Joint α-MDL",
        f"- Transitions: `{en['evaluated_transitions']}` | Structural: `{en['structural_count']}` | α-Cosmetic Noise: `{en['cosmetic_noise_count']}`",
        f"- Mean `raw_ncd`: `{en['mean_raw_ncd']}` | Mean `alpha_ncd`: `{en['mean_alpha_ncd']}`",
        "",
        "| File | Revisions | Independent Sum (B) | Joint Sequential (B) | Redundancy |",
        "| --- | ---: | ---: | ---: | ---: |",
    ]
    for g in en["multi_revision_joint_mdl"]:
        lines.append(
            f"| `{g['path']}` | {g['revisions']} | {g['sum_indep_bytes']:.1f} | {g['seq_joint_bytes']:.1f} | {g['redundancy_pct']:.1f}% |"
        )
    lines.extend(["", "## 3. Top Orphaned Special-Information Artifacts", "", "| Rank | Path | Lang | Last Commit | Inv Density | Novelty | Score |", "| ---: | --- | --- | --- | ---: | ---: | ---: |"])
    for idx, o in enumerate(report["orphans"], 1):
        lines.append(
            f"| {idx} | `{o['path']}` | `{o['lang']}` | `{o['last_commit']}` | {o['invariant_density']:.2f} | {o['novelty_vs_head']:.3f} | **{o['special_density_score']:.1f}** |"
        )
    return "\n".join(lines) + "\n"


def run_selftest(info_bin: Path, no_cache: bool) -> int:
    with tempfile.TemporaryDirectory(prefix="info_hist_test_") as td:
        tmp = Path(td)
        repo = tmp / "sample_repo"
        repo.mkdir()
        run_cmd(["git", "init", "-q"], cwd=repo)
        run_cmd(["git", "config", "user.name", "Test"], cwd=repo)
        run_cmd(["git", "config", "user.email", "test@example.com"], cwd=repo)

        lean_src = (
            "theorem conserv_1 (x y : Nat) : x + y = y + x := Nat.add_comm x y\n"
            "theorem conserv_2 (x : Nat) : x + 0 = x := Nat.add_zero x\n"
            "theorem conserv_3 (x y z : Nat) : (x + y) + z = x + (y + z) := Nat.add_assoc x y z\n"
        )
        c_v1 = (
            "static inline int step_alpha(int alpha_val, int beta_val) {\n"
            "    int accum = alpha_val * 3 + beta_val;\n"
            "    for (int i = 0; i < 8; ++i) {\n"
            "        accum ^= (i * 17) + alpha_val;\n"
            "        accum += (beta_val & 255) ^ (i * 31);\n"
            "        accum = (accum << 3) ^ (accum >> 5);\n"
            "    }\n"
            "    return accum + alpha_val - beta_val;\n"
            "}\n"
        )
        c_v1_renamed = (
            "static inline int step_alpha(int foo_x, int bar_y) {\n"
            "    int total = foo_x * 3 + bar_y;\n"
            "    for (int k = 0; k < 8; ++k) {\n"
            "        total ^= (k * 17) + foo_x;\n"
            "        total += (bar_y & 255) ^ (k * 31);\n"
            "        total = (total << 3) ^ (total >> 5);\n"
            "    }\n"
            "    return total + foo_x - bar_y;\n"
            "}\n"
        )
        c_v2_struct = (
            c_v1_renamed
            + "\nstatic inline uint32_t matrix_checksum(const uint32_t *m, size_t rows, size_t cols) {\n"
            "    uint32_t h = 0x811C9DC5U;\n"
            "    for (size_t r = 0; r < rows; ++r) {\n"
            "        uint32_t row_acc = 0U;\n"
            "        for (size_t c = 0; c < cols; ++c) {\n"
            "            uint32_t v = m[r * cols + c];\n"
            "            row_acc = (row_acc << 5) ^ (row_acc >> 2) ^ (v * 0x9E3779B1U);\n"
            "        }\n"
            "        h = (h ^ row_acc) * 0x01000193U;\n"
            "        if ((h & 1U) != 0U) { h ^= 0xA5A55A5AU; }\n"
            "    }\n"
            "    return h;\n"
            "}\n"
        )
        boilerplate_old = "// filler line\n" * 40 + "int trivial_blob = 1;\n"

        (repo / "core.c").write_text(c_v1, encoding="utf-8")
        (repo / "lost_proof.lean").write_text(lean_src, encoding="utf-8")
        (repo / "filler.c").write_text(boilerplate_old, encoding="utf-8")
        run_cmd(["git", "add", "."], cwd=repo)
        run_cmd(["git", "commit", "-q", "-m", "c0: initial"], cwd=repo)

        (repo / "core.c").write_text(c_v1_renamed, encoding="utf-8")
        (repo / "lost_proof.lean").unlink()
        (repo / "filler.c").unlink()
        run_cmd(["git", "add", "-A"], cwd=repo)
        run_cmd(["git", "commit", "-q", "-m", "c1: rename + delete"], cwd=repo)

        (repo / "core.c").write_text(c_v2_struct, encoding="utf-8")
        run_cmd(["git", "add", "core.c"], cwd=repo)
        run_cmd(["git", "commit", "-q", "-m", "c2: structural logic"], cwd=repo)

        with tempfile.TemporaryDirectory(prefix="info_hist_work_") as wt:
            runner = InfoRunner(info_bin, Path(wt), default_cache_dir(no_cache))
            ncd_ren = runner.alpha_ncd(c_v1.encode(), c_v1_renamed.encode(), "c")
            ncd_str = runner.alpha_ncd(c_v1_renamed.encode(), c_v2_struct.encode(), "c")
            assert ncd_ren["alpha_ncd"] < 0.03, f"Expected tiny rename alpha_ncd, got {ncd_ren}"
            assert ncd_str["alpha_ncd"] > 20.0 * max(1e-4, ncd_ren["alpha_ncd"]), (
                f"Expected >20x separation: rename={ncd_ren}, struct={ncd_str}"
            )
            orphans = detect_orphaned_invariants(repo, runner, top_k=5, candidate_limit=10)
            assert orphans and orphans[0]["path"] == "lost_proof.lean", f"Unexpected orphans: {orphans}"
            entropy = analyze_commit_entropy(repo, runner, max_transitions=20)
            assert entropy["cosmetic_noise_count"] >= 1, f"Expected cosmetic noise transition: {entropy}"
            mdl_list = entropy["multi_revision_joint_mdl"]
            assert mdl_list and mdl_list[0]["redundancy_pct"] > 20.0, f"Expected >20% MDL savings: {mdl_list}"

    print("[INFO-HISTORY] selftest PASS (alpha-separation >20x, orphan ranking, joint MDL >20%)")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="INFO Temporal Git History MDL & Orphan Invariant Audit")
    ap.add_argument("mode", nargs="?", choices=["audit", "orphans"], default="audit")
    ap.add_argument("--repo", type=Path, default=Path("."))
    ap.add_argument("--info-bin", type=Path, default=DEFAULT_INFO_BIN)
    ap.add_argument("--max-transitions", type=int, default=60)
    ap.add_argument("--top", "--top-orphans", dest="top_orphans", type=int, default=10)
    ap.add_argument("--candidate-limit", type=int, default=48)
    ap.add_argument("--out-json", type=Path)
    ap.add_argument("--out-md", type=Path)
    ap.add_argument("--no-cache", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()

    info_bin = args.info_bin.resolve()
    if not info_bin.is_file():
        print(f"ERROR: INFO binary not found at {info_bin}; run `make all` in INFO.", file=sys.stderr)
        return 1

    if args.selftest:
        return run_selftest(info_bin, args.no_cache)

    repo = args.repo.resolve()
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="info_hist_") as wt:
        runner = InfoRunner(info_bin, Path(wt), default_cache_dir(args.no_cache))
        if args.mode == "orphans":
            orphans = detect_orphaned_invariants(
                repo, runner, top_k=args.top_orphans, candidate_limit=args.candidate_limit
            )
            dt = time.monotonic() - t0
            payload = {"repo": repo.name, "elapsed_sec": round(dt, 2), "orphans": orphans}
            if args.out_json:
                args.out_json.write_text(json.dumps(payload, indent=2), encoding="utf-8")
            print(f"[INFO-HISTORY ORPHANS] repo={repo.name} elapsed={dt:.2f}s found={len(orphans)}")
            for i, o in enumerate(orphans, 1):
                print(
                    f"  #{i:2d} score={o['special_density_score']:6.1f} dens={o['invariant_density']:5.2f} "
                    f"nov={o['novelty_vs_head']:.3f} [{o['lang']}] {o['path']} (@{o['last_commit']})"
                )
            return 0

        storage = measure_storage_baggage(repo)
        entropy = analyze_commit_entropy(repo, runner, max_transitions=args.max_transitions)
        orphans = detect_orphaned_invariants(
            repo, runner, top_k=args.top_orphans, candidate_limit=args.candidate_limit
        )
        dt = time.monotonic() - t0
        report = {
            "repo_name": repo.name,
            "elapsed_sec": round(dt, 2),
            "storage": storage,
            "entropy": entropy,
            "orphans": orphans,
        }
        if args.out_json:
            args.out_json.write_text(json.dumps(report, indent=2), encoding="utf-8")
        md = render_markdown(report)
        if args.out_md:
            args.out_md.write_text(md, encoding="utf-8")
        print(
            f"[INFO-HISTORY AUDIT] repo={repo.name} elapsed={dt:.2f}s commits={storage['commits']} "
            f"dead={storage['dead_blob_fraction']*100:.1f}% cosmetic={entropy['cosmetic_noise_count']}/{entropy['evaluated_transitions']} "
            f"orphans={len(orphans)}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
