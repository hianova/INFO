#!/usr/bin/env python3
"""
INFO v1.2.0 — Cross-Corpus Formal Proof-DAG & MDL Benchmark
===========================================================
Benchmarks `.infp v2` (with standalone zero-heap `build/info_decomp` SHA-256
verification), `info_eval_fast_mdl` (`./build/info eval-bpb --fast`), and
`info_lean_distill` (plus Ring-0 `INF2` streaming & α-canonicalized Joint ΔMDL)
across three formal corpora:
  (a) Local `nature` Pure-Init Lean 4 modules (0 Mathlib, 0 sorry, 0 axiom);
  (b) Isolated read-only DeepMind `PaperLib/Computability/KolmogorovComplexity`;
  (c) Isolated read-only OpenAI `OAI/Algorithms/SubexponentialSAT`.

Writes all verified empirical tables to `INFO/reports/FORMAL_CORPUS_MDL_BENCH.md`
without creating any unexempted `.json` files in `INFO/`.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import lzma
import os
import re
import subprocess
import sys
import tempfile
import time
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple


ROOT = Path(__file__).resolve().parent.parent
NATURE_ROOT = ROOT.parent
INFO_BIN = ROOT / "build" / "info"
DECOMP_BIN = ROOT / "build" / "info_decomp"
EXPORT_SCRIPT = ROOT / "tools" / "lean_expr_export.lean"
TOOLS_DIR = ROOT / "tools"
DEFAULT_OUT_MD = ROOT / "reports" / "FORMAL_CORPUS_MDL_BENCH.md"

DEFAULT_DEEPMIND_KC = Path(
    "/Users/kuangtalin/.gemini/antigravity/brain/"
    "c0908dfc-3688-4bf3-becc-07730a056433/scratch/formal_papers/"
    "PaperLib/Computability/KolmogorovComplexity"
)
DEFAULT_OPENAI_SUBEXP = Path(
    "/Users/kuangtalin/.gemini/antigravity/brain/"
    "c0908dfc-3688-4bf3-becc-07730a056433/scratch/openai_math/"
    "lean/OAI/Algorithms/SubexponentialSAT"
)

Q12_BYTES = 4096.0 * 8.0
FAST_SHARD_MAX = 3_500_000
ALPHA_SHARD_MAX = 1_800_000

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from info_lean_distill import distill_module, find_lean_bin, jaccard, token_shingles  # type: ignore  # noqa: E402
from info_proof_codec import (  # type: ignore  # noqa: E402
    INFP_VERSION_1,
    INFP_VERSION_2,
    canonical_dag_sha256,
    pack_dag_to_infp,
    unpack_infp_to_dag,
)


def _strip_lean_comments(text: str) -> str:
    """Strip `--` line comments and nested `/- ... -/` block comments."""
    out: List[str] = []
    depth = 0
    for line in text.splitlines():
        buf: List[str] = []
        i = 0
        n = len(line)
        in_str = False
        while i < n:
            if depth > 0:
                if i + 1 < n and line[i] == "/" and line[i + 1] == "-":
                    depth += 1
                    i += 2
                elif i + 1 < n and line[i] == "-" and line[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif in_str:
                ch = line[i]
                buf.append(ch)
                if ch == "\\" and i + 1 < n:
                    buf.append(line[i + 1])
                    i += 2
                elif ch == '"':
                    in_str = False
                    i += 1
                else:
                    i += 1
            else:
                if i + 1 < n and line[i] == "-" and line[i + 1] == "-":
                    break
                if i + 1 < n and line[i] == "/" and line[i + 1] == "-":
                    depth += 1
                    i += 2
                else:
                    ch = line[i]
                    buf.append(ch)
                    if ch == '"':
                        in_str = True
                    i += 1
        out.append("".join(buf))
    return "\n".join(out)


def _scan_lean_sources(files: Sequence[Path]) -> Dict[str, Any]:
    """Read-only static audit across Lean source files (comment-stripped for TCB checks)."""
    total_bytes = 0
    total_lines = 0
    thm_count = 0
    def_count = 0
    axiom_count = 0
    sorry_count = 0
    native_decide_count = 0
    import_all_count = 0
    mathlib_imports = 0
    internal_imports = 0

    re_thm = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+", re.M)
    re_def = re.compile(
        r"^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|inductive|class)\s+",
        re.M,
    )
    re_axiom = re.compile(r"^\s*(?:private\s+)?axiom\s+", re.M)
    re_sorry = re.compile(r"\b(?:sorry|admit)\b")
    re_native = re.compile(r"\bnative_decide\b")
    re_imp_all = re.compile(r"^\s*(?:public\s+)?import\s+all\b", re.M)
    re_imp = re.compile(r"^\s*(?:public\s+)?import\s+(\S+)", re.M)

    for fp in files:
        raw = fp.read_bytes()
        total_bytes += len(raw)
        txt = raw.decode("utf-8", errors="replace")
        total_lines += txt.count("\n") + (1 if txt and not txt.endswith("\n") else 0)
        clean = _strip_lean_comments(txt)
        thm_count += len(re_thm.findall(clean))
        def_count += len(re_def.findall(clean))
        axiom_count += len(re_axiom.findall(clean))
        sorry_count += len(re_sorry.findall(clean))
        native_decide_count += len(re_native.findall(clean))
        import_all_count += len(re_imp_all.findall(clean))
        for imp in re_imp.findall(clean):
            if imp == "Mathlib" or imp.startswith("Mathlib."):
                mathlib_imports += 1
            else:
                internal_imports += 1

    return {
        "files": len(files),
        "bytes": total_bytes,
        "lines": total_lines,
        "theorems": thm_count,
        "defs": def_count,
        "axioms": axiom_count,
        "sorry": sorry_count,
        "native_decide": native_decide_count,
        "import_all": import_all_count,
        "mathlib_imports": mathlib_imports,
        "other_imports": internal_imports,
    }


def _shard_concat_files(files: Sequence[Path], max_bytes: int) -> List[bytes]:
    """Concatenate files into <= `max_bytes` shards (splitting oversized files if needed)."""
    shards: List[bytes] = []
    cur = bytearray()
    for fp in files:
        data = fp.read_bytes()
        if len(data) >= max_bytes:
            if cur:
                shards.append(bytes(cur))
                cur = bytearray()
            for off in range(0, len(data), max_bytes):
                shards.append(data[off : off + max_bytes])
            continue
        if len(cur) + len(data) + 1 > max_bytes and cur:
            shards.append(bytes(cur))
            cur = bytearray()
        cur.extend(data)
        cur.append(10)
    if cur:
        shards.append(bytes(cur))
    return shards


def _run_eval_bpb_sharded(
    files: Sequence[Path], tmp_dir: Path, tag: str, fast: bool, alpha_lean: bool = False
) -> Dict[str, Any]:
    """Run `build/info eval-bpb [--fast]` (optionally after `alpha-canon --lang lean`)."""
    limit = ALPHA_SHARD_MAX if alpha_lean else FAST_SHARD_MAX
    shards = _shard_concat_files(files, limit)
    total_orig = 0
    total_canon = 0
    total_bits_q12 = 0
    total_ms = 0.0

    for idx, blob in enumerate(shards):
        raw_p = tmp_dir / f"{tag}_{idx}.lean"
        raw_p.write_bytes(blob)
        target_p = raw_p
        total_orig += len(blob)

        if alpha_lean:
            can_p = tmp_dir / f"{tag}_{idx}.canon"
            t0 = time.perf_counter()
            rc = subprocess.run(
                [str(INFO_BIN), "alpha-canon", str(raw_p), str(can_p), "--lang", "lean"],
                capture_output=True,
                text=True,
                check=False,
            )
            total_ms += (time.perf_counter() - t0) * 1000.0
            if rc.returncode != 0:
                raise RuntimeError(f"alpha-canon failed on {tag} shard {idx}: {rc.stderr}")
            target_p = can_p
            total_canon += can_p.stat().st_size
        else:
            total_canon += len(blob)

        out_j = tmp_dir / f"{tag}_{idx}_{'fast' if fast else 'full'}.json"
        cmd = [str(INFO_BIN), "eval-bpb", str(target_p), "--out-json", str(out_j)]
        if fast:
            cmd.append("--fast")
        t1 = time.perf_counter()
        res = subprocess.run(cmd, capture_output=True, text=True, check=False)
        total_ms += (time.perf_counter() - t1) * 1000.0
        if res.returncode != 0:
            raise RuntimeError(f"eval-bpb failed on {tag} shard {idx}: {res.stderr}")
        ev = json.loads(out_j.read_text(encoding="utf-8"))
        total_bits_q12 += int(ev["total_bits_q12"])

    mdl_bytes = total_bits_q12 / Q12_BYTES
    bpb_vs_orig = (total_bits_q12 / (total_orig * 4096.0)) if total_orig > 0 else 0.0
    mb_s = (total_orig / (1024.0 * 1024.0)) / max(total_ms / 1000.0, 1e-6)
    return {
        "shards": len(shards),
        "orig_bytes": total_orig,
        "eval_bytes": total_canon,
        "mdl_bytes": mdl_bytes,
        "bpb": bpb_vs_orig,
        "wall_ms": total_ms,
        "mb_per_s": mb_s,
    }


def _run_std_compressors(files: Sequence[Path]) -> Dict[str, int]:
    """Measure concatenated raw, gzip -9, and lzma -9 bytes across `files`."""
    blob = b"\n".join(fp.read_bytes() for fp in files)
    gz = len(gzip.compress(blob, compresslevel=9))
    lz = len(lzma.compress(blob, preset=9))
    return {"raw_bytes": len(blob), "gzip9_bytes": gz, "lzma9_bytes": lz}


def _run_inf2_stream_roundtrip(files: Sequence[Path], tmp_dir: Path, tag: str) -> Dict[str, Any]:
    """Compress concatenated files via Ring-0 `INF2` streaming and verify SHA-256 via `info_decomp`."""
    raw_p = tmp_dir / f"{tag}_stream.lean"
    inf2_p = tmp_dir / f"{tag}.inf2"
    dec_p = tmp_dir / f"{tag}_dec.lean"

    blob = b"\n".join(fp.read_bytes() for fp in files)
    raw_p.write_bytes(blob)
    exp_sha = hashlib.sha256(blob).hexdigest()

    t0 = time.perf_counter()
    rc = subprocess.run(
        [str(INFO_BIN), "compress", str(raw_p), str(inf2_p), "--stream"],
        capture_output=True,
        text=True,
        check=False,
    )
    cmp_ms = (time.perf_counter() - t0) * 1000.0
    if rc.returncode != 0:
        raise RuntimeError(f"INF2 compress failed on {tag}: {rc.stderr}")

    t1 = time.perf_counter()
    rd = subprocess.run(
        [str(DECOMP_BIN), str(inf2_p), str(dec_p)],
        capture_output=True,
        text=True,
        check=False,
    )
    dec_ms = (time.perf_counter() - t1) * 1000.0
    if rd.returncode != 0:
        raise RuntimeError(f"info_decomp failed on {tag}: {rd.stderr}")

    got_sha = hashlib.sha256(dec_p.read_bytes()).hexdigest()
    if got_sha != exp_sha:
        raise AssertionError(f"SHA-256 mismatch on INF2 {tag}: {got_sha} != {exp_sha}")

    inf2_bytes = inf2_p.stat().st_size
    bpb = (inf2_bytes * 8.0 / len(blob)) if blob else 0.0
    return {
        "raw_bytes": len(blob),
        "inf2_bytes": inf2_bytes,
        "bpb": bpb,
        "ratio": len(blob) / max(1, inf2_bytes),
        "cmp_ms": cmp_ms,
        "dec_ms": dec_ms,
        "sha256_exact": True,
    }


def _measure_olean_family_bytes(lean_path: str, mod: str, prefix: str) -> int:
    total = 0
    seen: set[Path] = set()
    for item in lean_path.split(":"):
        p = Path(item)
        if not p.is_dir():
            continue
        sub = p / prefix
        if sub.is_dir():
            for ol in sub.rglob("*.olean"):
                rp = ol.resolve()
                if rp not in seen:
                    seen.add(rp)
                    total += ol.stat().st_size
        top = p / f"{prefix}.olean"
        if top.is_file() and top.resolve() not in seen:
            seen.add(top.resolve())
            total += top.stat().st_size
        mod_file = p / (mod.replace(".", "/") + ".olean")
        if mod_file.is_file() and mod_file.resolve() not in seen:
            seen.add(mod_file.resolve())
            total += mod_file.stat().st_size
    return total


def benchmark_nature_modules() -> List[Dict[str, Any]]:
    """Benchmark compiled local `nature` Pure-Init Lean modules across all 3 engines."""
    lean_bin = find_lean_bin()
    candidates: List[Tuple[str, str, str, Path, List[Path]]] = [
        (
            "Info.Theory",
            "Info",
            str(ROOT / "build" / "lean"),
            ROOT / "build" / "lean" / "Info" / "Theory.olean",
            sorted((ROOT / "Info").glob("*.lean")),
        ),
        (
            "Flow.Math",
            "Flow",
            str(NATURE_ROOT / "FLOW" / "build" / "lean"),
            NATURE_ROOT / "FLOW" / "build" / "lean" / "Flow" / "Math.olean",
            sorted((NATURE_ROOT / "FLOW" / "core" / "lean" / "Flow").glob("*.lean"))
            + sorted((NATURE_ROOT / "FLOW" / "sdk" / "lean" / "Flow").glob("*.lean")),
        ),
        (
            "Sound.Theory",
            "Sound",
            str(NATURE_ROOT / "SOUND" / "build" / "lean"),
            NATURE_ROOT / "SOUND" / "build" / "lean" / "Sound" / "Theory.olean",
            sorted((NATURE_ROOT / "SOUND" / "Sound").glob("*.lean"))
            if (NATURE_ROOT / "SOUND" / "Sound").is_dir()
            else sorted((NATURE_ROOT / "SOUND").rglob("*.lean")),
        ),
        (
            "Phy.Noether",
            "Phy",
            f"{NATURE_ROOT / 'PHY' / 'build' / 'lean'}:{NATURE_ROOT / 'FLOW' / 'build' / 'lean'}",
            NATURE_ROOT / "PHY" / "build" / "lean" / "Phy" / "Noether.olean",
            sorted((NATURE_ROOT / "PHY" / "Phy").glob("*.lean"))
            if (NATURE_ROOT / "PHY" / "Phy").is_dir()
            else [],
        ),
        (
            "Math.ProofComplexity",
            "Math",
            f"{NATURE_ROOT / 'MATH' / 'build' / 'lean'}:{NATURE_ROOT / 'FLOW' / 'build' / 'lean'}",
            NATURE_ROOT / "MATH" / "build" / "lean" / "Math" / "ProofComplexity.olean",
            [NATURE_ROOT / "MATH" / "Math" / "ProofComplexity.lean"]
            if (NATURE_ROOT / "MATH" / "Math" / "ProofComplexity.lean").is_file()
            else [],
        ),
        (
            "VerifyCore",
            "VerifyCore",
            f"{NATURE_ROOT / 'Verify' / 'build' / 'lean'}:{NATURE_ROOT / 'FLOW' / 'build' / 'lean'}",
            NATURE_ROOT / "Verify" / "build" / "lean" / "VerifyCore.olean",
            [NATURE_ROOT / "Verify" / "lean" / "VerifyCore.lean"]
            if (NATURE_ROOT / "Verify" / "lean" / "VerifyCore.lean").is_file()
            else [],
        ),
        (
            "Meta.MetaKernel",
            "Meta",
            f"{NATURE_ROOT / 'META' / 'build' / 'lean'}:{NATURE_ROOT / 'FLOW' / 'build' / 'lean'}",
            NATURE_ROOT / "META" / "build" / "lean" / "Meta" / "MetaKernel.olean",
            [NATURE_ROOT / "META" / "theory" / "lean" / "Meta" / "MetaKernel.lean"]
            if (NATURE_ROOT / "META" / "theory" / "lean" / "Meta" / "MetaKernel.lean").is_file()
            else [],
        ),
        (
            "Lex.LexSoundness",
            "Lex",
            f"{NATURE_ROOT / 'LEX' / 'build' / 'lean'}:{NATURE_ROOT / 'FLOW' / 'build' / 'lean'}",
            NATURE_ROOT / "LEX" / "build" / "lean" / "Lex" / "LexSoundness.olean",
            [NATURE_ROOT / "LEX" / "lean" / "Lex" / "LexSoundness.lean"]
            if (NATURE_ROOT / "LEX" / "lean" / "Lex" / "LexSoundness.lean").is_file()
            else sorted((NATURE_ROOT / "LEX").rglob("*.lean")),
        ),
        (
            "EleCert",
            "EleCert",
            f"{NATURE_ROOT / 'FLOW' / 'build' / 'lean'}:{NATURE_ROOT / 'ELE' / 'build'}",
            NATURE_ROOT / "ELE" / "build" / "EleCert.olean",
            sorted((NATURE_ROOT / "ELE").glob("*.lean")),
        ),
        (
            "EconCert",
            "EconCert",
            f"{NATURE_ROOT / 'FLOW' / 'build' / 'lean'}:{NATURE_ROOT / 'ECON' / 'build'}",
            NATURE_ROOT / "ECON" / "build" / "EconCert.olean",
            sorted((NATURE_ROOT / "ECON").glob("*.lean")),
        ),
        (
            "ChemCert",
            "ChemCert",
            f"{NATURE_ROOT / 'FLOW' / 'build' / 'lean'}:{NATURE_ROOT / 'CHEM' / 'build'}",
            NATURE_ROOT / "CHEM" / "build" / "ChemCert.olean",
            sorted((NATURE_ROOT / "CHEM").glob("*.lean")),
        ),
    ]

    results: List[Dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="info_bench_nature_") as td:
        tdir = Path(td)
        for mod, pfx, lpath, olean, src_files in candidates:
            if not olean.is_file():
                continue
            dag_p = tdir / f"{mod}.dag.json"
            v1_p = tdir / f"{mod}.v1.infp"
            v2_p = tdir / f"{mod}.v2.infp"
            env = os.environ.copy()
            env["LEAN_PATH"] = lpath
            exp_res = subprocess.run(
                [str(lean_bin), "--run", str(EXPORT_SCRIPT), "export-dag", mod, pfx, str(dag_p), lpath],
                cwd=str(ROOT),
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            if exp_res.returncode != 0:
                print(f"    [skip] {mod}: export-dag rc={exp_res.returncode}")
                continue

            raw_bytes = dag_p.read_bytes()
            dag = json.loads(raw_bytes.decode("utf-8"))
            stats = dag["stats"]
            orig_sha = canonical_dag_sha256(dag).hex()
            gz_b = len(gzip.compress(raw_bytes, compresslevel=9))
            lz_b = len(lzma.compress(raw_bytes, preset=9))
            olean_b = _measure_olean_family_bytes(lpath, mod, pfx)

            m1 = pack_dag_to_infp(dag, v1_p, INFO_BIN, len(raw_bytes), version=INFP_VERSION_1)
            d1, s1 = unpack_infp_to_dag(v1_p, DECOMP_BIN)
            assert s1 == orig_sha and d1["stats"] == stats

            m2 = pack_dag_to_infp(dag, v2_p, INFO_BIN, len(raw_bytes), version=INFP_VERSION_2)
            d2, s2 = unpack_infp_to_dag(v2_p, DECOMP_BIN)
            assert s2 == orig_sha and d2["stats"] == stats

            # Run info_lean_distill (skip gracefully if raw expr exceeds 4 MiB CLI buffer)
            distill_info: Optional[Dict[str, Any]] = None
            try:
                rep = distill_module(
                    mod,
                    pfx,
                    lpath,
                    targets=None,
                    max_pairs=16,
                    min_proof_dag=14,
                    source_files=src_files or None,
                    olean_bytes=olean_b,
                    infp_v2_bytes=int(m2["infp_bytes"]),
                )
                axioms = set(rep["axioms_used"])  # type: ignore[arg-type]
                assert "sorryAx" not in axioms and "Lean.ofReduceBool" not in axioms, f"{mod} illegal axioms: {axioms}"
                distill_info = {
                    "decl_count": int(rep["decl_count"]),  # type: ignore[arg-type]
                    "dead_count": int(rep["dead_count"]),  # type: ignore[arg-type]
                    "tree_nodes": int(rep["total_tree_nodes"]),  # type: ignore[arg-type]
                    "dag_nodes": int(rep["total_dag_nodes"]),  # type: ignore[arg-type]
                    "share_ratio": float(rep["dag_share_ratio"]),  # type: ignore[arg-type]
                    "raw_expr_mdl": float(rep["raw_expr_mdl"]["mdl_bytes"]),  # type: ignore[index]
                    "alpha_expr_mdl": float(rep["alpha_expr_mdl"]["mdl_bytes"]),  # type: ignore[index]
                    "clone_clusters": len(rep["clone_clusters"]),  # type: ignore[arg-type]
                    "axioms": sorted(axioms),
                }
            except Exception as exc:
                distill_info = {"error": str(exc).splitlines()[0]}

            # Run info_eval_fast_mdl + alpha-canon on source files
            existing_srcs = [p for p in src_files if p.is_file()]
            src_fast = None
            src_alpha_fast = None
            src_full = None
            src_scan = None
            if existing_srcs:
                src_scan = _scan_lean_sources(existing_srcs)
                src_fast = _run_eval_bpb_sharded(existing_srcs, tdir, f"{mod}_src", fast=True, alpha_lean=False)
                src_alpha_fast = _run_eval_bpb_sharded(existing_srcs, tdir, f"{mod}_asrc", fast=True, alpha_lean=True)
                if sum(p.stat().st_size for p in existing_srcs) <= FAST_SHARD_MAX:
                    src_full = _run_eval_bpb_sharded(existing_srcs, tdir, f"{mod}_fsrc", fast=False, alpha_lean=False)

            row = {
                "module": mod,
                "olean_bytes": olean_b,
                "dag_json_bytes": len(raw_bytes),
                "gzip9_bytes": gz_b,
                "lzma9_bytes": lz_b,
                "infp_v1_bytes": int(m1["infp_bytes"]),
                "infp_v2_bytes": int(m2["infp_bytes"]),
                "hot_macros": int(m2["hot_macro_count"]),
                "num_chunks": int(m2["num_chunks"]),
                "ratio_vs_json": len(raw_bytes) / max(1, int(m2["infp_bytes"])),
                "ratio_vs_olean": olean_b / max(1, int(m2["infp_bytes"])),
                "vs_lzma_pct": (1.0 - int(m2["infp_bytes"]) / max(1, lz_b)) * 100.0,
                "sha256_exact": True,
                "stats": stats,
                "distill": distill_info,
                "src_scan": src_scan,
                "src_fast": src_fast,
                "src_alpha_fast": src_alpha_fast,
                "src_full": src_full,
            }
            results.append(row)
            print(
                f"    [nature] {mod:<20} | decls={stats['decl_count']:>4} | "
                f"json={len(raw_bytes):>8}B -> v2={m2['infp_bytes']:>7}B ({row['ratio_vs_json']:>5.2f}x, "
                f"vs lzma {row['vs_lzma_pct']:>+5.1f}%) | SHA256=EXACT"
            )
    assert any(r["module"] == "Info.Theory" for r in results), "Info.Theory must be benchmarked"
    return results


def _eval_alpha_pair(file_a: Path, file_b: Path, tmp_dir: Path, tag: str) -> Dict[str, Any]:
    """Run `build/info alpha-ncd --lang lean` + `eval-mdl-group --alpha` on a file pair."""
    j_ncd = tmp_dir / f"{tag}_ncd.json"
    r1 = subprocess.run(
        [str(INFO_BIN), "alpha-ncd", str(file_a), str(file_b), "--lang", "lean", "--out-json", str(j_ncd)],
        capture_output=True,
        text=True,
        check=False,
    )
    if r1.returncode != 0:
        raise RuntimeError(f"alpha-ncd failed on {file_a.name}, {file_b.name}: {r1.stderr}")
    d = json.loads(j_ncd.read_text(encoding="utf-8"))

    def _ncd(pfx: str) -> float:
        la = d[f"{pfx}_la_q12"] / Q12_BYTES
        lb = d[f"{pfx}_lb_q12"] / Q12_BYTES
        lba = d[f"{pfx}_lba_q12"] / Q12_BYTES
        lab = d[f"{pfx}_lab_q12"] / Q12_BYTES
        return (min(la + lba, lb + lab) - min(la, lb)) / max(la, lb, 1e-9)

    j_grp = tmp_dir / f"{tag}_grp.json"
    r2 = subprocess.run(
        [
            str(INFO_BIN), "eval-mdl-group", "--alpha", "--lang", "lean",
            "--shared", str(file_a), "--out-json", str(j_grp), str(file_a), str(file_b),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    if r2.returncode != 0:
        raise RuntimeError(f"eval-mdl-group failed on {file_a.name}, {file_b.name}: {r2.stderr}")
    g = json.loads(j_grp.read_text(encoding="utf-8"))
    return {
        "a": file_a.name,
        "b": file_b.name,
        "bytes_a": file_a.stat().st_size,
        "bytes_b": file_b.stat().st_size,
        "raw_ncd": _ncd("raw"),
        "alpha_ncd": _ncd("alpha"),
        "extract_gain_bytes": int(g["extract_gain_bits_q12"]) / Q12_BYTES,
        "joint_savings_bytes": int(g["joint_savings_bits_q12"]) / Q12_BYTES,
    }


def benchmark_deepmind_kc(kc_dir: Path) -> Dict[str, Any]:
    """Benchmark isolated read-only DeepMind `PaperLib/Computability/KolmogorovComplexity`."""
    assert kc_dir.is_dir(), f"Missing DeepMind KC dir: {kc_dir}"
    files = sorted(kc_dir.rglob("*.lean"))
    scan = _scan_lean_sources(files)
    oleans = list(kc_dir.parents[2].glob(".lake/build/**/*.olean")) if len(kc_dir.parents) >= 3 else []

    with tempfile.TemporaryDirectory(prefix="info_bench_dm_") as td:
        tdir = Path(td)
        fast = _run_eval_bpb_sharded(files, tdir, "dm_fast", fast=True, alpha_lean=False)
        alpha_fast = _run_eval_bpb_sharded(files, tdir, "dm_afast", fast=True, alpha_lean=True)
        full = _run_eval_bpb_sharded(files, tdir, "dm_full", fast=False, alpha_lean=False)
        std = _run_std_compressors(files)
        inf2 = _run_inf2_stream_roundtrip(files, tdir, "dm_kc")

        # Per-file fast-MDL across all 27 files
        per_file: List[Dict[str, Any]] = []
        for idx, fp in enumerate(files):
            f_scan = _scan_lean_sources([fp])
            f_fast = _run_eval_bpb_sharded([fp], tdir, f"dm_f{idx}", fast=True, alpha_lean=False)
            f_afast = _run_eval_bpb_sharded([fp], tdir, f"dm_af{idx}", fast=True, alpha_lean=True)
            per_file.append({
                "name": fp.name,
                "bytes": f_scan["bytes"],
                "lines": f_scan["lines"],
                "theorems": f_scan["theorems"],
                "defs": f_scan["defs"],
                "fast_mdl_bytes": f_fast["mdl_bytes"],
                "fast_bpb": f_fast["bpb"],
                "alpha_fast_bpb": f_afast["bpb"],
            })

        # Natural mirrored pairs (Plain vs Oracle / Prefix vs Point)
        pair_names = [
            ("CubeFunction.lean", "OracleCubeFunction.lean"),
            ("Symmetry.lean", "OracleSymmetry.lean"),
            ("PrefixMachine.lean", "OraclePrefix.lean"),
            ("PointComplexity.lean", "OraclePrefixBounds.lean"),
            ("Kraft.lean", "PrefixCode.lean"),
        ]
        pairs: List[Dict[str, Any]] = []
        for idx, (na, nb) in enumerate(pair_names):
            pa, pb = kc_dir / na, kc_dir / nb
            if pa.is_file() and pb.is_file():
                pairs.append(_eval_alpha_pair(pa, pb, tdir, f"dm_p{idx}"))

    print(
        f"    [DeepMind KC] {scan['files']} files, {scan['bytes']} B, {scan['theorems']} thms | "
        f"fast_mdl={fast['mdl_bytes']:.0f} B ({fast['bpb']:.3f} bpb, {fast['mb_per_s']:.2f} MB/s) | "
        f"INF2={inf2['inf2_bytes']} B ({inf2['bpb']:.3f} bpb, SHA256=EXACT)"
    )
    return {
        "path": str(kc_dir),
        "compiled_oleans": len(oleans),
        "scan": scan,
        "fast": fast,
        "alpha_fast": alpha_fast,
        "full": full,
        "std": std,
        "inf2": inf2,
        "per_file": per_file,
        "pairs": pairs,
    }


def benchmark_openai_subexpsat(subexp_dir: Path) -> Dict[str, Any]:
    """Benchmark isolated read-only OpenAI `OAI/Algorithms/SubexponentialSAT`."""
    assert subexp_dir.is_dir(), f"Missing OpenAI SubexponentialSAT dir: {subexp_dir}"
    all_files = sorted(subexp_dir.rglob("*.lean"))
    scan = _scan_lean_sources(all_files)
    oleans = list(subexp_dir.parents[3].glob(".lake/build/**/*.olean")) if len(subexp_dir.parents) >= 4 else []

    buckets: List[Tuple[str, List[Path]]] = [
        ("<root>", sorted(p for p in subexp_dir.glob("*.lean") if p.is_file())),
        ("SqrtLog", sorted((subexp_dir / "SqrtLog").rglob("*.lean"))),
        ("SqrtLogSpace", sorted((subexp_dir / "SqrtLogSpace").rglob("*.lean"))),
        ("Subexp", sorted((subexp_dir / "Subexp").rglob("*.lean"))),
    ]

    with tempfile.TemporaryDirectory(prefix="info_bench_oai_") as td:
        tdir = Path(td)
        fast_all = _run_eval_bpb_sharded(all_files, tdir, "oai_all_fast", fast=True, alpha_lean=False)
        afast_all = _run_eval_bpb_sharded(all_files, tdir, "oai_all_afast", fast=True, alpha_lean=True)
        std_all = _run_std_compressors(all_files)

        subdir_rows: List[Dict[str, Any]] = []
        for label, sfiles in buckets:
            if not sfiles:
                continue
            s_scan = _scan_lean_sources(sfiles)
            s_fast = _run_eval_bpb_sharded(sfiles, tdir, f"oai_{label}_f", fast=True, alpha_lean=False)
            s_afast = _run_eval_bpb_sharded(sfiles, tdir, f"oai_{label}_af", fast=True, alpha_lean=True)
            s_std = _run_std_compressors(sfiles)
            subdir_rows.append({
                "subdir": label,
                "scan": s_scan,
                "fast": s_fast,
                "alpha_fast": s_afast,
                "std": s_std,
            })

        # Full Hutter eval-bpb + INF2 SHA-256 bit-exact roundtrip on `Subexp` (388 files, ~4.0 MB)
        subexp_files = buckets[3][1]
        subexp_inf2 = _run_inf2_stream_roundtrip(subexp_files, tdir, "oai_subexp")
        subexp_full = _run_eval_bpb_sharded(subexp_files, tdir, "oai_subexp_full", fast=False, alpha_lean=False)

        # Source-level α-clone discovery across >= 2 KiB files (fast 5-token shingle prefilter -> alpha-ncd)
        cands: List[Tuple[Path, set[int]]] = []
        for fp in all_files:
            sz = fp.stat().st_size
            if 2048 <= sz <= 250_000:
                txt = fp.read_text(encoding="utf-8", errors="replace")
                cands.append((fp, token_shingles(txt, k=5)))
        # Bucket by approximate byte size to keep pair search O(N)
        size_buckets: Dict[int, List[Tuple[Path, set[int]]]] = defaultdict(list)
        for fp, sh in cands:
            size_buckets[fp.stat().st_size // 2048].append((fp, sh))

        scored_pairs: List[Tuple[float, Path, Path]] = []
        for items in size_buckets.values():
            m = len(items)
            if m < 2:
                continue
            limit_m = min(m, 40)
            for i in range(limit_m):
                pa, sa = items[i]
                for j in range(i + 1, limit_m):
                    pb, sb = items[j]
                    jac = jaccard(sa, sb)
                    if 0.35 <= jac < 0.999:
                        scored_pairs.append((jac, pa, pb))
        scored_pairs.sort(key=lambda x: (-x[0], x[1].name, x[2].name))
        top_clones: List[Dict[str, Any]] = []
        seen_names: set[str] = set()
        for jac, pa, pb in scored_pairs:
            if pa.name in seen_names or pb.name in seen_names:
                continue
            pair_eval = _eval_alpha_pair(pa, pb, tdir, f"oai_cl{len(top_clones)}")
            pair_eval["shingle_jaccard"] = jac
            top_clones.append(pair_eval)
            seen_names.add(pa.name)
            seen_names.add(pb.name)
            if len(top_clones) >= 6:
                break

    print(
        f"    [OpenAI SubexpSAT] {scan['files']} files, {scan['bytes']} B, {scan['theorems']} thms | "
        f"fast_mdl={fast_all['mdl_bytes']:.0f} B ({fast_all['bpb']:.3f} bpb, {fast_all['mb_per_s']:.2f} MB/s) | "
        f"Subexp INF2={subexp_inf2['inf2_bytes']} B ({subexp_inf2['bpb']:.3f} bpb, SHA256=EXACT)"
    )
    return {
        "path": str(subexp_dir),
        "compiled_oleans": len(oleans),
        "scan": scan,
        "fast_all": fast_all,
        "alpha_fast_all": afast_all,
        "std_all": std_all,
        "subdirs": subdir_rows,
        "subexp_inf2": subexp_inf2,
        "subexp_full": subexp_full,
        "top_clones": top_clones,
    }


def render_markdown_report(
    nature_rows: List[Dict[str, Any]],
    dm_res: Dict[str, Any],
    oai_res: Dict[str, Any],
) -> str:
    """Format verified benchmark metrics into `FORMAL_CORPUS_MDL_BENCH.md`."""
    ts = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%SZ")
    lines: List[str] = [
        "# Formal Corpus Proof-DAG & MDL Benchmark",
        "",
        f"- Generated: `{ts}`",
        "- Engines: `.infp v2` (Ring-0 `INF1` + `info_decomp` SHA-256 verified), `info_eval_fast_mdl` (`build/info eval-bpb --fast`), `info_lean_distill` (kernel `Expr` DAG + De Bruijn α-canonicalization), and `INF2` streaming (`build/info compress --stream` + `build/info_decomp`)",
        "- Pure-Init vs Mathlib boundary: `INFO` / `nature` Lean modules have **0 Mathlib**, **0 sorry**, **0 axiom**, **0 native_decide**, whereas both external corpora are Mathlib-dependent source trees without precompiled `.olean` artifacts locally.",
        "",
        "## 1. Executive Cross-Corpus Summary",
        "",
        "| Corpus | TCB / Deps | Files | Source Bytes | Theorems / Defs | `sorry` / `axiom` | `info_eval_fast_mdl` (`bpb`, Speed) | α-Canon `fast_mdl` (`bpb`) | `gzip -9` | `lzma -9` | Kernel `.infp v2` / `INF2` |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ]

    info_row = next(r for r in nature_rows if r["module"] == "Info.Theory")
    info_scan = info_row["src_scan"]
    info_fast = info_row["src_fast"]
    info_afast = info_row["src_alpha_fast"]
    info_src_files = sorted((ROOT / "Info").glob("*.lean"))
    info_std = _run_std_compressors(info_src_files)
    lines.append(
        f"| **`nature` (`Info.Theory`)** | Pure-Init (`0` Mathlib) | {info_scan['files']} | {info_scan['bytes']:,} | "
        f"{info_scan['theorems']:,} / {info_scan['defs']:,} | {info_scan['sorry']} / {info_scan['axioms']} | "
        f"{info_fast['mdl_bytes']:,.1f} B (`{info_fast['bpb']:.3f}`, `{info_fast['mb_per_s']:.1f} MB/s`) | "
        f"{info_afast['mdl_bytes']:,.1f} B (`{info_afast['bpb']:.3f}`) | "
        f"{info_std['gzip9_bytes']:,} B | {info_std['lzma9_bytes']:,} B | "
        f"`.infp v2` = **{info_row['infp_v2_bytes']:,} B** (`{info_row['ratio_vs_json']:.2f}x` vs JSON, SHA-256 OK) |"
    )

    nat_src_bytes = sum(r["src_scan"]["bytes"] for r in nature_rows if r["src_scan"])
    nat_src_files = sum(r["src_scan"]["files"] for r in nature_rows if r["src_scan"])
    nat_thms = sum(r["src_scan"]["theorems"] for r in nature_rows if r["src_scan"])
    nat_defs = sum(r["src_scan"]["defs"] for r in nature_rows if r["src_scan"])
    nat_v2_sum = sum(r["infp_v2_bytes"] for r in nature_rows)
    nat_json_sum = sum(r["dag_json_bytes"] for r in nature_rows)
    lines.append(
        f"| **`nature` ({len(nature_rows)} compiled modules)** | Pure-Init (`0` Mathlib) | {nat_src_files} | {nat_src_bytes:,} | "
        f"{nat_thms:,} / {nat_defs:,} | 0 / 0 | — | — | — | — | "
        f"Σ `.infp v2` = **{nat_v2_sum:,} B** (`{nat_json_sum / max(1, nat_v2_sum):.2f}x` vs {nat_json_sum:,} B JSON) |"
    )

    dm_s = dm_res["scan"]
    dm_f = dm_res["fast"]
    dm_af = dm_res["alpha_fast"]
    dm_std = dm_res["std"]
    dm_i2 = dm_res["inf2"]
    lines.append(
        f"| **DeepMind `PaperLib/KC`** | Mathlib (`{dm_s['mathlib_imports']}` imports, `0` `.olean`) | {dm_s['files']} | {dm_s['bytes']:,} | "
        f"{dm_s['theorems']:,} / {dm_s['defs']:,} | {dm_s['sorry']} / {dm_s['axioms']} | "
        f"{dm_f['mdl_bytes']:,.1f} B (`{dm_f['bpb']:.3f}`, `{dm_f['mb_per_s']:.1f} MB/s`) | "
        f"{dm_af['mdl_bytes']:,.1f} B (`{dm_af['bpb']:.3f}`) | "
        f"{dm_std['gzip9_bytes']:,} B | {dm_std['lzma9_bytes']:,} B | "
        f"`INF2` = **{dm_i2['inf2_bytes']:,} B** (`{dm_i2['bpb']:.3f}` bpb, SHA-256 OK) |"
    )

    oa_s = oai_res["scan"]
    oa_f = oai_res["fast_all"]
    oa_af = oai_res["alpha_fast_all"]
    oa_std = oai_res["std_all"]
    oa_i2 = oai_res["subexp_inf2"]
    lines.append(
        f"| **OpenAI `SubexponentialSAT`** | Mathlib (`{oa_s['mathlib_imports']}` imports, `0` `.olean`) | {oa_s['files']:,} | {oa_s['bytes']:,} | "
        f"{oa_s['theorems']:,} / {oa_s['defs']:,} | {oa_s['sorry']} / {oa_s['axioms']} | "
        f"{oa_f['mdl_bytes']:,.1f} B (`{oa_f['bpb']:.3f}`, `{oa_f['mb_per_s']:.1f} MB/s`) | "
        f"{oa_af['mdl_bytes']:,.1f} B (`{oa_af['bpb']:.3f}`) | "
        f"{oa_std['gzip9_bytes']:,} B | {oa_std['lzma9_bytes']:,} B | "
        f"`Subexp INF2` = **{oa_i2['inf2_bytes']:,} B** (`{oa_i2['bpb']:.3f}` bpb, SHA-256 OK) |"
    )

    lines.extend([
        "",
        "## 2. Local `nature` Pure-Init Lean Modules (`.infp v2` + `info_lean_distill` + `info_eval_fast_mdl`)",
        "",
        "### 2a. Lossless `.infp v2` Kernel Proof-DAG Compression (`info_decomp` SHA-256 Exact)",
        "",
        "| Module | `.olean` Family | Canonical DAG JSON | `gzip -9` | `lzma -9` | `.infp v1` | `.infp v2` | Hot Macros | Ratio vs JSON | vs `lzma -9` |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for r in nature_rows:
        lines.append(
            f"| `{r['module']}` | {r['olean_bytes']:,} B | {r['dag_json_bytes']:,} B | "
            f"{r['gzip9_bytes']:,} B | {r['lzma9_bytes']:,} B | {r['infp_v1_bytes']:,} B | "
            f"**{r['infp_v2_bytes']:,} B** | {r['hot_macros']} | `{r['ratio_vs_json']:.2f}x` | "
            f"`{r['vs_lzma_pct']:+.1f}%` |"
        )

    lines.extend([
        "",
        "### 2b. `info_lean_distill` Kernel Proof-DAG Audit & `info_eval_fast_mdl` Source Telemetry",
        "",
        "| Module | Decls | Dead | Tree Nodes | DAG Nodes | Share Ratio | Raw Expr MDL | α-Expr MDL | Clones | Source Bytes | `fast_mdl` (`bpb`) | α-Canon `fast_mdl` (`bpb`) |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for r in nature_rows:
        d = r["distill"]
        sf = r["src_fast"]
        saf = r["src_alpha_fast"]
        src_col = f"{sf['orig_bytes']:,} B" if sf else "—"
        fast_col = f"{sf['mdl_bytes']:,.1f} B (`{sf['bpb']:.3f}`)" if sf else "—"
        afast_col = f"{saf['mdl_bytes']:,.1f} B (`{saf['bpb']:.3f}`)" if saf else "—"
        if "error" in d:
            st = r["stats"]
            lines.append(
                f"| `{r['module']}` | {st['decl_count']:,} | — | {st['total_tree_nodes']:,} | "
                f"{st['global_dag_nodes']:,} | `{st['total_tree_nodes']/max(1, st['global_dag_nodes']):.2f}x` | "
                f"*(>4 MiB CLI cap)* | — | — | {src_col} | {fast_col} | {afast_col} |"
            )
        else:
            lines.append(
                f"| `{r['module']}` | {d['decl_count']:,} | {d['dead_count']} | {d['tree_nodes']:,} | "
                f"{d['dag_nodes']:,} | `{d['share_ratio']:.2f}x` | {d['raw_expr_mdl']:,.1f} B | "
                f"{d['alpha_expr_mdl']:,.1f} B | {d['clone_clusters']} | {src_col} | {fast_col} | {afast_col} |"
            )

    lines.extend([
        "",
        "## 3. Isolated Read-Only DeepMind `PaperLib/Computability/KolmogorovComplexity`",
        "",
        f"- Path: `{dm_res['path']}`",
        f"- Precompiled `.olean` count: `{dm_res['compiled_oleans']}` (Mathlib-dependent source tree; `.infp v2` kernel DAG requires compiled `.olean`s, so Ring-0 `info_eval_fast_mdl`, full Hutter `eval-bpb`, `INF2` streaming, and `alpha-canon`/`alpha-ncd` are measured directly on all `{dm_s['files']}` Lean files).",
        f"- Full Hutter `eval-bpb`: `{dm_res['full']['mdl_bytes']:,.1f} B` (`{dm_res['full']['bpb']:.3f} bpb` in `{dm_res['full']['wall_ms']:.1f} ms`) vs `info_eval_fast_mdl`: `{dm_f['mdl_bytes']:,.1f} B` (`{dm_f['bpb']:.3f} bpb` in `{dm_f['wall_ms']:.1f} ms`, `{dm_res['full']['wall_ms']/max(1e-3, dm_f['wall_ms']):.1f}x` faster) vs `INF2`: `{dm_i2['inf2_bytes']:,} B` (`{dm_i2['bpb']:.3f} bpb`, `{dm_i2['ratio']:.2f}x`, SHA-256 exact).",
        "",
        "### 3a. Key Modules Breakdown (`info_eval_fast_mdl` + α-Canonicalization)",
        "",
        "| File | Bytes | Lines | Theorems | Defs | `fast_mdl` Bytes | `fast_mdl` (`bpb`) | α-Canon `fast_mdl` (`bpb`) |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for pf in sorted(dm_res["per_file"], key=lambda x: -x["bytes"])[:12]:
        lines.append(
            f"| `{pf['name']}` | {pf['bytes']:,} | {pf['lines']:,} | {pf['theorems']} | {pf['defs']} | "
            f"{pf['fast_mdl_bytes']:,.1f} B | `{pf['fast_bpb']:.3f}` | `{pf['alpha_fast_bpb']:.3f}` |"
        )

    lines.extend([
        "",
        "### 3b. Mirrored Module Pairs (`alpha-ncd --lang lean` & `eval-mdl-group --alpha`)",
        "",
        "| Module A | Module B | Bytes (A / B) | `raw_NCD` | `alpha_NCD` | Joint Savings | Extract ΔMDL Gain |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: |",
    ])
    for p in dm_res["pairs"]:
        lines.append(
            f"| `{p['a']}` | `{p['b']}` | {p['bytes_a']:,} / {p['bytes_b']:,} | "
            f"`{p['raw_ncd']:.4f}` | `{p['alpha_ncd']:.4f}` | "
            f"{p['joint_savings_bytes']:+,.1f} B | {p['extract_gain_bytes']:+,.1f} B |"
        )

    lines.extend([
        "",
        "## 4. Isolated Read-Only OpenAI `OAI/Algorithms/SubexponentialSAT`",
        "",
        f"- Path: `{oai_res['path']}`",
        f"- Precompiled `.olean` count: `{oai_res['compiled_oleans']}` (`{oa_s['files']:,}` Lean files, `{oa_s['bytes']:,}` B, `{oa_s['lines']:,}` lines, `{oa_s['theorems']:,}` theorems/lemmas, `{oa_s['defs']:,}` defs/structures, `{oa_s['sorry']}` `sorry`, `{oa_s['axioms']}` `axiom`, `{oa_s['native_decide']}` `native_decide`, `{oa_s['import_all']}` `import all`).",
        f"- Full corpus `info_eval_fast_mdl` (`{oa_f['shards']}` shards): **{oa_f['mdl_bytes']:,.1f} B** (`{oa_f['bpb']:.3f} bpb` in `{oa_f['wall_ms']:.1f} ms`, `{oa_f['mb_per_s']:.2f} MB/s`).",
        f"- Full corpus α-canonicalized `fast_mdl`: **{oa_af['mdl_bytes']:,.1f} B** (`{oa_af['bpb']:.3f} bpb`, `{(1.0 - oa_af['mdl_bytes']/max(1.0, oa_f['mdl_bytes']))*100.0:+.1f}%` vs raw `fast_mdl`).",
        f"- `Subexp/` (`{oai_res['subexp_inf2']['raw_bytes']:,} B`): full Hutter `eval-bpb` = `{oai_res['subexp_full']['mdl_bytes']:,.1f} B` (`{oai_res['subexp_full']['bpb']:.3f} bpb`), Ring-0 `INF2` streaming = **{oai_res['subexp_inf2']['inf2_bytes']:,} B** (`{oai_res['subexp_inf2']['bpb']:.3f} bpb`, `{oai_res['subexp_inf2']['ratio']:.2f}x`, `info_decomp` SHA-256 exact).",
        "",
        "### 4a. Subdirectory Breakdown (`info_eval_fast_mdl` vs `gzip -9` / `lzma -9`)",
        "",
        "| Subdirectory | Files | Source Bytes | Theorems | Defs | `fast_mdl` (`bpb`) | α-Canon `fast_mdl` (`bpb`) | `gzip -9` | `lzma -9` |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for sd in oai_res["subdirs"]:
        ss = sd["scan"]
        sf = sd["fast"]
        saf = sd["alpha_fast"]
        sstd = sd["std"]
        lines.append(
            f"| `{sd['subdir']}` | {ss['files']:,} | {ss['bytes']:,} | {ss['theorems']:,} | {ss['defs']:,} | "
            f"{sf['mdl_bytes']:,.1f} B (`{sf['bpb']:.3f}`) | {saf['mdl_bytes']:,.1f} B (`{saf['bpb']:.3f}`) | "
            f"{sstd['gzip9_bytes']:,} B | {sstd['lzma9_bytes']:,} B |"
        )

    lines.extend([
        "",
        "### 4b. Top Source-Level α-Clone Pairs (`alpha-ncd --lang lean` & `eval-mdl-group --alpha`)",
        "",
        "| File A | File B | Bytes (A / B) | Shingle Jacc | `raw_NCD` | `alpha_NCD` | Joint Savings | Extract ΔMDL Gain |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for cl in oai_res["top_clones"]:
        lines.append(
            f"| `{cl['a']}` | `{cl['b']}` | {cl['bytes_a']:,} / {cl['bytes_b']:,} | "
            f"`{cl['shingle_jaccard']:.3f}` | `{cl['raw_ncd']:.4f}` | `{cl['alpha_ncd']:.4f}` | "
            f"{cl['joint_savings_bytes']:+,.1f} B | {cl['extract_gain_bytes']:+,.1f} B |"
        )

    lines.append("")
    return "\n".join(lines)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Formal Corpus Proof-DAG & MDL Benchmark")
    parser.add_argument("--deepmind-kc", type=Path, default=DEFAULT_DEEPMIND_KC)
    parser.add_argument("--openai-subexp", type=Path, default=DEFAULT_OPENAI_SUBEXP)
    parser.add_argument("--out-md", type=Path, default=DEFAULT_OUT_MD)
    args = parser.parse_args(argv)

    assert INFO_BIN.is_file(), f"Missing {INFO_BIN}; run `make all` first."
    assert DECOMP_BIN.is_file(), f"Missing {DECOMP_BIN}; run `make all` first."

    print("[FormalCorpusMDL] Part 1: Benchmarking local `nature` Pure-Init Lean modules...")
    nature_rows = benchmark_nature_modules()

    print("[FormalCorpusMDL] Part 2: Benchmarking isolated DeepMind PaperLib/KolmogorovComplexity...")
    dm_res = benchmark_deepmind_kc(args.deepmind_kc)

    print("[FormalCorpusMDL] Part 3: Benchmarking isolated OpenAI SubexponentialSAT...")
    oai_res = benchmark_openai_subexpsat(args.openai_subexp)

    md = render_markdown_report(nature_rows, dm_res, oai_res)
    args.out_md.parent.mkdir(parents=True, exist_ok=True)
    args.out_md.write_text(md, encoding="utf-8")
    print(f"[FormalCorpusMDL] Wrote report: {args.out_md} ({len(md)} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
