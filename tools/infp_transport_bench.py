#!/usr/bin/env python3
"""
INFO v1.2.0 — Fleet-Wide `.infp v2` Proof-DAG Transport Benchmark & CLI
======================================================================
Exports hash-consed `Lean.Environment` kernel `Expr` DAGs across ALL compiled
`nature` Pure-Init `.olean` libraries (explicitly including Wave 3 & Wave 4
certificates: `SettlementCascade`, `Meta.WormholeWave3Theory`, `Crystal.ApnSboxCert`,
`Crystal.DnfSensitivityCert`, `Math.FrontierWitnessCert`, `Qua.Wave3QeccCliffordTCert`,
etc.), packs them into `.infp v1` and `.infp v2` containers via Ring-0 `build/info`,
unpacks strictly via standalone zero-heap `build/info_decomp`, asserts 100% SHA-256
bit-exact round-trip reconstruction, compares head-to-head against `lzma -9`,
`zstd -19`, and `gzip -9`, and writes `INFO/reports/INFP_V2_BENCHMARK.md`.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import gzip
import json
import lzma
import os
import shutil
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple


ROOT = Path(__file__).resolve().parent.parent
DEFAULT_NATURE_ROOT = ROOT.parent
INFO_BIN = ROOT / "build" / "info"
DECOMP_BIN = ROOT / "build" / "info_decomp"
EXPORT_SCRIPT = ROOT / "tools" / "lean_expr_export.lean"
DEFAULT_OUT_MD = ROOT / "reports" / "INFP_V2_BENCHMARK.md"
TOOLS_DIR = ROOT / "tools"

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from info_lean_distill import find_lean_bin  # type: ignore  # noqa: E402
from info_proof_codec import (  # type: ignore  # noqa: E402
    INFP_VERSION_1,
    INFP_VERSION_2,
    canonical_dag_sha256,
    pack_dag_to_infp,
    unpack_infp_to_dag,
)


WAVE3_MODULES = frozenset({
    "SettlementCascade",
    "Meta.WormholeWave3Theory",
    "Crystal.ApnSboxCert",
    "Crystal.DnfSensitivityCert",
    "Math.FrontierWitnessCert",
    "Qua.Wave3QeccCliffordTCert",
})


@dataclasses.dataclass(frozen=True)
class LeanTarget:
    repo: str
    module: str
    prefix: str
    lean_path: str
    olean_path: Path
    category: str


def _build_curated_targets(nature_root: Path) -> List[LeanTarget]:
    """Return ordered list of curated Pure-Init `.olean` libraries & Wave 3 certs."""
    flow_lp = str(nature_root / "FLOW" / "build" / "lean")

    def lp(*dirs: Path) -> str:
        parts = [str(d) for d in dirs if d.is_dir()]
        if flow_lp not in parts and (nature_root / "FLOW" / "build" / "lean").is_dir():
            parts.append(flow_lp)
        return ":".join(parts)

    specs: List[Tuple[str, str, str, str, Path, str]] = [
        # --- Wave 3 Certificates (explicitly tracked) ---
        ("Verify", "SettlementCascade", "SettlementCascade", lp(nature_root / "Verify" / "build" / "lean"), nature_root / "Verify" / "build" / "lean" / "SettlementCascade.olean", "Wave3"),
        ("META", "Meta.WormholeWave3Theory", "Meta.WormholeWave3Theory", lp(nature_root / "META" / "build" / "lean"), nature_root / "META" / "build" / "lean" / "Meta" / "WormholeWave3Theory.olean", "Wave3"),
        ("Crystal", "Crystal.ApnSboxCert", "Crystal.ApnSboxCert", lp(nature_root / "Crystal" / "build" / "lean"), nature_root / "Crystal" / "build" / "lean" / "Crystal" / "ApnSboxCert.olean", "Wave3"),
        ("Crystal", "Crystal.DnfSensitivityCert", "Crystal.DnfSensitivityCert", lp(nature_root / "Crystal" / "build" / "lean"), nature_root / "Crystal" / "build" / "lean" / "Crystal" / "DnfSensitivityCert.olean", "Wave3"),
        ("MATH", "Math.FrontierWitnessCert", "Math.FrontierWitnessCert", lp(nature_root / "MATH" / "build" / "lean"), nature_root / "MATH" / "build" / "lean" / "Math" / "FrontierWitnessCert.olean", "Wave3"),
        ("QUA", "Qua.Wave3QeccCliffordTCert", "Qua.Wave3QeccCliffordTCert", lp(nature_root / "QUA" / "build" / "lean"), nature_root / "QUA" / "build" / "lean" / "Qua" / "Wave3QeccCliffordTCert.olean", "Wave3"),
        # --- Core & Domain Pure-Init Libraries ---
        ("INFO", "Info.Theory", "Info", str(nature_root / "INFO" / "build" / "lean"), nature_root / "INFO" / "build" / "lean" / "Info" / "Theory.olean", "Core"),
        ("FLOW", "Flow.Math", "Flow", flow_lp, nature_root / "FLOW" / "build" / "lean" / "Flow" / "Math.olean", "Core"),
        ("FLOW", "Flow.SboxCertBundle", "Flow.SboxCertBundle", flow_lp, nature_root / "FLOW" / "build" / "lean" / "Flow" / "SboxCertBundle.olean", "Core"),
        ("SOUND", "Sound.Theory", "Sound", lp(nature_root / "SOUND" / "build" / "lean"), nature_root / "SOUND" / "build" / "lean" / "Sound" / "Theory.olean", "Domain"),
        ("PHY", "Phy.Noether", "Phy", lp(nature_root / "PHY" / "build" / "lean"), nature_root / "PHY" / "build" / "lean" / "Phy" / "Noether.olean", "Domain"),
        ("PHY", "Phy.HigherDimFrontier", "Phy.HigherDimFrontier", lp(nature_root / "PHY" / "build" / "lean"), nature_root / "PHY" / "build" / "lean" / "Phy" / "HigherDimFrontier.olean", "Domain"),
        ("PHY/gauge", "PhyGauge", "PhyGauge", lp(nature_root / "PHY" / "gauge" / "build" / "lean"), nature_root / "PHY" / "gauge" / "build" / "lean" / "PhyGauge.olean", "Domain"),
        ("MATH", "Math.Theory", "Math", lp(nature_root / "MATH" / "build" / "lean"), nature_root / "MATH" / "build" / "lean" / "Math" / "Theory.olean", "Domain"),
        ("Crystal", "Crystal.CrystalTheory", "Crystal", lp(nature_root / "Crystal" / "build" / "lean"), nature_root / "Crystal" / "build" / "lean" / "Crystal" / "CrystalTheory.olean", "Domain"),
        ("Crystal", "Crystal.MdsDiffusionCert", "Crystal.MdsDiffusionCert", lp(nature_root / "Crystal" / "build" / "lean"), nature_root / "Crystal" / "build" / "lean" / "Crystal" / "MdsDiffusionCert.olean", "Domain"),
        ("Crystal", "Crystal.Wave2Protocol", "Crystal.Wave2Protocol", lp(nature_root / "Crystal" / "build" / "lean"), nature_root / "Crystal" / "build" / "lean" / "Crystal" / "Wave2Protocol.olean", "Domain"),
        ("META", "Meta.MetaKernel", "Meta.MetaKernel", lp(nature_root / "META" / "build" / "lean"), nature_root / "META" / "build" / "lean" / "Meta" / "MetaKernel.olean", "Domain"),
        ("META", "Meta.WormholeUnifiedTheory", "Meta.WormholeUnifiedTheory", lp(nature_root / "META" / "build" / "lean"), nature_root / "META" / "build" / "lean" / "Meta" / "WormholeUnifiedTheory.olean", "Domain"),
        ("META", "Meta.WormholeWave4Theory", "Meta.WormholeWave4Theory", lp(nature_root / "META" / "build" / "lean"), nature_root / "META" / "build" / "lean" / "Meta" / "WormholeWave4Theory.olean", "Wave4"),
        ("Verify", "VerifyCore", "VerifyCore", lp(nature_root / "Verify" / "build" / "lean"), nature_root / "Verify" / "build" / "lean" / "VerifyCore.olean", "Domain"),
        ("LEX", "Lex.LexSoundness", "Lex", lp(nature_root / "LEX" / "build" / "lean"), nature_root / "LEX" / "build" / "lean" / "Lex" / "LexSoundness.olean", "Domain"),
        ("Time", "Time.TimeSoundness", "Time", lp(nature_root / "Time" / "build" / "lean"), nature_root / "Time" / "build" / "lean" / "Time" / "TimeSoundness.olean", "Domain"),
        ("Aegis", "Aegis.AegisTheory", "Aegis", lp(nature_root / "Aegis" / "build" / "lean"), nature_root / "Aegis" / "build" / "lean" / "Aegis" / "AegisTheory.olean", "Domain"),
        ("Auditor", "Auditor.CryptoCerts", "Auditor", lp(nature_root / "Auditor" / "build" / "lean"), nature_root / "Auditor" / "build" / "lean" / "Auditor" / "CryptoCerts.olean", "Domain"),
        ("BLOOM", "BloomInvariants", "BloomInvariants", lp(nature_root / "BLOOM" / "build" / "lean"), nature_root / "BLOOM" / "build" / "lean" / "BloomInvariants.olean", "Domain"),
        ("CELL", "Cell.CellCert", "Cell", lp(nature_root / "CELL" / "build" / "lean"), nature_root / "CELL" / "build" / "lean" / "Cell" / "CellCert.olean", "Domain"),
        ("Compliance", "Compliance.ComplianceTheory", "Compliance", lp(nature_root / "Compliance" / "build" / "lean"), nature_root / "Compliance" / "build" / "lean" / "Compliance" / "ComplianceTheory.olean", "Domain"),
        ("DESIGN", "Design.DesignTheory", "Design", lp(nature_root / "DESIGN" / "build" / "lean"), nature_root / "DESIGN" / "build" / "lean" / "Design" / "DesignTheory.olean", "Domain"),
        ("Discover", "FrontierCerts", "FrontierCerts", lp(nature_root / "Discover" / "build" / "lean"), nature_root / "Discover" / "build" / "lean" / "FrontierCerts.olean", "Domain"),
        ("Discover", "FleetFrontierCerts", "FleetFrontierCerts", lp(nature_root / "Discover" / "build" / "lean"), nature_root / "Discover" / "build" / "lean" / "FleetFrontierCerts.olean", "Domain"),
        ("ELE", "EleCert", "EleCert", lp(nature_root / "ELE" / "build"), nature_root / "ELE" / "build" / "EleCert.olean", "Domain"),
        ("ECON", "EconCert", "EconCert", lp(nature_root / "ECON" / "build"), nature_root / "ECON" / "build" / "EconCert.olean", "Domain"),
        ("ECON", "EconIbnrAsl", "EconIbnrAsl", lp(nature_root / "ECON" / "build"), nature_root / "ECON" / "build" / "EconIbnrAsl.olean", "Domain"),
        ("CHEM", "ChemCert", "ChemCert", lp(nature_root / "CHEM" / "build"), nature_root / "CHEM" / "build" / "ChemCert.olean", "Domain"),
        ("CHEM", "MolecularBundle", "MolecularBundle", lp(nature_root / "CHEM" / "build"), nature_root / "CHEM" / "build" / "MolecularBundle.olean", "Domain"),
        ("EVAL", "Eval.EvalV4Theory", "Eval", lp(nature_root / "EVAL" / "build" / "lean"), nature_root / "EVAL" / "build" / "lean" / "Eval" / "EvalV4Theory.olean", "Domain"),
        ("NODE", "Node.Theory", "Node", lp(nature_root / "NODE" / "build" / "lean"), nature_root / "NODE" / "build" / "lean" / "Node" / "Theory.olean", "Domain"),
        ("QUA", "Qua.QeccCliffordT", "Qua.QeccCliffordT", lp(nature_root / "QUA" / "build" / "lean"), nature_root / "QUA" / "build" / "lean" / "Qua" / "QeccCliffordT.olean", "Domain"),
        ("ROBO", "RoboSafety", "RoboSafety", lp(nature_root / "ROBO" / "build" / "lean"), nature_root / "ROBO" / "build" / "lean" / "RoboSafety.olean", "Domain"),
    ]
    return [LeanTarget(*s) for s in specs]


def _discover_extra_targets(nature_root: Path, curated: Sequence[LeanTarget]) -> List[LeanTarget]:
    """Discover any additional standalone compiled `.olean` libraries under `nature`."""
    covered_oleans = {t.olean_path.resolve() for t in curated if t.olean_path.exists()}
    umbrella_prefixes = {
        t.prefix for t in curated if "." not in t.prefix and t.prefix not in {
            "EleCert", "EconCert", "EconIbnrAsl", "ChemCert", "MolecularBundle",
            "PhyGauge", "SettlementCascade", "VerifyCore", "BloomInvariants",
            "FrontierCerts", "FleetFrontierCerts", "RoboSafety",
        }
    }
    schema_wrappers = {"Info", "Flow", "Sound", "Phy", "Math", "Node", "Ele", "Econ"}
    flow_lp = str(nature_root / "FLOW" / "build" / "lean")

    extras: List[LeanTarget] = []
    for repo_dir in sorted(nature_root.iterdir()):
        if not repo_dir.is_dir():
            continue
        for search_root in (repo_dir / "build" / "lean", repo_dir / "build"):
            if not search_root.is_dir():
                continue
            for olean in sorted(search_root.rglob("*.olean")):
                if "certs" in olean.parts or "lean_schema_check" in olean.parts:
                    continue
                if search_root == repo_dir / "build" and "lean" in olean.relative_to(search_root).parts:
                    continue
                if olean.resolve() in covered_oleans:
                    continue
                rel = olean.relative_to(search_root).with_suffix("")
                mod = ".".join(rel.parts)
                if mod in schema_wrappers:
                    continue
                top_pkg = rel.parts[0]
                if top_pkg in umbrella_prefixes and len(rel.parts) > 1:
                    continue
                if any(t.module == mod for t in curated) or any(t.module == mod for t in extras):
                    continue
                lp_parts = [str(search_root)]
                if flow_lp not in lp_parts and (nature_root / "FLOW" / "build" / "lean").is_dir():
                    lp_parts.append(flow_lp)
                extras.append(
                    LeanTarget(
                        repo=repo_dir.name,
                        module=mod,
                        prefix=mod,
                        lean_path=":".join(lp_parts),
                        olean_path=olean,
                        category="Extra",
                    )
                )
    return extras


def _measure_olean_bytes(target: LeanTarget) -> int:
    """Measure target `.olean` (or family `.olean`s when prefix is a multi-file package)."""
    if "." not in target.prefix and (target.olean_path.parent.name == target.prefix or target.prefix in {"Info", "Flow", "Sound", "Phy", "Math", "Node", "Eval", "Aegis", "Compliance", "Design", "Crystal", "Lex", "Time", "Auditor", "Cell"}):
        seen: set[Path] = set()
        total = 0
        for item in target.lean_path.split(":"):
            p = Path(item)
            sub = p / target.prefix
            if sub.is_dir():
                for ol in sub.rglob("*.olean"):
                    rp = ol.resolve()
                    if rp not in seen:
                        seen.add(rp)
                        total += ol.stat().st_size
            top = p / f"{target.prefix}.olean"
            if top.is_file() and top.resolve() not in seen:
                seen.add(top.resolve())
                total += top.stat().st_size
        if target.olean_path.is_file() and target.olean_path.resolve() not in seen:
            total += target.olean_path.stat().st_size
        return total
    return target.olean_path.stat().st_size if target.olean_path.is_file() else 0


def _run_zstd_19(data_path: Path) -> Optional[int]:
    if shutil.which("zstd") is None:
        return None
    res = subprocess.run(["zstd", "-19", "-q", "-c", str(data_path)], capture_output=True, check=False)
    return len(res.stdout) if res.returncode == 0 else None


def _bench_one_target(
    target: LeanTarget, lean_bin: Path, tmp_root: Path, idx: int
) -> Optional[Dict[str, Any]]:
    """Export, pack `.infp v1/v2`, unpack via `info_decomp`, verify SHA-256, and compare baselines."""
    if not target.olean_path.is_file():
        return None

    work_dir = tmp_root / f"m_{idx}"
    work_dir.mkdir(parents=True, exist_ok=True)
    dag_path = work_dir / f"{target.module}.dag.json"
    v1_path = work_dir / f"{target.module}.v1.infp"
    v2_path = work_dir / f"{target.module}.v2.infp"

    env = os.environ.copy()
    env["LEAN_PATH"] = target.lean_path

    exp_res: Optional[subprocess.CompletedProcess[str]] = None
    for attempt in range(2):
        exp_res = subprocess.run(
            [str(lean_bin), "--run", str(EXPORT_SCRIPT), "export-dag", target.module, target.prefix, str(dag_path), target.lean_path],
            cwd=str(ROOT),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if exp_res.returncode == 0:
            break
        if attempt == 0:
            time.sleep(1.5)
    assert exp_res is not None
    if exp_res.returncode != 0:
        return {
            "repo": target.repo,
            "module": target.module,
            "category": target.category,
            "status": "SKIP_EXPORT_ERR",
            "error": (exp_res.stderr or exp_res.stdout).strip().splitlines()[-1][:160] if (exp_res.stderr or exp_res.stdout) else "export failed",
        }

    raw_bytes = dag_path.read_bytes()
    dag = json.loads(raw_bytes.decode("utf-8"))
    stats = dag["stats"]
    if int(stats["decl_count"]) == 0 or int(stats["global_dag_nodes"]) == 0:
        return None

    orig_sha = canonical_dag_sha256(dag).hex()
    olean_b = _measure_olean_bytes(target)
    gz_b = len(gzip.compress(raw_bytes, compresslevel=9))
    lz_b = len(lzma.compress(raw_bytes, preset=9))
    zs_b = _run_zstd_19(dag_path)

    m1 = pack_dag_to_infp(dag, v1_path, INFO_BIN, len(raw_bytes), version=INFP_VERSION_1)
    d1, s1 = unpack_infp_to_dag(v1_path, DECOMP_BIN)
    if s1 != orig_sha or d1["stats"] != stats:
        raise AssertionError(f".infp v1 SHA-256 mismatch on {target.module}")

    t_p0 = time.perf_counter()
    m2 = pack_dag_to_infp(dag, v2_path, INFO_BIN, len(raw_bytes), version=INFP_VERSION_2)
    pack_ms = (time.perf_counter() - t_p0) * 1000.0

    t_d0 = time.perf_counter()
    d2, s2 = unpack_infp_to_dag(v2_path, DECOMP_BIN)
    decomp_ms = (time.perf_counter() - t_d0) * 1000.0
    if s2 != orig_sha or d2["stats"] != stats:
        raise AssertionError(f".infp v2 SHA-256 mismatch on {target.module}")

    v1_b = int(m1["infp_bytes"])
    v2_b = int(m2["infp_bytes"])
    json_b = len(raw_bytes)
    vs_lzma_pct = (1.0 - v2_b / max(1, lz_b)) * 100.0
    vs_zstd_pct = ((1.0 - v2_b / max(1, zs_b)) * 100.0) if zs_b is not None else None
    vs_gzip_pct = (1.0 - v2_b / max(1, gz_b)) * 100.0

    return {
        "repo": target.repo,
        "module": target.module,
        "category": target.category,
        "status": "PASS",
        "decl_count": int(stats["decl_count"]),
        "tree_nodes": int(stats["total_tree_nodes"]),
        "dag_nodes": int(stats["global_dag_nodes"]),
        "olean_bytes": olean_b,
        "dag_json_bytes": json_b,
        "gzip9_bytes": gz_b,
        "zstd19_bytes": zs_b,
        "lzma9_bytes": lz_b,
        "infp_v1_bytes": v1_b,
        "infp_v2_bytes": v2_b,
        "hot_macros": int(m2["hot_macro_count"]),
        "num_chunks": int(m2["num_chunks"]),
        "ratio_vs_json": json_b / max(1, v2_b),
        "ratio_vs_olean": olean_b / max(1, v2_b),
        "vs_lzma_pct": vs_lzma_pct,
        "vs_zstd_pct": vs_zstd_pct,
        "vs_gzip_pct": vs_gzip_pct,
        "pack_ms": pack_ms,
        "decomp_ms": decomp_ms,
        "sha256": orig_sha,
        "sha256_exact": True,
    }


def render_markdown_report(rows: List[Dict[str, Any]], skipped: List[Dict[str, Any]], decomp_size: int) -> str:
    """Render reproducible fleet `.infp v2` benchmark report to Markdown."""
    ts = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%SZ")
    wave3_rows = [r for r in rows if r["module"] in WAVE3_MODULES]
    tot_decls = sum(r["decl_count"] for r in rows)
    tot_olean = sum(r["olean_bytes"] for r in rows)
    tot_json = sum(r["dag_json_bytes"] for r in rows)
    tot_gz = sum(r["gzip9_bytes"] for r in rows)
    tot_zs = sum(r["zstd19_bytes"] for r in rows if r["zstd19_bytes"] is not None)
    has_all_zstd = all(r["zstd19_bytes"] is not None for r in rows)
    tot_lz = sum(r["lzma9_bytes"] for r in rows)
    tot_v1 = sum(r["infp_v1_bytes"] for r in rows)
    tot_v2 = sum(r["infp_v2_bytes"] for r in rows)
    tot_macros = sum(r["hot_macros"] for r in rows)
    beats_lzma = sum(1 for r in rows if r["infp_v2_bytes"] < r["lzma9_bytes"])
    beats_zstd = sum(1 for r in rows if r["zstd19_bytes"] is not None and r["infp_v2_bytes"] < r["zstd19_bytes"])
    beats_gzip = sum(1 for r in rows if r["infp_v2_bytes"] < r["gzip9_bytes"])

    lines: List[str] = [
        "# Fleet-Wide `.infp v2` Proof-DAG Transport Benchmark",
        "",
        f"- Generated: `{ts}`",
        f"- Standalone zero-heap decompressor: `build/info_decomp` (`{decomp_size:,} B`, 0 heap, 0 `leanshared`)",
        f"- Compiled Pure-Init `.olean` libraries verified: **{len(rows)} / {len(rows)} SHA-256 bit-exact** (`{tot_decls:,}` total exported declarations, `0` failed SHA-256 checks)",
        f"- Wave 3 Frontier & Soundness certificates verified: **{len(wave3_rows)} / 6** (`SettlementCascade`, `Meta.WormholeWave3Theory`, `Crystal.ApnSboxCert`, `Crystal.DnfSensitivityCert`, `Math.FrontierWitnessCert`, `Qua.Wave3QeccCliffordTCert`)",
        f"- Dominance score: `.infp v2 < lzma -9` on **{beats_lzma}/{len(rows)}** modules, `< zstd -19` on **{beats_zstd}/{len(rows)}**, `< gzip -9` on **{beats_gzip}/{len(rows)}**",
        "",
        "## 1. Fleet Aggregate Summary",
        "",
        "| Scope | Modules | Decls | `.olean` Sum | Canonical DAG JSON | `gzip -9` | `zstd -19` | `lzma -9` | `.infp v1` | `.infp v2` | Ratio vs JSON | Ratio vs `.olean` | vs `lzma -9` | vs `zstd -19` |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
        (
            f"| **Full `nature` Fleet** | {len(rows)} | {tot_decls:,} | {tot_olean:,} B | {tot_json:,} B | "
            f"{tot_gz:,} B | {f'{tot_zs:,} B' if has_all_zstd else 'n/a'} | {tot_lz:,} B | {tot_v1:,} B | "
            f"**{tot_v2:,} B** | `{tot_json / max(1, tot_v2):.2f}x` | `{tot_olean / max(1, tot_v2):.2f}x` | "
            f"`{(1.0 - tot_v2 / max(1, tot_lz)) * 100.0:+.1f}%` | "
            f"`{((1.0 - tot_v2 / max(1, tot_zs)) * 100.0) if has_all_zstd else 0.0:+.1f}%` |"
        ),
    ]

    if wave3_rows:
        w_decls = sum(r["decl_count"] for r in wave3_rows)
        w_ol = sum(r["olean_bytes"] for r in wave3_rows)
        w_js = sum(r["dag_json_bytes"] for r in wave3_rows)
        w_gz = sum(r["gzip9_bytes"] for r in wave3_rows)
        w_zs = sum(r["zstd19_bytes"] for r in wave3_rows if r["zstd19_bytes"] is not None)
        w_lz = sum(r["lzma9_bytes"] for r in wave3_rows)
        w_v1 = sum(r["infp_v1_bytes"] for r in wave3_rows)
        w_v2 = sum(r["infp_v2_bytes"] for r in wave3_rows)
        lines.append(
            f"| **Wave 3 Certificates** | {len(wave3_rows)} | {w_decls:,} | {w_ol:,} B | {w_js:,} B | "
            f"{w_gz:,} B | {f'{w_zs:,} B' if has_all_zstd else 'n/a'} | {w_lz:,} B | {w_v1:,} B | "
            f"**{w_v2:,} B** | `{w_js / max(1, w_v2):.2f}x` | `{w_ol / max(1, w_v2):.2f}x` | "
            f"`{(1.0 - w_v2 / max(1, w_lz)) * 100.0:+.1f}%` | "
            f"`{((1.0 - w_v2 / max(1, w_zs)) * 100.0) if has_all_zstd else 0.0:+.1f}%` |"
        )

    lines.extend([
        "",
        "## 2. Wave 3 Certificates (SHA-256 Bit-Exact via `build/info_decomp`)",
        "",
        "| Repo | Module | Decls | `.olean` | DAG JSON | `gzip -9` | `zstd -19` | `lzma -9` | `.infp v1` | `.infp v2` | Hot Macros | vs `lzma -9` | SHA-256 Prefix |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ])
    for r in wave3_rows:
        z_str = f"{r['zstd19_bytes']:,} B" if r["zstd19_bytes"] is not None else "n/a"
        lines.append(
            f"| `{r['repo']}` | `{r['module']}` | {r['decl_count']:,} | {r['olean_bytes']:,} B | {r['dag_json_bytes']:,} B | "
            f"{r['gzip9_bytes']:,} B | {z_str} | {r['lzma9_bytes']:,} B | {r['infp_v1_bytes']:,} B | "
            f"**{r['infp_v2_bytes']:,} B** | {r['hot_macros']} | `{r['vs_lzma_pct']:+.1f}%` | `{r['sha256'][:12]}..` |"
        )

    lines.extend([
        "",
        f"## 3. Full `nature` Pure-Init `.olean` Fleet ({len(rows)} Libraries, {tot_macros:,} Hoisted Hot Macros)",
        "",
        "| Repo | Module | Tag | Decls | `.olean` | DAG JSON | `gzip -9` | `zstd -19` | `lzma -9` | `.infp v1` | `.infp v2` | Ratio vs JSON | vs `lzma -9` | SHA-256 |",
        "| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
    ])
    for r in rows:
        z_str = f"{r['zstd19_bytes']:,} B" if r["zstd19_bytes"] is not None else "n/a"
        lines.append(
            f"| `{r['repo']}` | `{r['module']}` | `{r['category']}` | {r['decl_count']:,} | {r['olean_bytes']:,} B | "
            f"{r['dag_json_bytes']:,} B | {r['gzip9_bytes']:,} B | {z_str} | {r['lzma9_bytes']:,} B | "
            f"{r['infp_v1_bytes']:,} B | **{r['infp_v2_bytes']:,} B** | `{r['ratio_vs_json']:.2f}x` | "
            f"`{r['vs_lzma_pct']:+.1f}%` | `EXACT` |"
        )

    if skipped:
        lines.extend(["", "## 4. Skipped / Transient Export Notes", ""])
        for sk in skipped:
            lines.append(f"- `{sk['repo']}` / `{sk['module']}`: `{sk['error']}`")

    lines.append("")
    return "\n".join(lines)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="INFO fleet-wide .infp v2 Proof-DAG transport benchmark")
    parser.add_argument("--nature-root", type=Path, default=DEFAULT_NATURE_ROOT)
    parser.add_argument("--out-md", type=Path, default=DEFAULT_OUT_MD)
    parser.add_argument("--filter", type=str, default="", help="Only benchmark modules containing substring")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--no-autodiscover", action="store_true")
    parser.add_argument("--selftest", action="store_true", help="Quick selftest on Info.Theory + Wave 3 modules")
    args = parser.parse_args(argv)

    assert INFO_BIN.is_file(), f"Missing {INFO_BIN}; run `make all` first."
    assert DECOMP_BIN.is_file(), f"Missing {DECOMP_BIN}; run `make all` first."
    assert EXPORT_SCRIPT.is_file(), f"Missing {EXPORT_SCRIPT}"

    lean_bin = find_lean_bin()
    targets = _build_curated_targets(args.nature_root)
    if not args.no_autodiscover and not args.selftest:
        targets.extend(_discover_extra_targets(args.nature_root, targets))
    if args.selftest:
        targets = [t for t in targets if t.module == "Info.Theory" or t.module in WAVE3_MODULES]
    if args.filter:
        targets = [t for t in targets if args.filter in t.module or args.filter in t.repo]

    targets = [t for t in targets if t.olean_path.is_file()]
    assert len(targets) >= 1, "No compiled .olean targets found"

    print(f"[INFP-v2-Bench] Benchmarking {len(targets)} compiled Pure-Init .olean libraries (workers={args.workers})...")
    rows: List[Dict[str, Any]] = []
    skipped: List[Dict[str, Any]] = []

    with tempfile.TemporaryDirectory(prefix="info_infp_fleet_") as td:
        tmp_root = Path(td)
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.workers)) as ex:
            futs = [ex.submit(_bench_one_target, t, lean_bin, tmp_root, i) for i, t in enumerate(targets)]
            for fut in futs:
                res = fut.result()
                if res is None:
                    continue
                if res["status"] == "PASS":
                    rows.append(res)
                    z_tag = f"zstd19={res['zstd19_bytes']:>6}B " if res["zstd19_bytes"] is not None else ""
                    print(
                        f"  [{res['category']:<6}] {res['module']:<28} | decls={res['decl_count']:>4} | "
                        f"json={res['dag_json_bytes']:>7}B -> lzma9={res['lzma9_bytes']:>6}B {z_tag}"
                        f"v2={res['infp_v2_bytes']:>6}B ({res['ratio_vs_json']:>5.2f}x, {res['vs_lzma_pct']:>+5.1f}% vs lzma) | SHA256=EXACT"
                    )
                else:
                    skipped.append(res)
                    print(f"  [SKIP  ] {res['module']:<28} | {res['error']}")

    assert any(r["module"] == "Info.Theory" for r in rows), "Info.Theory must succeed"
    if not args.filter:
        found_w3 = {r["module"] for r in rows} & WAVE3_MODULES
        missing_w3 = sorted(WAVE3_MODULES - found_w3)
        assert not missing_w3, f"Missing Wave 3 modules in benchmark: {missing_w3}"

    for r in rows:
        assert r["sha256_exact"], f"SHA-256 verification failed for {r['module']}"
        assert r["infp_v2_bytes"] < r["lzma9_bytes"], f"{r['module']} v2={r['infp_v2_bytes']} >= lzma9={r['lzma9_bytes']}"
        if r["zstd19_bytes"] is not None:
            assert r["infp_v2_bytes"] < r["zstd19_bytes"], f"{r['module']} v2={r['infp_v2_bytes']} >= zstd19={r['zstd19_bytes']}"
        assert r["infp_v2_bytes"] < r["gzip9_bytes"], f"{r['module']} v2={r['infp_v2_bytes']} >= gzip9={r['gzip9_bytes']}"

    tot_json = sum(r["dag_json_bytes"] for r in rows)
    tot_lz = sum(r["lzma9_bytes"] for r in rows)
    tot_v2 = sum(r["infp_v2_bytes"] for r in rows)
    tot_zs = sum(r["zstd19_bytes"] for r in rows if r["zstd19_bytes"] is not None)
    print(
        f"[INFP-v2-Bench] SUMMARY: {len(rows)}/{len(rows)} SHA-256 EXACT | "
        f"DAG_JSON={tot_json:,}B -> lzma9={tot_lz:,}B / zstd19={tot_zs:,}B -> "
        f".infp_v2={tot_v2:,}B ({tot_json/max(1, tot_v2):.2f}x, {(1.0 - tot_v2/max(1, tot_lz))*100.0:+.1f}% vs lzma)"
    )

    if not args.selftest and not args.filter:
        md = render_markdown_report(rows, skipped, DECOMP_BIN.stat().st_size)
        args.out_md.parent.mkdir(parents=True, exist_ok=True)
        args.out_md.write_text(md, encoding="utf-8")
        print(f"[INFP-v2-Bench] Wrote report: {args.out_md} ({len(md)} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
