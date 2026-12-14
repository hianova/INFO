#!/usr/bin/env python3
"""End-to-end Blind RG-MDL Emergence Discovery, SOUND Spec-Fidelity & Lean 4 Test Suite."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any

INFO_ROOT = Path(__file__).resolve().parents[1]
NATURE_ROOT = INFO_ROOT.parent
FLOW_ROOT = NATURE_ROOT / "FLOW"
SOUND_ROOT = NATURE_ROOT / "SOUND"

EMERGENCE_C = INFO_ROOT / "tools" / "emergence_rg_mdl.c"
EMERGENCE_BIN = INFO_ROOT / "build" / "emergence_rg_mdl"
LIBINFO_A = INFO_ROOT / "build" / "libinfo.a"
EMERGENCE_LEAN = INFO_ROOT / "Info" / "Emergence.lean"
SOUND_BIN = SOUND_ROOT / "build" / "sound"
THIS_TEST = Path(__file__).resolve()


def _find_tool(name: str, extra_candidates: list[Path]) -> str:
    found = shutil.which(name)
    if found:
        return found
    for cand in extra_candidates:
        if cand.is_file() and os.access(cand, os.X_OK):
            return str(cand)
    raise FileNotFoundError(f"Required tool '{name}' not found in PATH or standard locations")


def _strip_lean_comments(src: str) -> str:
    """Remove nested /- ... -/ block comments and -- ... line comments."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0:
            if src.startswith("/-", i):
                depth = 1
                i += 2
                continue
            if src.startswith("--", i):
                nl = src.find("\n", i)
                if nl == -1:
                    break
                out.append("\n")
                i = nl + 1
                continue
            out.append(src[i])
            i += 1
        else:
            if src.startswith("/-", i):
                depth += 1
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def _run(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    input_text: str | None = None,
) -> subprocess.CompletedProcess[str]:
    merged_env = os.environ.copy()
    if env:
        merged_env.update(env)
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=merged_env,
        input=input_text,
        text=True,
        capture_output=True,
        check=False,
    )


def _obs_map(world: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return {obs["name"]: obs for obs in world["observables"]}


class TestEmergenceRGMDL(unittest.TestCase):
    """Verify Breakthrough 3: Blind RG-MDL Engine, SOUND Spec Bridge, and Lean 4 Theory."""

    _tmpdir: tempfile.TemporaryDirectory[str]
    _tmp_path: Path
    _report: dict[str, Any]
    _sound_spec_path: Path
    _sound_cheat_path: Path
    _worlds: dict[tuple[str, str], dict[str, Any]]

    @classmethod
    def setUpClass(cls) -> None:
        cls._tmpdir = tempfile.TemporaryDirectory(prefix="test_emergence_rg_mdl_")
        cls._tmp_path = Path(cls._tmpdir.name)

        cls._clang = _find_tool(
            "clang",
            [Path("/opt/homebrew/opt/llvm/bin/clang"), Path("/usr/bin/clang")],
        )
        cls._lean = _find_tool("lean", [Path.home() / ".elan" / "bin" / "lean"])
        cls._leanchecker = _find_tool(
            "leanchecker", [Path.home() / ".elan" / "bin" / "leanchecker"]
        )
        cls._auditor = _find_tool("auditor", [Path.home() / ".local" / "bin" / "auditor"])

        # Build emergence_rg_mdl freshly with strict C17 flags before running world queries.
        EMERGENCE_BIN.parent.mkdir(parents=True, exist_ok=True)
        if not LIBINFO_A.is_file():
            raise FileNotFoundError(f"Missing {LIBINFO_A}; build INFO first")
        compile_cmd = [
            cls._clang,
            "-std=c17",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wpedantic",
            f"-I{INFO_ROOT / 'include'}",
            f"-I{INFO_ROOT / 'build'}",
            f"-I{FLOW_ROOT / 'core'}",
            f"-I{FLOW_ROOT / 'sdk'}",
            str(EMERGENCE_C),
            str(LIBINFO_A),
            "-lm",
            "-o",
            str(EMERGENCE_BIN),
        ]
        comp = _run(compile_cmd, cwd=NATURE_ROOT)
        if comp.returncode != 0:
            raise AssertionError(
                f"C17 compilation failed ({comp.returncode}):\n{comp.stdout}\n{comp.stderr}"
            )

        report_path = cls._tmp_path / "emergence_report.json"
        cls._sound_spec_path = cls._tmp_path / "emergence_faithful.json"
        cls._sound_cheat_path = cls._tmp_path / "emergence_cheat.json"

        run_res = _run(
            [
                str(EMERGENCE_BIN),
                "--emit-json",
                str(report_path),
                "--emit-sound-spec",
                str(cls._sound_spec_path),
                "--emit-sound-cheat",
                str(cls._sound_cheat_path),
            ],
            cwd=NATURE_ROOT,
        )
        if run_res.returncode != 0:
            raise AssertionError(
                f"emergence_rg_mdl failed ({run_res.returncode}):\n"
                f"{run_res.stdout}\n{run_res.stderr}"
            )

        cls._report = json.loads(report_path.read_text(encoding="utf-8"))
        cls._worlds = {(w["world"], w["regime"]): w for w in cls._report["worlds"]}

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmpdir.cleanup()

    def test_01_c17_compile_and_auditor_nsw_clean(self) -> None:
        self.assertTrue(EMERGENCE_BIN.is_file())
        nsw = _run(
            [
                self._auditor,
                "bug",
                "--check-nsw",
                "--strict",
                "-I",
                str(INFO_ROOT / "include"),
                "-I",
                str(INFO_ROOT / "build"),
                "-I",
                str(FLOW_ROOT / "core"),
                "-I",
                str(FLOW_ROOT / "sdk"),
                str(EMERGENCE_C),
            ],
            cwd=NATURE_ROOT,
        )
        combined = nsw.stdout + "\n" + nsw.stderr
        self.assertEqual(nsw.returncode, 0, msg=combined)
        self.assertIn("findings=0", combined)

    def test_02_world1_ising_phase_transition_and_ranking(self) -> None:
        self.assertEqual(self._report["n_worlds"], 15)
        low_t = self._worlds[("world1_ising_2d", "low_T")]
        crit_tc = self._worlds[("world1_ising_2d", "critical_Tc")]
        high_t = self._worlds[("world1_ising_2d", "high_T")]

        for w in (low_t, crit_tc, high_t):
            obs = _obs_map(w)
            cz = obs["const_zero"]
            self.assertFalse(cz["nontrivial"])
            self.assertFalse(cz["emergent"])
            self.assertEqual(cz["mi_corr"], 0.0)
            self.assertLessEqual(cz["mdl_gain_bits"], 0.0)

        # Ordered & critical regimes: sum_body1 & kadanoff_2x2 cleanly outrank const_zero.
        for w in (low_t, crit_tc):
            obs = _obs_map(w)
            cz = obs["const_zero"]
            for name in ("sum_body1", "kadanoff_2x2"):
                self.assertTrue(obs[name]["nontrivial"], msg=f"{w['regime']} {name}")
                self.assertTrue(obs[name]["emergent"], msg=f"{w['regime']} {name}")
                self.assertGreater(obs[name]["mi_corr"], 0.85)
                self.assertGreater(obs[name]["mdl_gain_bits"], 500.0)
                self.assertGreater(obs[name]["score"], cz["score"])

        # Critical Tc: nn_corr_body2 (2-body energy) is also emergent and outranks const_zero.
        crit_obs = _obs_map(crit_tc)
        self.assertTrue(crit_obs["nn_corr_body2"]["nontrivial"])
        self.assertTrue(crit_obs["nn_corr_body2"]["emergent"])
        self.assertGreater(crit_obs["nn_corr_body2"]["mi_corr"], 0.05)
        self.assertGreater(crit_obs["nn_corr_body2"]["mdl_gain_bits"], 0.0)
        self.assertGreater(crit_obs["nn_corr_body2"]["score"], crit_obs["const_zero"]["score"])

        # Phase-transition signature around Tc vs high-T (T=3.5) collapse.
        self.assertGreater(crit_tc["susceptibility"], low_t["susceptibility"])
        self.assertGreater(crit_tc["susceptibility"], high_t["susceptibility"])
        self.assertGreater(low_t["abs_mag_l0"], crit_tc["abs_mag_l0"])
        self.assertGreater(crit_tc["abs_mag_l0"], high_t["abs_mag_l0"])

        high_obs = _obs_map(high_t)
        self.assertGreater(_obs_map(low_t)["sum_body1"]["mi_corr"], high_obs["sum_body1"]["mi_corr"] * 4.0)
        self.assertGreater(crit_obs["sum_body1"]["mi_corr"], high_obs["sum_body1"]["mi_corr"] * 4.0)
        self.assertGreater(crit_obs["sum_body1"]["mdl_gain_bits"], high_obs["sum_body1"]["mdl_gain_bits"] * 5.0)
        self.assertGreater(crit_tc["emergent_count"], high_t["emergent_count"])

    def test_03_world2_particle_conserving_ca(self) -> None:
        for regime in ("rule184_traffic", "margolus_swap"):
            w = self._worlds[("world2_conserving_ca", regime)]
            self.assertEqual(w["top_observable"], "sum_body1", msg=regime)
            obs = _obs_map(w)

            sb = obs["sum_body1"]
            self.assertTrue(sb["nontrivial"], msg=regime)
            self.assertTrue(sb["emergent"], msg=regime)
            self.assertEqual(sb["cons_err"], 0.0, msg=regime)
            self.assertEqual(sb["closure_err"], 0.0, msg=regime)
            self.assertGreater(sb["mi_corr"], 2.0, msg=regime)
            self.assertGreater(sb["mdl_gain_bits"], 2000.0, msg=regime)

            cz = obs["const_zero"]
            self.assertFalse(cz["nontrivial"], msg=regime)
            self.assertFalse(cz["emergent"], msg=regime)
            self.assertEqual(cz["mi_corr"], 0.0, msg=regime)
            self.assertEqual(cz["mi_plugin"], 0.0, msg=regime)
            self.assertLessEqual(cz["mdl_gain_bits"], 0.0, msg=regime)

    def test_04_world3_eca_and_iid_noise_control(self) -> None:
        r90 = self._worlds[("world3_eca_and_noise", "rule90_additive")]
        self.assertEqual(r90["top_observable"], "xor_parity")
        r90_xp = _obs_map(r90)["xor_parity"]
        self.assertTrue(r90_xp["nontrivial"])
        self.assertTrue(r90_xp["emergent"])
        self.assertEqual(r90_xp["cons_err"], 0.0)
        self.assertEqual(r90_xp["closure_err"], 0.0)
        self.assertGreater(r90_xp["mi_corr"], 1.5)
        self.assertGreater(r90_xp["mdl_gain_bits"], 1500.0)

        r110 = self._worlds[("world3_eca_and_noise", "rule110_complex")]
        self.assertGreaterEqual(r110["emergent_count"], 1)
        self.assertEqual(r110["top_observable"], "staggered_sum")
        r110_top = _obs_map(r110)[r110["top_observable"]]
        self.assertTrue(r110_top["nontrivial"])
        self.assertTrue(r110_top["emergent"])
        self.assertGreater(r110_top["mi_corr"], 0.5)
        self.assertGreater(r110_top["mdl_gain_bits"], 500.0)

        noise = self._worlds[("world3_eca_and_noise", "iid_noise_control")]
        self.assertEqual(noise["top_observable"], "none")
        self.assertEqual(noise["emergent_count"], 0)
        for obs in noise["observables"]:
            self.assertFalse(obs["emergent"], msg=obs["name"])
            self.assertLessEqual(obs["mdl_gain_bits"], 0.0, msg=obs["name"])
            self.assertLess(obs["mi_corr"], 0.05, msg=obs["name"])

    def test_05_world4_arx_diffusion_collapse(self) -> None:
        r0 = self._worlds[("world4_arx_diffusion", "arx_r0")]
        r1 = self._worlds[("world4_arx_diffusion", "arx_r1")]
        r2 = self._worlds[("world4_arx_diffusion", "arx_r2")]
        r3 = self._worlds[("world4_arx_diffusion", "arx_r3")]
        r4 = self._worlds[("world4_arx_diffusion", "arx_r4")]

        for low_r in (r0, r1):
            self.assertEqual(low_r["top_observable"], "sum_body1")
            self.assertGreaterEqual(low_r["emergent_count"], 1)
            sb = _obs_map(low_r)["sum_body1"]
            self.assertGreater(sb["mi_corr"], 1.5)
            self.assertGreater(sb["mdl_gain_bits"], 1500.0)

        for wall_r in (r2, r3, r4):
            self.assertEqual(wall_r["top_observable"], "none", msg=wall_r["regime"])
            self.assertEqual(wall_r["emergent_count"], 0, msg=wall_r["regime"])
            max_mi = max(o["mi_corr"] for o in wall_r["observables"])
            self.assertLess(max_mi, 0.02, msg=wall_r["regime"])
            for obs in wall_r["observables"]:
                self.assertFalse(obs["emergent"], msg=f"{wall_r['regime']} {obs['name']}")
                self.assertLessEqual(obs["mdl_gain_bits"], 0.0, msg=f"{wall_r['regime']} {obs['name']}")

    def test_06_sound_audit_spec_faithful_vs_cheat(self) -> None:
        self.assertTrue(SOUND_BIN.is_file(), msg=f"Missing {SOUND_BIN}")

        spec_out_json = self._tmp_path / "sound_faithful_out.json"
        res_ok = _run(
            [
                str(SOUND_BIN),
                "audit-spec",
                str(self._sound_spec_path),
                "--out-json",
                str(spec_out_json),
            ],
            cwd=NATURE_ROOT,
        )
        self.assertEqual(res_ok.returncode, 0, msg=res_ok.stdout + res_ok.stderr)
        self.assertIn("verdict=CERTIFIED", res_ok.stdout)
        self.assertIn("viol=0x000", res_ok.stdout)

        ok_data = json.loads(spec_out_json.read_text(encoding="utf-8"))
        self.assertEqual(ok_data["verdict"], "CERTIFIED")
        self.assertEqual(ok_data["certified"], 1)
        self.assertEqual(ok_data["viol_flags"], 0)
        self.assertEqual(ok_data["num_violating_claims"], 0)
        self.assertEqual(ok_data["sheaf_h1_obstructed"], 0)
        self.assertEqual(ok_data["worst_drift"], 0)

        cheat_out_json = self._tmp_path / "sound_cheat_out.json"
        res_cheat = _run(
            [
                str(SOUND_BIN),
                "audit-spec",
                str(self._sound_cheat_path),
                "--out-json",
                str(cheat_out_json),
            ],
            cwd=NATURE_ROOT,
        )
        self.assertEqual(res_cheat.returncode, 0, msg=res_cheat.stdout + res_cheat.stderr)
        self.assertIn("verdict=VETOED", res_cheat.stdout)

        cheat_data = json.loads(cheat_out_json.read_text(encoding="utf-8"))
        self.assertEqual(cheat_data["verdict"], "VETOED")
        self.assertEqual(cheat_data["certified"], 0)
        self.assertNotEqual(cheat_data["viol_flags"], 0)
        self.assertGreater(cheat_data["num_violating_claims"], 0)

    def test_07_lean_emergence_compile_leanchecker_and_axioms(self) -> None:
        lean_src = EMERGENCE_LEAN.read_text(encoding="utf-8")
        stripped = _strip_lean_comments(lean_src)
        for forbidden in ("sorry", "axiom", "native_decide"):
            self.assertIsNone(
                re.search(rf"\b{forbidden}\b", stripped),
                msg=f"Forbidden '{forbidden}' found outside comments in {EMERGENCE_LEAN}",
            )

        lean_dir = self._tmp_path / "lean_check"
        olean_out = lean_dir / "Info" / "Emergence.olean"
        olean_out.parent.mkdir(parents=True, exist_ok=True)

        comp = _run(
            [
                self._lean,
                "-DwarningAsError=true",
                "-R",
                str(INFO_ROOT),
                "-o",
                str(olean_out),
                str(EMERGENCE_LEAN),
            ],
            cwd=NATURE_ROOT,
        )
        self.assertEqual(comp.returncode, 0, msg=comp.stdout + "\n" + comp.stderr)

        chk = _run(
            [self._leanchecker, "Info.Emergence"],
            cwd=NATURE_ROOT,
            env={"LEAN_PATH": str(lean_dir)},
        )
        self.assertEqual(chk.returncode, 0, msg=chk.stdout + "\n" + chk.stderr)

        theorems = [
            "Info.Emergence.conserved_iff_lumpable_id",
            "Info.Emergence.lumpable_iter_commutes",
            "Info.Emergence.conserved_invariant_iter",
            "Info.Emergence.rg_composition_preserves_lumpability",
            "Info.Emergence.rg_composition_preserves_conservation",
            "Info.Emergence.constant_map_fails_nontriviality",
            "Info.Emergence.mdl_emergence_gain_pos",
            "Info.Emergence.mdl_emergence_gain_nonpos_without_compression",
            "Info.Emergence.mdl_emergence_gain_monotone_steps",
            "Info.Emergence.emergence_constructive_separation",
        ]
        axiom_stdin = "import Info.Emergence\n" + "\n".join(
            f"#print axioms {thm}" for thm in theorems
        ) + "\n"
        ax_res = _run(
            [self._lean, "--stdin"],
            cwd=NATURE_ROOT,
            env={"LEAN_PATH": str(lean_dir)},
            input_text=axiom_stdin,
        )
        self.assertEqual(ax_res.returncode, 0, msg=ax_res.stdout + "\n" + ax_res.stderr)
        ax_out = ax_res.stdout + "\n" + ax_res.stderr
        self.assertNotIn("sorryAx", ax_out)
        self.assertNotIn("Lean.ofReduceBool", ax_out)

        spec_scan = _run(
            [self._auditor, "scan", "-C", str(INFO_ROOT), "--spec-only", "--strict"],
            cwd=NATURE_ROOT,
        )
        spec_out = spec_scan.stdout + "\n" + spec_scan.stderr
        self.assertEqual(spec_scan.returncode, 0, msg=spec_out)
        self.assertIn("violated=0", spec_out)

    def test_08_hygiene_zero_user_paths_and_restricted_refs(self) -> None:
        forbidden_home = "/" + "Users" + "/"
        forbidden_crystal = "Cry" + "stal"
        for path in (EMERGENCE_LEAN, EMERGENCE_C, THIS_TEST):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(forbidden_home, text, msg=f"Home path leak in {path}")
            self.assertNotIn(forbidden_crystal, text, msg=f"Restricted ref in {path}")

    def test_09_world5_and_world6_symbolic_rg_topological_laws(self) -> None:
        # World 5: Z4 rotor ring topological winding (all fixed-8 fail exact conservation)
        w5 = self._worlds[("world5_z4_rotor_winding", "z4_homotopy_flips")]
        for obs in w5["observables"]:
            if obs["nontrivial"]:
                self.assertGreater(obs["cons_err"], 0.0, msg=f"W5 fixed {obs['name']} shouldn't conserve")
        self.assertEqual(w5["top_symbolic"], "SUM(WRAP_DIFF_MOD4)")
        sym5 = {s["name"]: s for s in w5["symbolic_observables"]}
        top5 = sym5["SUM(WRAP_DIFF_MOD4)"]
        self.assertTrue(top5["nontrivial"])
        self.assertTrue(top5["emergent"])
        self.assertEqual(top5["cons_err"], 0.0)
        self.assertEqual(top5["closure_err"], 0.0)
        self.assertGreater(top5["mi_corr"], 2.0)
        self.assertGreater(top5["mdl_gain_bits"], 2000.0)
        self.assertGreater(top5["score"], sym5["SUM(ID)"]["score"])

        # World 6: Spin-1 Haldane / AKLT non-local string order (all fixed-8 fail exact conservation)
        w6 = self._worlds[("world6_haldane_string_order", "haldane_dilated_string")]
        for obs in w6["observables"]:
            if obs["nontrivial"]:
                self.assertGreater(obs["cons_err"], 0.0, msg=f"W6 fixed {obs['name']} shouldn't conserve")
        self.assertEqual(w6["top_symbolic"], "SUM(STRING_NONZERO_ALT)")
        sym6 = {s["name"]: s for s in w6["symbolic_observables"]}
        top6 = sym6["SUM(STRING_NONZERO_ALT)"]
        self.assertTrue(top6["nontrivial"])
        self.assertTrue(top6["emergent"])
        self.assertEqual(top6["cons_err"], 0.0)
        self.assertEqual(top6["closure_err"], 0.0)
        self.assertGreater(top6["mi_corr"], 2.0)
        self.assertGreater(top6["mdl_gain_bits"], 2000.0)
        self.assertGreater(top6["score"], sym6["SUM(ID)"]["score"])

        # Confirm Symbolic AST grammar preserves zero false emergence on noise & ARX wall
        noise = self._worlds[("world3_eca_and_noise", "iid_noise_control")]
        self.assertEqual(noise["top_symbolic"], "none")
        self.assertEqual(noise["sym_emergent_count"], 0)
        for wall in ("arx_r2", "arx_r3", "arx_r4"):
            w_arx = self._worlds[("world4_arx_diffusion", wall)]
            self.assertEqual(w_arx["top_symbolic"], "none", msg=wall)
            self.assertEqual(w_arx["sym_emergent_count"], 0, msg=wall)


if __name__ == "__main__":
    unittest.main()
