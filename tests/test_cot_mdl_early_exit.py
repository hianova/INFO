#!/usr/bin/env python3
"""Unit and artifact validation tests for CoT MDL Compression & Early-Exit Benchmark."""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from benchmarks.cot_mdl_early_exit.run_cot_mdl import (  # noqa: E402
    DEFAULT_INFO_BIN,
    DEFAULT_OUT_JSON,
    DEFAULT_REPORT_MD,
    MODELS,
    assert_finite_json,
    run_selftest,
)


class TestCotMdlEarlyExit(unittest.TestCase):
    """Verify zero-GPU selftest, Ring-0 fields, zero NaN/Inf, and generated artifacts."""

    def test_selftest_zero_gpu(self) -> None:
        rc = run_selftest(info_bin=DEFAULT_INFO_BIN)
        self.assertEqual(rc, 0)

    def test_results_json_valid_and_finite(self) -> None:
        self.assertTrue(
            DEFAULT_OUT_JSON.is_file(),
            f"Missing benchmark JSON artifact: {DEFAULT_OUT_JSON}",
        )
        payload = json.loads(DEFAULT_OUT_JSON.read_text(encoding="utf-8"))
        assert_finite_json(payload)

        meta = payload["meta"]
        self.assertEqual(meta["n_items"], 30)
        self.assertEqual(meta["n_perm"], 2000)
        self.assertEqual(meta["seed"], 20261209)
        self.assertEqual(meta["device"], "mps")
        self.assertEqual(meta["models"], MODELS)

        required_mdl_keys = {
            "cot_orig_bytes",
            "cot_bpb",
            "cot_bits_q12",
            "cot_alg_hits",
            "cot_match_hits",
            "q_bpb",
            "qcot_bpb",
            "ncd_q_ans_vitanyi",
            "ncd_qcot_ans_vitanyi",
            "q_to_ans_cond_bits",
            "qcot_to_ans_cond_bits",
            "info_ans_mdl_delta_bits",
            "causal_mdl_q_ans_dir",
            "causal_mdl_qcot_ans_dir",
            "causal_mdl_delta_bytes",
            "post_final_fluff_token_frac",
            "low_density_step_frac",
            "fluff_token_frac",
            "steps",
        }

        for model_id in MODELS:
            self.assertIn(model_id, payload["models"])
            mdata = payload["models"][model_id]
            items = mdata["items"]
            self.assertEqual(len(items), 30)

            cats = {}
            for rec in items:
                cats[rec["category"]] = cats.get(rec["category"], 0) + 1
                mdl = rec["mdl"]
                self.assertTrue(required_mdl_keys.issubset(mdl.keys()))
                self.assertGreater(len(mdl["steps"]), 0)
                for st in mdl["steps"]:
                    self.assertIn("marginal_bpb", st)
                    self.assertIn("cond_info_bpb", st)
                    self.assertIn("adj_info_ncd", st)
                    self.assertIn("adj_lzma_ncd", st)
                for r2_key in ("r2_conservative", "r2_aggressive"):
                    r2 = rec[r2_key]
                    self.assertGreaterEqual(r2["total_tokens"], 0)
                    self.assertLessEqual(r2["readout_tokens"], 16)
            self.assertEqual(cats, {"arithmetic": 10, "logic": 10, "constraint": 10})

            for reg_name in ("R0_Direct", "R1_FullCoT", "R2_Conservative", "R2_Aggressive"):
                reg = mdata["regimes"][reg_name]
                self.assertEqual(reg["n"], 30)
                self.assertGreaterEqual(reg["accuracy"], 0.0)
                self.assertLessEqual(reg["accuracy"], 1.0)
                self.assertGreater(reg["mean_tokens"], 0.0)
                self.assertEqual(len(reg["accuracy_ci95"]), 2)

            for test_name, tval in mdata["statistical_tests"].items():
                self.assertEqual(tval["n"], 30, msg=test_name)
                self.assertGreater(tval["p_value"], 0.0, msg=test_name)
                self.assertLessEqual(tval["p_value"], 1.0, msg=test_name)

    def test_report_and_path_hygiene(self) -> None:
        self.assertTrue(DEFAULT_REPORT_MD.is_file(), f"Missing report: {DEFAULT_REPORT_MD}")
        report_txt = DEFAULT_REPORT_MD.read_text(encoding="utf-8")
        self.assertGreater(len(report_txt), 400)

        forbidden = "kuang" + "talin"
        owned = [
            ROOT / "benchmarks" / "cot_mdl_early_exit" / "__init__.py",
            ROOT / "benchmarks" / "cot_mdl_early_exit" / "run_cot_mdl.py",
            DEFAULT_OUT_JSON,
            DEFAULT_REPORT_MD,
            Path(__file__).resolve(),
        ]
        for fp in owned:
            content = fp.read_text(encoding="utf-8").lower()
            self.assertNotIn(forbidden, content, f"Forbidden string found in {fp}")


if __name__ == "__main__":
    unittest.main()
