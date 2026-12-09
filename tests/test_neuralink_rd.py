#!/usr/bin/env python3
"""Unit and schema tests for INFO Real Neuralink 20 kHz Compression & C17 Codec Study."""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

INFO_ROOT = Path(__file__).resolve().parents[1]
PKG_DIR = INFO_ROOT / "benchmarks" / "neuralink_compression"
if str(PKG_DIR) not in sys.path:
    sys.path.insert(0, str(PKG_DIR))

from run_neuralink_rd import (  # noqa: E402
    SCHEMA_VERSION,
    _default_bench_codec,
    _default_info_bin,
    _default_out_json,
    assert_finite,
    empirical_entropy_bits,
    run_selftest,
)
import numpy as np


class TestNeuralinkRD(unittest.TestCase):
    def test_shannon_entropy_sanity(self) -> None:
        unif = np.tile(np.arange(16, dtype=np.int16), 64)
        self.assertAlmostEqual(empirical_entropy_bits(unif), 4.0, places=9)
        const = np.zeros(256, dtype=np.int16)
        self.assertAlmostEqual(empirical_entropy_bits(const), 0.0, places=9)

    def test_selftest_with_c17_and_info_ring0(self) -> None:
        res = run_selftest(bench_bin=_default_bench_codec(), info_bin=_default_info_bin())
        self.assertEqual(res["selftest"], "PASS")
        self.assertGreaterEqual(res["rd_96_recall"], 0.90)

    def test_results_schema_and_no_raw_binaries_in_repo(self) -> None:
        raw_hits = [p for p in INFO_ROOT.rglob("rec_*.npy")] + [p for p in INFO_ROOT.rglob("*.edf")]
        self.assertEqual(raw_hits, [], f"Forbidden raw datasets in INFO repo: {raw_hits}")
        out_p = _default_out_json()
        if not out_p.exists():
            return
        data = json.loads(out_p.read_text(encoding="utf-8"))
        assert_finite(data)
        self.assertEqual(data["schema_version"], SCHEMA_VERSION)
        self.assertEqual(data["n_recordings"], 20)
        self.assertEqual(data["total_samples"], 2000000)
        self.assertGreater(len(data["rd_frontier"]), 0)


if __name__ == "__main__":
    unittest.main()
