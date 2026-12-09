#!/usr/bin/env python3
"""Unit tests for Exact Rational Quantum Shor-Laflamme Delsarte LP & Lean Witness Parity."""

from __future__ import annotations

import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from experiments.quantum_delsarte_lp import (  # noqa: E402
    find_exact_dual_polynomial,
    find_kmax,
    krawtchouk4,
    solve_lp_max,
    verify_feasible_exact,
)


class TestQuantumBoundsDelsarte(unittest.TestCase):
    """Verify exact Fraction Simplex strong duality, Krawtchouk identities, and QUA landmarks."""

    def test_krawtchouk4_zero_and_5_1_3_macwilliams(self) -> None:
        for n in range(4, 15):
            for j in range(n + 1):
                self.assertEqual(krawtchouk4(n, 0, j), 1)
        # [[5,1,3]] stabilizer weight enumerator A = [1, 0, 0, 0, 15, 0]
        A = [1, 0, 0, 0, 15, 0]
        B = [Fraction(2 * sum(krawtchouk4(5, i, j) * A[j] for j in range(6)), 32) for i in range(6)]
        self.assertEqual(B, [Fraction(1), Fraction(0), Fraction(0), Fraction(30), Fraction(15), Fraction(18)])

    def test_simplex_strong_duality_and_infeasibility_farkas(self) -> None:
        c = [Fraction(3), Fraction(2)]
        A_ub = [[Fraction(1), Fraction(1)], [Fraction(2), Fraction(1)]]
        b_ub = [Fraction(4), Fraction(5)]
        st, val, x, _yeq, _yub = solve_lp_max(c, [], [], A_ub, b_ub, verify_duality=True)
        self.assertEqual(st, "OPTIMAL")
        self.assertEqual(val, Fraction(9))
        self.assertEqual(x, [Fraction(1), Fraction(3)])

        # Infeasible LP
        st_inf, _, _, _, _ = solve_lp_max(
            [Fraction(1)],
            [[Fraction(1)]],
            [Fraction(2)],
            [[Fraction(1)]],
            [Fraction(1)],
            verify_duality=True,
        )
        self.assertEqual(st_inf, "INFEASIBLE")

    def test_lean_dual_witnesses_and_landmarks(self) -> None:
        # [[4,1,3]] impossibility: K* = 1 < 2, pure infeasible
        self.assertEqual(find_kmax(4, 3, pure=False, shadow=True), Fraction(1))
        self.assertIsNone(find_kmax(4, 3, pure=True, shadow=True))
        self.assertFalse(verify_feasible_exact(4, 3, Fraction(2), pure=False, shadow=False))

        # [[5,1,3]] optimality: K* = 2
        self.assertEqual(find_kmax(5, 3, pure=False, shadow=True), Fraction(2))
        f53, g53, P53 = find_exact_dual_polynomial(5, 3, Fraction(2), pure=False, shadow=False)
        self.assertEqual(Fraction(32) * f53[0] / P53[0], Fraction(2))
        self.assertEqual(g53, [Fraction(0)] * 6)

        # ((5,6,2)) CWS optimality: no-shadow gives 8, Rains shadow gives 6
        self.assertEqual(find_kmax(5, 2, pure=False, shadow=False), Fraction(8))
        self.assertEqual(find_kmax(5, 2, pure=False, shadow=True), Fraction(6))
        f52, g52, P52 = find_exact_dual_polynomial(5, 2, Fraction(6), pure=False, shadow=True)
        self.assertEqual(Fraction(32) * f52[0] / P52[0], Fraction(6))
        self.assertTrue(any(v > 0 for v in g52))

        # Distance-3 & distance-5 landmarks
        self.assertEqual(find_kmax(7, 3, pure=False, shadow=True), Fraction(10, 3))
        self.assertEqual(find_kmax(8, 3, pure=False, shadow=True), Fraction(64, 7))
        self.assertEqual(find_kmax(9, 3, pure=False, shadow=True), Fraction(40, 3))
        self.assertEqual(find_kmax(10, 3, pure=False, shadow=True), Fraction(24))
        self.assertEqual(find_kmax(11, 5, pure=False, shadow=True), Fraction(2))
        self.assertEqual(find_kmax(14, 5, pure=False, shadow=True), Fraction(701, 65))


if __name__ == "__main__":
    unittest.main()
