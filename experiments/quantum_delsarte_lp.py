#!/usr/bin/env python3
"""
Exact Rational Quantum Shor-Laflamme Delsarte LP Atlas (Zero Floats)
====================================================================
Implements Phase-I / Phase-II Simplex with Bland's anti-cycling rule entirely
in exact Python `fractions.Fraction` arithmetic (zero floating-point operations).

Computes exact rational Quantum Delsarte LP upper bounds on code dimension `K`:
  - General Shor-Laflamme + Rains Shadow LP (`n = 4..14, d = 2..5`)
  - Pure (non-degenerate, `A_1 = ... = A_{d-1} = 0`) + Rains Shadow LP
  - General Shor-Laflamme LP without Shadow (for comparison)
Verifies primal feasibility, dual feasibility, strong duality (`primal == dual`),
exact dual polynomial certificates `(f, g)`, and cross-checks QUA code landmarks.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Tuple


def krawtchouk4(n: int, i: int, j: int) -> int:
    """Exact integer quaternary Krawtchouk polynomial K_i^{(4)}(j; n)."""
    total = 0
    for r in range(i + 1):
        if r <= j and (i - r) <= (n - j):
            term = (3 ** (i - r)) * math.comb(j, r) * math.comb(n - j, i - r)
            total += -term if (r & 1) else term
    return total


def fmt_frac_dec(q: Fraction, digits: int = 4) -> str:
    """Format an exact Fraction to fixed decimal string using integer division only."""
    sign = "-" if q < 0 else ""
    aq = abs(q)
    scale = 10 ** digits
    scaled = (aq.numerator * scale + aq.denominator // 2) // aq.denominator
    whole = scaled // scale
    frac = scaled % scale
    return f"{sign}{whole}.{frac:0{digits}d}"


def verify_primal_dual(
    c: List[Fraction],
    A_eq: List[List[Fraction]],
    b_eq: List[Fraction],
    A_ub: List[List[Fraction]],
    b_ub: List[Fraction],
    x: List[Fraction],
    y_eq: List[Fraction],
    y_ub: List[Fraction],
    opt_val: Fraction,
) -> None:
    """Independently verify primal feasibility, dual feasibility, and strong duality."""
    n = len(c)
    assert len(x) == n
    for j in range(n):
        assert x[j] >= 0, f"Primal variable x[{j}] = {x[j]} < 0"
    for i, row in enumerate(A_eq):
        lhs = sum(row[j] * x[j] for j in range(n))
        assert lhs == b_eq[i], f"Equality {i} failed: {lhs} != {b_eq[i]}"
    for i, row in enumerate(A_ub):
        lhs = sum(row[j] * x[j] for j in range(n))
        assert lhs <= b_ub[i], f"Inequality {i} failed: {lhs} > {b_ub[i]}"

    for i, yv in enumerate(y_ub):
        assert yv >= 0, f"Dual variable y_ub[{i}] = {yv} < 0"
    for j in range(n):
        dual_lhs = sum(y_eq[i] * A_eq[i][j] for i in range(len(A_eq))) + sum(
            y_ub[i] * A_ub[i][j] for i in range(len(A_ub))
        )
        assert dual_lhs >= c[j], f"Dual constraint {j} failed: {dual_lhs} < {c[j]}"

    primal_obj = sum(c[j] * x[j] for j in range(n))
    dual_obj = sum(y_eq[i] * b_eq[i] for i in range(len(A_eq))) + sum(
        y_ub[i] * b_ub[i] for i in range(len(A_ub))
    )
    assert primal_obj == opt_val, f"Primal obj mismatch: {primal_obj} != {opt_val}"
    assert dual_obj == opt_val, f"Dual obj mismatch: {dual_obj} != {opt_val}"
    assert primal_obj == dual_obj, f"Strong duality failed: {primal_obj} != {dual_obj}"


def solve_lp_max(
    c: List[Fraction],
    A_eq: List[List[Fraction]],
    b_eq: List[Fraction],
    A_ub: List[List[Fraction]],
    b_ub: List[Fraction],
    verify_duality: bool = True,
) -> Tuple[str, Optional[Fraction], Optional[List[Fraction]], Optional[List[Fraction]], Optional[List[Fraction]]]:
    """
    Exact Rational Phase-I / Phase-II Simplex with Bland's rule:
      maximize c^T x  subject to  A_eq x = b_eq, A_ub x <= b_ub, x >= 0.
    Returns (status, opt_val, x, y_eq, y_ub).
    """
    m_eq = len(A_eq)
    m_ub = len(A_ub)
    n = len(c)
    total_vars = n + m_ub

    rows: List[List[Fraction]] = []
    rhs: List[Fraction] = []
    row_signs: List[int] = []

    for i in range(m_eq):
        row = list(A_eq[i]) + [Fraction(0)] * m_ub
        r = b_eq[i]
        if r < 0:
            row = [-v for v in row]
            r = -r
            row_signs.append(-1)
        else:
            row_signs.append(1)
        rows.append(row)
        rhs.append(r)

    for i in range(m_ub):
        row = list(A_ub[i]) + [Fraction(0)] * m_ub
        row[n + i] = Fraction(1)
        r = b_ub[i]
        if r < 0:
            row = [-v for v in row]
            r = -r
            row_signs.append(-1)
        else:
            row_signs.append(1)
        rows.append(row)
        rhs.append(r)

    m = m_eq + m_ub
    tab: List[List[Fraction]] = []
    for i in range(m):
        eye_row = [Fraction(1 if j == i else 0) for j in range(m)]
        tab.append(rows[i] + eye_row + [rhs[i]])

    obj1 = [Fraction(0)] * (total_vars + m + 1)
    for i in range(m):
        for j in range(total_vars):
            obj1[j] -= rows[i][j]
        obj1[-1] -= rhs[i]
    tab.append(obj1)
    basis = [total_vars + i for i in range(m)]

    def pivot(pr: int, pc: int) -> None:
        piv = tab[pr][pc]
        prow = [v / piv for v in tab[pr]]
        tab[pr] = prow
        nz = [col for col, val in enumerate(prow) if val != 0]
        for r in range(m + 1):
            if r != pr:
                rrow = tab[r]
                fac = rrow[pc]
                if fac != 0:
                    for col in nz:
                        rrow[col] -= fac * prow[col]
        basis[pr] = pc

    def run_simplex(allowed_cols: List[int]) -> str:
        while True:
            pc = -1
            for col in allowed_cols:
                if tab[m][col] < 0:
                    pc = col
                    break
            if pc == -1:
                return "OPTIMAL"
            pr = -1
            best_ratio: Optional[Fraction] = None
            for r in range(m):
                a = tab[r][pc]
                if a > 0:
                    ratio = tab[r][-1] / a
                    if (
                        best_ratio is None
                        or ratio < best_ratio
                        or (ratio == best_ratio and basis[r] < basis[pr])
                    ):
                        best_ratio = ratio
                        pr = r
            if pr == -1:
                return "UNBOUNDED"
            pivot(pr, pc)

    run_simplex(list(range(total_vars + m)))
    if tab[m][-1] != 0:
        u = [row_signs[i] * (tab[m][total_vars + i] - 1) for i in range(m)]
        return "INFEASIBLE", tab[m][-1], None, u[:m_eq], u[m_eq:]

    for r in range(m):
        if basis[r] >= total_vars:
            for col in range(total_vars):
                if tab[r][col] != 0:
                    pivot(r, col)
                    break

    obj2 = [-c[j] if j < n else Fraction(0) for j in range(total_vars)] + [Fraction(0)] * (m + 1)
    for r in range(m):
        bc = basis[r]
        if bc < total_vars and obj2[bc] != 0:
            fac = obj2[bc]
            prow = tab[r]
            obj2 = [obj2[col] - fac * prow[col] for col in range(total_vars + m + 1)]
    tab[m] = obj2

    st = run_simplex(list(range(total_vars)))
    if st == "UNBOUNDED":
        return "UNBOUNDED", None, None, None, None

    x = [Fraction(0)] * n
    for r in range(m):
        if basis[r] < n:
            x[basis[r]] = tab[r][-1]
    u = [row_signs[i] * tab[m][total_vars + i] for i in range(m)]
    y_eq = u[:m_eq]
    y_ub = u[m_eq:]
    opt_val = tab[m][-1]

    if verify_duality:
        verify_primal_dual(c, A_eq, b_eq, A_ub, b_ub, x, y_eq, y_ub, opt_val)
    return "OPTIMAL", opt_val, x, y_eq, y_ub


def solve_min_sumA(
    n: int,
    d: int,
    K: Fraction,
    pure: bool = False,
    shadow: bool = True,
) -> Tuple[str, Optional[Fraction], Optional[List[Fraction]]]:
    """
    At fixed K, minimize mu = 1 + sum_{j=1}^n A_j subject to:
      A_0 = 1, A_j >= 0,
      B_i(K) = A_i  (1 <= i < d),  B_i(K) >= A_i  (d <= i <= n),
      optional Rains shadow S_i >= 0  (0 <= i <= n),
      optional pure A_1 = ... = A_{d-1} = 0.
    Verified with exact strong duality (`primal == dual`).
    """
    two_n = Fraction(1 << n)
    A_eq: List[List[Fraction]] = []
    b_eq: List[Fraction] = []
    if pure:
        for j in range(1, d):
            row = [Fraction(0)] * n
            row[j - 1] = Fraction(1)
            A_eq.append(row)
            b_eq.append(Fraction(0))

    A_ub: List[List[Fraction]] = []
    b_ub: List[Fraction] = []
    for i in range(1, n + 1):
        coeff = [K / two_n * krawtchouk4(n, i, j) for j in range(1, n + 1)]
        coeff[i - 1] -= Fraction(1)
        rhs = -K / two_n * krawtchouk4(n, i, 0)
        if i < d:
            A_eq.append(coeff)
            b_eq.append(rhs)
        else:
            A_ub.append([-v for v in coeff])
            b_ub.append(-rhs)

    if shadow:
        for i in range(0, n + 1):
            A_ub.append([Fraction(-((-1) ** j) * krawtchouk4(n, i, j)) for j in range(1, n + 1)])
            b_ub.append(Fraction(krawtchouk4(n, i, 0)))

    c = [Fraction(-1)] * n
    st, val, x, _, _ = solve_lp_max(c, A_eq, b_eq, A_ub, b_ub, verify_duality=True)
    if st != "OPTIMAL" or val is None or x is None:
        return st, None, None
    return "OPTIMAL", Fraction(1) - val, x


def find_exact_dual_polynomial(
    n: int,
    d: int,
    K_bound: Fraction,
    pure: bool = False,
    shadow: bool = True,
) -> Tuple[List[Fraction], List[Fraction], List[Fraction]]:
    """
    Solve the exact dual polynomial LP at K = K_bound:
      Find f_0..f_n, g_0..g_n (g=0 if not shadow) with f_0 = 1, f_i <= 0 (i >= d), g_i >= 0,
      and P(j) = sum_i f_i K4(n,i,j) - (-1)^j sum_i g_i K4(n,i,j)
      such that P(j) >= 0 (j >= 1, or j >= d if pure) and
      K_bound * P(j) >= 2^n * f_j (j >= 1 if not pure; j >= d if pure),
      maximizing P(0). Verified with strong duality (`primal == dual`).
    """
    two_n = Fraction(1 << n)
    # Variables:
    #   for 0 <= i < d: fp_i, fm_i >= 0  (f_i = fp_i - fm_i)
    #   for d <= i <= n: u_i >= 0        (f_i = -u_i <= 0)
    #   if shadow: g_0..g_n >= 0
    nv = 2 * d + (n + 1 - d) + ((n + 1) if shadow else 0)

    def f_row(idx: int, weight: Fraction) -> List[Fraction]:
        row = [Fraction(0)] * nv
        if idx < d:
            row[2 * idx] = weight
            row[2 * idx + 1] = -weight
        else:
            row[2 * d + (idx - d)] = -weight
        return row

    def P_row(j: int) -> List[Fraction]:
        row = [Fraction(0)] * nv
        for i in range(n + 1):
            fr = f_row(i, Fraction(krawtchouk4(n, i, j)))
            for k in range(nv):
                row[k] += fr[k]
        if shadow:
            base = 2 * d + (n + 1 - d)
            sgn = (-1) ** j
            for i in range(n + 1):
                row[base + i] -= Fraction(sgn * krawtchouk4(n, i, j))
        return row

    A_eq = [f_row(0, Fraction(1))]
    b_eq = [Fraction(1)]
    A_ub: List[List[Fraction]] = []
    b_ub: List[Fraction] = []

    start_j = d if pure else 1
    for j in range(start_j, n + 1):
        pj = P_row(j)
        A_ub.append([-v for v in pj])
        b_ub.append(Fraction(0))
        fj = f_row(j, two_n)
        A_ub.append([fj[k] - K_bound * pj[k] for k in range(nv)])
        b_ub.append(Fraction(0))

    c = P_row(0)
    st, val, x, _, _ = solve_lp_max(c, A_eq, b_eq, A_ub, b_ub, verify_duality=True)
    assert st == "OPTIMAL" and x is not None and val is not None, (
        f"Dual polynomial LP failed at n={n}, d={d}, K={K_bound}: {st}"
    )

    f = [
        (x[2 * i] - x[2 * i + 1]) if i < d else (-x[2 * d + (i - d)])
        for i in range(n + 1)
    ]
    g = (
        [x[2 * d + (n + 1 - d) + i] for i in range(n + 1)]
        if shadow
        else [Fraction(0)] * (n + 1)
    )
    P_vals = [
        sum(f[i] * krawtchouk4(n, i, j) for i in range(n + 1))
        - ((-1) ** j) * sum(g[i] * krawtchouk4(n, i, j) for i in range(n + 1))
        for j in range(n + 1)
    ]

    # Independently verify dual certificate conditions
    for i in range(d, n + 1):
        assert f[i] <= 0
    for i in range(n + 1):
        assert g[i] >= 0
    for j in range(start_j, n + 1):
        assert P_vals[j] >= 0
        assert K_bound * P_vals[j] >= two_n * f[j]
    assert P_vals[0] > 0
    assert two_n * f[0] / P_vals[0] == K_bound, (
        f"Dual certificate gap: K_cert={two_n * f[0] / P_vals[0]} != K_bound={K_bound}"
    )
    return f, g, P_vals


def find_kmax(
    n: int,
    d: int,
    pure: bool = False,
    shadow: bool = True,
    k_hint: Optional[Fraction] = None,
) -> Optional[Fraction]:
    """
    Find exact rational supremum K* for Quantum Shor-Laflamme Delsarte LP via
    Quantum Singleton upper bound + power-of-2 bracketing + exact Dinkelbach iteration.
    """
    if k_hint is not None:
        st_h, mu_h, _ = solve_min_sumA(n, d, k_hint, pure=pure, shadow=shadow)
        if st_h == "OPTIMAL" and mu_h is not None:
            if Fraction(1 << n) / mu_h == k_hint:
                return k_hint

    st1, mu1, _ = solve_min_sumA(n, d, Fraction(1), pure=pure, shadow=shadow)
    if st1 != "OPTIMAL" or mu1 is None:
        return None
    k1 = Fraction(1 << n) / mu1
    if k1 < Fraction(1):
        return None

    # Quantum Singleton bound: K <= 2^max(0, n - 2*(d - 1))
    singleton_exp = max(0, n - 2 * (d - 1))
    K = Fraction(1 << singleton_exp) if k_hint is None else k_hint
    while K > 1:
        st_k, mu_k, _ = solve_min_sumA(n, d, K, pure=pure, shadow=shadow)
        if st_k == "OPTIMAL" and mu_k is not None:
            K_new = Fraction(1 << n) / mu_k
            if K_new >= K:
                K = K_new
                break
            st_n, mu_n, _ = solve_min_sumA(n, d, K_new, pure=pure, shadow=shadow)
            if st_n == "OPTIMAL" and mu_n is not None:
                K = K_new
                break
        K = K / 2

    if K < 1:
        K = Fraction(1)

    for it in range(24):
        st, mu, _ = solve_min_sumA(n, d, K, pure=pure, shadow=shadow)
        if st != "OPTIMAL" or mu is None:
            break
        K_new = Fraction(1 << n) / mu
        if K_new == K:
            return K
        if it >= 6:
            # Snap asymptotically-converging Dinkelbach iterates to exact small rational if verified
            K_cand = K_new.limit_denominator(1000)
            if K_cand >= 1:
                st_c, mu_c, _ = solve_min_sumA(n, d, K_cand, pure=pure, shadow=shadow)
                if st_c == "OPTIMAL" and mu_c is not None and Fraction(1 << n) / mu_c == K_cand:
                    if not verify_feasible_exact(n, d, K_cand + Fraction(1, 10 ** 6), pure=pure, shadow=shadow):
                        return K_cand
        K = K_new
    return K


def verify_feasible_exact(n: int, d: int, K: Fraction, pure: bool = False, shadow: bool = True) -> bool:
    """Exact feasibility check with sum(A_j) = 2^n / K fixed."""
    two_n = Fraction(1 << n)
    A_eq = [[Fraction(1)] * n]
    b_eq = [two_n / K - 1]
    if pure:
        for j in range(1, d):
            row = [Fraction(0)] * n
            row[j - 1] = Fraction(1)
            A_eq.append(row)
            b_eq.append(Fraction(0))
    A_ub: List[List[Fraction]] = []
    b_ub: List[Fraction] = []
    for i in range(1, n + 1):
        coeff = [K / two_n * krawtchouk4(n, i, j) for j in range(1, n + 1)]
        coeff[i - 1] -= Fraction(1)
        rhs = -K / two_n * krawtchouk4(n, i, 0)
        if i < d:
            A_eq.append(coeff)
            b_eq.append(rhs)
        else:
            A_ub.append([-v for v in coeff])
            b_ub.append(-rhs)
    if shadow:
        for i in range(0, n + 1):
            A_ub.append([Fraction(-((-1) ** j) * krawtchouk4(n, i, j)) for j in range(1, n + 1)])
            b_ub.append(Fraction(krawtchouk4(n, i, 0)))
    st, _, _, _, _ = solve_lp_max([Fraction(0)] * n, A_eq, b_eq, A_ub, b_ub, verify_duality=True)
    return st == "OPTIMAL"


def max_power_of_2_le(q: Fraction) -> Tuple[int, int]:
    """Return (k_max, 2^k_max) for stabilizer dimension bound 2^k <= q."""
    if q < 1:
        return (-1, 0)
    k = 0
    p = 1
    while p * 2 <= q:
        p *= 2
        k += 1
    return k, p


def run_atlas() -> Dict[str, object]:
    t0 = time.time()
    atlas: List[Dict[str, object]] = []

    for n in range(4, 15):
        for d in range(2, 6):
            if d > n:
                continue
            k_gen = find_kmax(n, d, pure=False, shadow=True)
            assert k_gen is not None
            k_pure = find_kmax(n, d, pure=True, shadow=True, k_hint=k_gen)
            k_noshadow = find_kmax(n, d, pure=False, shadow=False)

            # Verify strong duality + dual polynomial certificate at exact k_gen
            f_cert, g_cert, _ = find_exact_dual_polynomial(n, d, k_gen, pure=False, shadow=True)
            assert verify_feasible_exact(n, d, k_gen, pure=False, shadow=True)

            k_stab, K_stab = max_power_of_2_le(k_gen)
            atlas.append(
                {
                    "n": n,
                    "d": d,
                    "K_general_shadow": str(k_gen),
                    "K_general_shadow_dec": fmt_frac_dec(k_gen, 4),
                    "K_pure_shadow": str(k_pure) if k_pure is not None else "INFEASIBLE",
                    "K_pure_shadow_dec": fmt_frac_dec(k_pure, 4) if k_pure is not None else "INFEASIBLE",
                    "K_general_noshadow": str(k_noshadow) if k_noshadow is not None else "INFEASIBLE",
                    "K_general_noshadow_dec": fmt_frac_dec(k_noshadow, 4) if k_noshadow is not None else "INFEASIBLE",
                    "max_stabilizer_k": k_stab,
                    "max_stabilizer_K": K_stab,
                    "dual_cert_f": [str(v) for v in f_cert],
                    "dual_cert_g": [str(v) for v in g_cert],
                }
            )

    atlas_map = {(r["n"], r["d"]): r for r in atlas}

    # Cross-check QUA landmarks + [[4,1,3]] impossibility
    landmarks_spec = [
        ("[[4,1,3]] (impossibility)", 4, 3, 2, "impossible"),
        ("[[5,1,3]] (stabilizer optimal)", 5, 3, 2, "optimal_exact"),
        ("((5,6,2)) (non-additive CWS optimal)", 5, 2, 6, "optimal_exact"),
        ("[[7,1,3]] (Steane stabilizer optimal)", 7, 3, 2, "stabilizer_optimal"),
        ("[[8,3,3]] (stabilizer optimal)", 8, 3, 8, "stabilizer_optimal"),
        ("[[9,1,3]] (Shor degenerate)", 9, 3, 2, "feasible_degenerate"),
        ("((9,12,3)) (non-additive CWS)", 9, 3, 12, "cws_feasible"),
        ("((10,24,3)) (non-additive CWS optimal)", 10, 3, 24, "optimal_exact"),
        ("[[11,1,5]] (stabilizer optimal)", 11, 5, 2, "optimal_exact"),
        ("[[14,2,5]] (distance-5 stabilizer)", 14, 5, 4, "feasible_lp_ub"),
    ]

    landmarks_out: List[Dict[str, object]] = []
    for label, n, d, K_code, kind in landmarks_spec:
        rec = atlas_map[(n, d)]
        K_ub = Fraction(str(rec["K_general_shadow"]))
        K_code_q = Fraction(K_code)
        feas = verify_feasible_exact(n, d, K_code_q, pure=False, shadow=True)
        pure_feas = verify_feasible_exact(n, d, K_code_q, pure=True, shadow=True)
        if kind == "impossible":
            assert not feas and not pure_feas and K_ub < K_code_q
        elif kind == "optimal_exact":
            assert feas and K_ub == K_code_q
            assert not verify_feasible_exact(n, d, K_code_q + Fraction(1, 100), pure=False, shadow=True)
        elif kind == "stabilizer_optimal":
            assert feas and K_code_q <= K_ub and (2 * K_code_q) > K_ub
        elif kind in ("feasible_degenerate", "cws_feasible", "feasible_lp_ub"):
            assert feas and K_code_q <= K_ub

        landmarks_out.append(
            {
                "code": label,
                "n": n,
                "d": d,
                "K_code": K_code,
                "K_lp_general": str(K_ub),
                "K_lp_general_dec": fmt_frac_dec(K_ub, 4),
                "K_lp_pure": rec["K_pure_shadow"],
                "feasible_general": feas,
                "feasible_pure": pure_feas,
                "classification": kind,
            }
        )

    elapsed_ms = int((time.time() - t0) * 1000)
    return {
        "solver": "Python fractions.Fraction Phase-I/II Simplex (Bland rule, zero floats)",
        "strong_duality_verified": True,
        "dual_polynomial_certificates_verified": True,
        "elapsed_ms": elapsed_ms,
        "atlas": atlas,
        "landmarks": landmarks_out,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Exact Rational Quantum Shor-Laflamme Delsarte LP Atlas")
    parser.add_argument("--out-json", type=Path, default=None, help="Optional path to dump JSON atlas")
    args = parser.parse_args()

    res = run_atlas()
    if args.out_json is not None:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")

    print(
        f"[Quantum-Delsarte-LP] {len(res['atlas'])} (n,d) cells | "
        f"{len(res['landmarks'])} landmarks | strong_duality=PASS | "
        f"dual_certs=PASS | {res['elapsed_ms']} ms"
    )
    print("\n=== QUA & Quantum Bounds Landmarks ===")
    for lm in res["landmarks"]:
        print(
            f"  {lm['code']:40s} | K={lm['K_code']:2d} | "
            f"LP_gen={lm['K_lp_general']:>8s} (~{lm['K_lp_general_dec']}) | "
            f"LP_pure={lm['K_lp_pure']:>10s} | feas(gen/pure)={lm['feasible_general']}/{lm['feasible_pure']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
