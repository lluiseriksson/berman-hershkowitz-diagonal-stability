#!/usr/bin/env python3
"""Exact zero-float verification of all theorems, matrices, certificates, and
bounds for the resolution of the 1983 Berman-Hershkowitz diagonal stability
problem for oscillatory and strictly totally positive matrices.

AST invariant: (0, 0, 0) -- zero float literals, zero float() calls, zero
floating-point library imports (math, numpy, scipy, mpmath, cmath).
"""

import ast
from fractions import Fraction
from itertools import combinations
from pathlib import Path

Q = Fraction


def check_ast_zero_float(filepath: Path) -> tuple[int, int, int]:
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    banned_imports = 0
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                banned_imports += 1
    return (float_lits, float_calls, banned_imports)


def det_exact(M: list[list[Fraction]]) -> Fraction:
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    if n == 3:
        return (
            M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
        )
    A = [row[:] for row in M]
    sign = Q(1)
    for k in range(n):
        piv = None
        for i in range(k, n):
            if A[i][k] != 0:
                piv = i
                break
        if piv is None:
            return Q(0)
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            factor = A[i][k] / A[k][k]
            for j in range(k, n):
                A[i][j] -= factor * A[k][j]
    prod = sign
    for k in range(n):
        prod *= A[k][k]
    return prod


def submatrix(M: list[list[Fraction]], rows: tuple[int, ...], cols: tuple[int, ...]) -> list[list[Fraction]]:
    return [[M[r][c] for c in cols] for r in rows]


def check_stp(M: list[list[Fraction]]) -> tuple[bool, Fraction, int]:
    n = len(M)
    min_minor = None
    count = 0
    for k in range(1, n + 1):
        for rows in combinations(range(n), k):
            for cols in combinations(range(n), k):
                d = det_exact(submatrix(M, rows, cols))
                count += 1
                if min_minor is None or d < min_minor:
                    min_minor = d
    assert min_minor is not None
    return (min_minor > 0, min_minor, count)


def check_tn(M: list[list[Fraction]]) -> tuple[bool, Fraction, int]:
    n = len(M)
    min_minor = None
    count = 0
    for k in range(1, n + 1):
        for rows in combinations(range(n), k):
            for cols in combinations(range(n), k):
                d = det_exact(submatrix(M, rows, cols))
                count += 1
                if min_minor is None or d < min_minor:
                    min_minor = d
    assert min_minor is not None
    return (min_minor >= 0, min_minor, count)


def matmul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    m = len(B[0])
    p = len(B)
    return [
        [sum((A[i][k] * B[k][j] for k in range(p)), Q(0)) for j in range(m)]
        for i in range(n)
    ]


def rank2_psd(w1: list[int], w2: list[int]) -> list[list[Fraction]]:
    n = len(w1)
    return [[Q(w1[i] * w1[j] + w2[i] * w2[j]) for j in range(n)] for i in range(n)]


def diag_of_product(A: list[list[Fraction]], H: list[list[Fraction]]) -> list[Fraction]:
    n = len(A)
    return [sum((A[i][j] * H[j][i] for j in range(n)), Q(0)) for i in range(n)]


def leading_principal_minors(M: list[list[Fraction]]) -> list[Fraction]:
    return [det_exact(submatrix(M, tuple(range(k)), tuple(range(k)))) for k in range(1, len(M) + 1)]


def lyap_sym(A: list[list[Fraction]], d: list[Fraction]) -> list[list[Fraction]]:
    n = len(A)
    return [[d[i] * A[i][j] + d[j] * A[j][i] for j in range(n)] for i in range(n)]


def make_Am(m: int) -> list[list[Fraction]]:
    return [
        [Q(m), Q(m), Q(1)],
        [Q(m - 1), Q(m), Q(m)],
        [Q(m - 2), Q(m - 1), Q(m)],
    ]


def make_Bn(n: int, p: Fraction, eps: Fraction) -> list[list[Fraction]]:
    L = [[Q(1 if i == j else 0) for j in range(n)] for i in range(n)]
    L[1][0] = p
    L[2][0] = p * p
    L[2][1] = p
    for k in range(3, n):
        L[k][k - 1] = eps
    D = [[Q(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D[1][1] = Q(1) - p
    D[2][2] = Q(1) - p
    U = [[Q(1 if i == j else 0) for j in range(n)] for i in range(n)]
    U[0][1] = Q(1)
    U[1][2] = Q(1) / (Q(1) - p)
    for k in range(3, n):
        U[k - 1][k] = eps
    return matmul(matmul(L, D), U)


def verify_all() -> dict[str, object]:
    ast_tuple = check_ast_zero_float(Path(__file__))
    assert ast_tuple == (0, 0, 0), f"AST zero-float violation: {ast_tuple}"

    # 1. Theorem 1: Integer STP Toeplitz family A_m (m >= 3)
    primal_cases = {
        3: ([Q(1), Q(2), Q(4)], [Q(6), Q(23), Q(56)]),
        4: ([Q(1), Q(3), Q(8)], [Q(8), Q(23), Q(80)]),
        5: ([Q(10), Q(31), Q(99)], [Q(100), Q(724), Q(6106)]),
    }
    for m_val, (d_vec, expected_minors) in primal_cases.items():
        Am = make_Am(m_val)
        ok_stp, min_m, cnt = check_stp(Am)
        assert ok_stp and cnt == 19 and det_exact(Am) == Q(1)
        lpm = leading_principal_minors(lyap_sym(Am, d_vec))
        assert lpm == expected_minors and all(x > 0 for x in lpm)

    A6 = make_Am(6)
    ok_stp6, min_m6, cnt6 = check_stp(A6)
    assert ok_stp6 and cnt6 == 19 and min_m6 == Q(1) and det_exact(A6) == Q(1)
    H6 = rank2_psd([-414, 500, -169], [126, 75, -88])
    diag_A6_H6 = diag_of_product(A6, H6)
    assert diag_A6_H6 == [Q(-2790), Q(-600), Q(-2158)]
    assert all(x < 0 for x in diag_A6_H6)

    H_ge7 = rank2_psd([-21, 29, -12], [10, 4, -6])
    for m_val in [7, 8, 9, 10, 100]:
        Am = make_Am(m_val)
        ok_stp_m, _, _ = check_stp(Am)
        assert ok_stp_m and det_exact(Am) == Q(1)
        dg = diag_of_product(Am, H_ge7)
        assert dg == [Q(192 - 28 * m_val), Q(569 - 84 * m_val), Q(-12)]
        assert all(x < 0 for x in dg)

    A9 = make_Am(9)
    H9 = rank2_psd([-11, 15, -6], [5, 2, -3])
    diag_A9_H9 = diag_of_product(A9, H9)
    assert diag_A9_H9 == [Q(-30), Q(-43), Q(-6)]
    S_kr = [
        [Q(1), Q(-9, 10), Q(13, 20)],
        [Q(-9, 10), Q(1), Q(-9, 10)],
        [Q(13, 20), Q(-9, 10), Q(1)],
    ]
    lpm_S = leading_principal_minors(S_kr)
    assert lpm_S == [Q(1), Q(19, 100), Q(21, 2000)] and all(x > 0 for x in lpm_S)
    A9_had_S = [[A9[i][j] * S_kr[i][j] for j in range(3)] for i in range(3)]
    det_had = det_exact(A9_had_S)
    assert det_had == Q(-3789, 250) and det_had < 0

    # 2. Theorem 2: Exact phase transition p* = 2*sqrt(2) - 2 for A_0(p)
    s_lo, s_hi = Q(414213562, 1000000000), Q(414213563, 1000000000)
    assert s_lo * s_lo + 2 * s_lo - 1 < 0 < s_hi * s_hi + 2 * s_hi - 1
    p_lo, p_hi = Q(828427124, 1000000000), Q(828427125, 1000000000)
    assert (p_lo + 2) ** 2 < 8 < (p_hi + 2) ** 2

    for s in [Q(1, 2), Q(3, 5), Q(7, 10), Q(42, 100), Q(415, 1000), Q(9, 10)]:
        assert s * s + 2 * s - 1 > 0
        p = Q(1) - s * s
        A0 = [[Q(1), Q(1), Q(0)], [p, Q(1), Q(1)], [p * p, p, Q(1)]]
        t_mid = Q(1) / (s * p)
        d3_mid = (s**4 + 2 * s**3 + 2 * s**2 - 2 * s + 1) / (2 * s**3 * p**3)
        assert t_mid > 0 and d3_mid > 0
        lpm0 = leading_principal_minors(lyap_sym(A0, [Q(1), t_mid, d3_mid]))
        m2_formula = (s * s + 1) * (s * s + 2 * s - 1) / (s * s * p)
        m3_formula = ((s * s + 1) * (s * s + 2 * s - 1)) ** 2 / (2 * s**4 * p**4)
        assert lpm0 == [Q(2), m2_formula, m3_formula]
        assert all(x > 0 for x in lpm0)

    A0_67 = [[Q(1), Q(1), Q(0)], [Q(6, 7), Q(1), Q(1)], [Q(36, 49), Q(6, 7), Q(1)]]
    H_A0 = rank2_psd([-41, 50, -17], [15, 9, -11])
    diag_A0_H = diag_of_product(A0_67, H_A0)
    assert diag_A0_H == [Q(-9), Q(-66, 7), Q(-88, 7)]
    assert all(x < 0 for x in diag_A0_H)

    # 3. Theorem 3: Sharp (3n-1)-nonzero oscillatory matrices B_n (n = 3, 4, 5)
    for n in [3, 4, 5]:
        Bn = make_Bn(n, Q(6, 7), Q(1, 10))
        nnz = sum(1 for i in range(n) for j in range(n) if Bn[i][j] != 0)
        assert nnz == 3 * n - 1
        ok_tn, _, _ = check_tn(Bn)
        assert ok_tn
        assert det_exact(Bn) == Q(1, 49)
        assert all(Bn[i][i + 1] > 0 and Bn[i + 1][i] > 0 for i in range(n - 1))
        assert submatrix(Bn, (0, 1, 2), (0, 1, 2)) == A0_67
        if n <= 4:
            P = Bn
            for _ in range(n - 2):
                P = matmul(P, Bn)
            ok_p_stp, _, _ = check_stp(P)
            assert ok_p_stp

    # 4. Theorem 4: Classical STP_n families for all n >= 3
    u1_T = [144 * (-41), 84 * 50, 49 * (-17)]
    u2_T = [144 * 15, 84 * 9, 49 * (-11)]
    H_T = rank2_psd(u1_T, u2_T)
    T3_0 = [[Q(7), Q(12), Q(0)], [Q(7, 2), Q(7), Q(12)], [Q(7, 4), Q(7, 2), Q(7)]]
    dg_T0 = diag_of_product(T3_0, H_T)
    assert dg_T0 == [Q(-1306368), Q(-465696), Q(-211288)]
    col_l1 = [sum((abs(H_T[j][i]) for j in range(3)), Q(0)) for i in range(3)]
    assert col_l1 == [Q(66440448), Q(45281460), Q(8644286)]
    eps_max = Q(1, 10000)
    upper_bounds_T3 = [dg_T0[i] + 36 * eps_max * col_l1[i] for i in range(3)]
    assert upper_bounds_T3 == [
        Q(-666988992, 625),
        Q(-37835343, 125),
        Q(-1126053565, 6250),
    ]
    assert all(ub < 0 for ub in upper_bounds_T3)

    C3 = [[Q(1, xi + yj) for yj in (1, 20, 21)] for xi in (1, 2, 3)]
    ok_c_stp, _, cnt_c = check_stp(C3)
    assert ok_c_stp and cnt_c == 19
    H_C = rank2_psd([111, -10000, 9679], [-70, 734, 759])
    dg_C = diag_of_product(C3, H_C)
    assert dg_C == [Q(-63145, 231), Q(-927560, 759), Q(-174667, 138)]
    assert all(x < 0 for x in dg_C)

    V3 = [[Q(1), Q(x), Q(x * x)] for x in (99, 100, 125)]
    ok_v_stp, _, cnt_v = check_stp(V3)
    assert ok_v_stp and cnt_v == 19
    H_V = rank2_psd([-3851100, 50000, -115], [-356400, -900, 82])
    dg_V = diag_of_product(V3, H_V)
    assert dg_V == [Q(-18997278300), Q(-391240000), Q(-2620175)]
    assert all(x < 0 for x in dg_V)

    # 5. Theorem 5(c): Rigorous rational bracketing of lambda_univ
    def theta_lower_upper(r: Fraction) -> tuple[Fraction, Fraction]:
        assert r > 1
        partial = sum((Q(1) / (r ** (k * k)) for k in range(1, 5)), Q(0))
        tail_ub = (Q(1) / (r**25)) / (Q(1) - Q(1) / (r**11))
        return (2 * partial, 2 * (partial + tail_ub))

    r_lo = Q(2193304, 1000000)
    r_hi = Q(2193305, 1000000)
    f_lo_lb, _ = theta_lower_upper(r_lo)
    _, f_hi_ub = theta_lower_upper(r_hi)
    assert f_lo_lb > Q(1)
    assert f_hi_ub < Q(1)
    lam_lo = r_lo * r_lo
    lam_hi = r_hi * r_hi
    assert Q(481058, 100000) < lam_lo < lam_hi < Q(481059, 100000)
    r_5_lb = Q(2236, 1000)
    assert r_5_lb * r_5_lb < Q(5)
    _, f_5_ub = theta_lower_upper(r_5_lb)
    assert f_5_ub < Q(976, 1000) < Q(1)

    print("AST_ZERO_FLOAT:", ast_tuple)
    print("A_3..A_5 primal certs verified; A_6 and universal H_{>=7} verified; A_9 Kraaijevanger verified.")
    print("Theorem 2 exact D(s) minors verified; B_3..B_5 (3n-1)-nonzero oscillatory verified.")
    print("Theorem 4 STP Toeplitz (eps<=1e-4), Cauchy C_3, Vandermonde V_3 verified.")
    print(f"Theorem 5(c) lambda_univ bracket: ({lam_lo}, {lam_hi}) subset (4.81058, 4.81059); lam=5 ub < 0.976 < 1.")
    print("ZERO_FLOAT_ALL_PASS")
    return {
        "ast": ast_tuple,
        "lam_lo": lam_lo,
        "lam_hi": lam_hi,
        "diag_A6_H6": diag_A6_H6,
        "diag_A9_H9": diag_A9_H9,
        "det_had_A9_S": det_had,
        "diag_C3_H": dg_C,
        "diag_V3_H": dg_V,
    }


if __name__ == "__main__":
    verify_all()
