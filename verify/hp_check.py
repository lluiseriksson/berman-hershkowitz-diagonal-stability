#!/usr/bin/env python3
"""Independent 50-digit mpmath numerical verification of all theorems,
eigenvalues, minors, phase transitions, and universal thresholds."""

from itertools import combinations
import mpmath as mp

mp.mp.dps = 55


def det_mp(M: mp.matrix) -> mp.mpf:
    return mp.det(M)


def check_all_minors_mp(M: mp.matrix, strict: bool = True) -> mp.mpf:
    n = M.rows
    min_m = mp.mpf("inf")
    for k in range(1, n + 1):
        for rows in combinations(range(n), k):
            for cols in combinations(range(n), k):
                sub = mp.matrix([[M[r, c] for c in cols] for r in rows])
                d = det_mp(sub)
                if d < min_m:
                    min_m = d
    if strict:
        assert min_m > 0, f"Expected strictly positive minor, got {min_m}"
    else:
        assert min_m >= -mp.mpf("1e-45"), f"Expected nonnegative minor, got {min_m}"
    return min_m


def verify_real_positive_simple_spectrum(M: mp.matrix, name: str) -> list[mp.mpf]:
    evals = mp.eig(M, left=False, right=False)
    for ev in evals:
        assert abs(mp.im(ev)) < mp.mpf("1e-40"), f"{name}: non-real eigenvalue {ev}"
        assert mp.re(ev) > 0, f"{name}: non-positive eigenvalue {ev}"
    reals = sorted([mp.re(ev) for ev in evals])
    for i in range(len(reals) - 1):
        assert reals[i + 1] - reals[i] > mp.mpf("1e-30"), f"{name}: repeated eigenvalue"
    return reals


def run_hp_checks() -> None:
    p_star = 2 * mp.sqrt(2) - 2
    assert mp.nstr(p_star, 20) == "0.8284271247461900976"

    def f_theta(lam: mp.mpf) -> mp.mpf:
        return 2 * sum(lam ** (-mp.mpf(k * k) / 2) for k in range(1, 30)) - 1

    lo, hi = mp.mpf("4.80"), mp.mpf("4.82")
    for _ in range(220):
        mid = (lo + hi) / 2
        if f_theta(mid) > 0:
            lo = mid
        else:
            hi = mid
    lam_univ = (lo + hi) / 2
    assert abs(f_theta(lam_univ)) < mp.mpf("1e-50")
    assert mp.nstr(lam_univ, 16) == "4.810582806313757"
    print(f"p*          = {mp.nstr(p_star, 50)}")
    print(f"lambda_univ = {mp.nstr(lam_univ, 50)}")

    for m_val in range(3, 11):
        Am = mp.matrix([[m_val, m_val, 1], [m_val - 1, m_val, m_val], [m_val - 2, m_val - 1, m_val]])
        min_m = check_all_minors_mp(Am, strict=True)
        assert abs(min_m - 1) < mp.mpf("1e-45")
        verify_real_positive_simple_spectrum(Am, f"A_{m_val}")

    for m_val, d_list in [(3, [1, 2, 4]), (4, [1, 3, 8]), (5, [10, 31, 99])]:
        Am = mp.matrix([[m_val, m_val, 1], [m_val - 1, m_val, m_val], [m_val - 2, m_val - 1, m_val]])
        D = mp.diag(d_list)
        S = D * Am + Am.T * D
        eigs = mp.eigsy(S, eigvals_only=True)
        assert min(eigs) > 0, f"A_{m_val} primal cert not SPD: {eigs}"

    S_kr = mp.matrix([
        [1, mp.mpf(-9) / 10, mp.mpf(13) / 20],
        [mp.mpf(-9) / 10, 1, mp.mpf(-9) / 10],
        [mp.mpf(13) / 20, mp.mpf(-9) / 10, 1],
    ])
    eigs_S = mp.eigsy(S_kr, eigvals_only=True)
    assert min(eigs_S) > mp.mpf("0.01")
    A9 = mp.matrix([[9, 9, 1], [8, 9, 9], [7, 8, 9]])
    A9_had_S = mp.matrix([[A9[i, j] * S_kr[i, j] for j in range(3)] for i in range(3)])
    assert abs(mp.det(A9_had_S) - mp.mpf(-3789) / 250) < mp.mpf("1e-48")

    eps = mp.mpf("1e-4")

    def c_eps(k: int) -> mp.mpf:
        total = mp.mpf(12) * mp.besseli(abs(k - 1), 2 * eps)
        for j in range(0, 120):
            total += mp.mpf(7) * (mp.mpf("0.5") ** j) * mp.besseli(abs(k + j), 2 * eps)
        return total

    u1_T = mp.matrix([144 * (-41), 84 * 50, 49 * (-17)])
    u2_T = mp.matrix([144 * 15, 84 * 9, 49 * (-11)])
    H_T = u1_T * u1_T.T + u2_T * u2_T.T
    for n in [3, 4]:
        Tn = mp.matrix([[c_eps(j - i) for j in range(n)] for i in range(n)])
        min_m = check_all_minors_mp(Tn, strict=True)
        verify_real_positive_simple_spectrum(Tn, f"T_{n}(F_1e-4)")
        print(f"T_{n}(F_1e-4) min minor = {mp.nstr(min_m, 12)}")
        if n == 3:
            dg = [(Tn * H_T)[i, i] for i in range(3)]
            assert all(x < -mp.mpf("200000") for x in dg)
            print(f"diag(T_3(F_1e-4) H_T) = {[mp.nstr(x, 12) for x in dg]}")

    for n in [3, 4]:
        xs = [i + 1 for i in range(n)]
        ys = [1] + [19 + j for j in range(1, n)]
        Cn = mp.matrix([[mp.mpf(1) / (xs[i] + ys[j]) for j in range(n)] for i in range(n)])
        check_all_minors_mp(Cn, strict=True)
        verify_real_positive_simple_spectrum(Cn, f"C_{n}")

        vx = [99, 100, 125] + [125 + k for k in range(1, n - 2)]
        Vn = mp.matrix([[mp.mpf(vx[i]) ** j for j in range(n)] for i in range(n)])
        check_all_minors_mp(Vn, strict=True)
        verify_real_positive_simple_spectrum(Vn, f"V_{n}")

    for delta in [mp.mpf("1e-6"), mp.mpf("1e-12"), mp.mpf("1e-20")]:
        p_below = p_star - delta
        s = mp.sqrt(1 - p_below)
        t_mid = 1 / (s * p_below)
        d3_mid = (s**4 + 2 * s**3 + 2 * s**2 - 2 * s + 1) / (2 * s**3 * p_below**3)
        A0 = mp.matrix([[1, 1, 0], [p_below, 1, 1], [p_below**2, p_below, 1]])
        D = mp.diag([1, t_mid, d3_mid])
        eigs = mp.eigsy(D * A0 + A0.T * D, eigvals_only=True)
        assert min(eigs) > 0, f"Theorem 2 below p* failed at delta={delta}: {eigs}"

    print("HP_ALL_PASS")


if __name__ == "__main__":
    run_hp_checks()
