"""Pytest suite with adversarial negative controls for the resolution of the
1983 Berman-Hershkowitz diagonal stability problem."""

from fractions import Fraction
from pathlib import Path
import tempfile

from verify import verify_zero_float as zf
from verify import hp_check as hp

Q = Fraction


def test_zero_float_full_pass():
    res = zf.verify_all()
    assert res["ast"] == (0, 0, 0)
    assert all(x < 0 for x in res["diag_A6_H6"])
    assert all(x < 0 for x in res["diag_A9_H9"])
    assert res["det_had_A9_S"] < 0
    assert all(x < 0 for x in res["diag_C3_H"])
    assert all(x < 0 for x in res["diag_V3_H"])


def test_hp_50_digit_pass():
    hp.run_hp_checks()


def test_adversarial_ast_guard_catches_float():
    with tempfile.TemporaryDirectory() as td:
        bad1 = Path(td) / "bad_lit.py"
        bad1.write_text("x = 1.5\n", encoding="utf-8")
        assert zf.check_ast_zero_float(bad1) == (1, 0, 0)

        bad2 = Path(td) / "bad_call.py"
        bad2.write_text("x = float(3)\n", encoding="utf-8")
        assert zf.check_ast_zero_float(bad2) == (0, 1, 0)

        bad3 = Path(td) / "bad_imp.py"
        bad3.write_text("import math\n", encoding="utf-8")
        assert zf.check_ast_zero_float(bad3) == (0, 0, 1)


def test_adversarial_m5_cannot_have_bbp_dual():
    A5 = zf.make_Am(5)
    H6 = zf.rank2_psd([-414, 500, -169], [126, 75, -88])
    H9 = zf.rank2_psd([-11, 15, -6], [5, 2, -3])
    H_ge7 = zf.rank2_psd([-21, 29, -12], [10, 4, -6])
    assert any(x > 0 for x in zf.diag_of_product(A5, H6))
    assert any(x > 0 for x in zf.diag_of_product(A5, H9))
    assert any(x > 0 for x in zf.diag_of_product(A5, H_ge7))


def test_adversarial_symmetric_stp_restores_ds():
    S_sym = [[Q(9), Q(8), Q(7)], [Q(8), Q(9), Q(8)], [Q(7), Q(8), Q(9)]]
    H9 = zf.rank2_psd([-11, 15, -6], [5, 2, -3])
    lpm = zf.leading_principal_minors(S_sym)
    assert all(x > 0 for x in lpm)
    assert sum(zf.diag_of_product(S_sym, H9)) > 0


def test_adversarial_stp_breaks_if_entry_perturbed():
    A_bad = [[Q(6), Q(6), Q(1)], [Q(5), Q(6), Q(6)], [Q(5), Q(5), Q(6)]]
    ok, min_m, _ = zf.check_stp(A_bad)
    assert not ok and min_m < 0


def test_adversarial_theorem5b_sharp_at_lambda_2():
    lam = Q(199, 100)
    M_bad = [[Q(1), Q(1), Q(0)], [Q(1) / lam, Q(1), Q(1)], [Q(0), Q(1) / lam, Q(1)]]
    assert zf.det_exact(M_bad) < 0

    x = Q(7, 10)
    y = Q(7, 10)
    z = x * y / 2
    M_ok = [[Q(1), x, z], [x, Q(1), y], [z, y, Q(1)]]
    assert all(m > 0 for m in zf.leading_principal_minors(M_ok))


def test_adversarial_theorem2_boundary_disjointness():
    s = Q(41, 100)
    assert s * s + 2 * s - 1 < 0
    t_minus_scaled = Q(1) / (s * s * (1 + s) ** 2)
    t_plus = Q(1) / ((1 - s) ** 2)
    assert t_minus_scaled > t_plus


def test_theorem3_bidiagonal_factorization():
    def elem(n: int, i: int, j: int, alpha: Fraction) -> list[list[Fraction]]:
        M = [[Q(1 if r == c else 0) for c in range(n)] for r in range(n)]
        M[i - 1][j - 1] = alpha
        return M

    p, eps = Q(6, 7), Q(1, 10)
    for n in [3, 4, 5, 6]:
        L = zf.matmul(elem(n, 3, 2, p), elem(n, 2, 1, p))
        for k in range(4, n + 1):
            L = zf.matmul(L, elem(n, k, k - 1, eps))
        D = [[Q(1 if r == c else 0) for c in range(n)] for r in range(n)]
        D[1][1] = Q(1) - p
        D[2][2] = Q(1) - p
        U = zf.matmul(elem(n, 2, 3, Q(1) / (Q(1) - p)), elem(n, 1, 2, Q(1)))
        for k in range(4, n + 1):
            U = zf.matmul(elem(n, k - 1, k, eps), U)
        B = zf.matmul(zf.matmul(L, D), U)
        assert B == zf.make_Bn(n, p, eps)
        assert sum(1 for row in B for x in row if x != 0) == 3 * n - 1


def test_theorem2_discriminant_factorization():
    for s in [Q(1, 5), Q(2, 5), Q(1, 2), Q(3, 4)]:
        p = Q(1) - s * s
        for t in [Q(1, 2), Q(2), Q(5, 2), Q(7)]:
            a = -2 * s * s * p * p
            b = 2 * ((s * s + 1) ** 2 * t - s * s * p * p * t * t - 1)
            c = -2 * t * t
            disc = b * b - 4 * a * c
            factored = (
                4
                * ((1 - s) ** 2 * t - 1)
                * ((1 + s) ** 2 * t - 1)
                * (s * s * (1 - s) ** 2 * t - 1)
                * (s * s * (1 + s) ** 2 * t - 1)
            )
            assert disc == factored
            for d3 in [Q(1, 3), Q(2), Q(11, 4)]:
                S = [
                    [Q(2), Q(1) + p * t, p * p * d3],
                    [Q(1) + p * t, 2 * t, t + p * d3],
                    [p * p * d3, t + p * d3, 2 * d3],
                ]
                assert zf.det_exact(S) == a * d3 * d3 + b * d3 + c


def test_theorem2_two_parameter_and_A0_squared():
    for s1 in [Q(1, 5), Q(2, 5), Q(1, 2), Q(3, 4)]:
        p1 = Q(1) - s1 * s1
        for s2 in [Q(1, 4), Q(1, 2), Q(3, 5), Q(4, 5)]:
            p2 = Q(1) - s2 * s2
            A0 = [
                [Q(1), Q(1), Q(0)],
                [p1, Q(1), Q(1)],
                [p1 * p2, p2, Q(1)],
            ]
            A02 = zf.matmul(A0, A0)
            expected_A02 = [
                [1 + p1, Q(2), Q(1)],
                [p1 * (2 + p2), 1 + p1 + p2, Q(2)],
                [3 * p1 * p2, p2 * (2 + p1), 1 + p2],
            ]
            assert A02 == expected_A02
            ok_stp, _, cnt = zf.check_stp(A02)
            assert ok_stp and cnt == 19
            assert zf.det_exact(A02) == (1 - p1) ** 2 * (1 - p2) ** 2

            # Verify exact nine 2x2 minors of A_0(p1, p2)^2
            expected_2x2 = {
                ((0, 1), (0, 1)): (1 - p1) * (1 + p2 - p1),
                ((0, 1), (0, 2)): 2 - p1 * p2,
                ((0, 1), (1, 2)): 3 - p1 - p2,
                ((0, 2), (0, 1)): p2 * (2 - p1) * (1 - p1),
                ((0, 2), (0, 2)): 1 + p1 + p2 - 2 * p1 * p2,
                ((0, 2), (1, 2)): 2 - p1 * p2,
                ((1, 2), (0, 1)): p1 * p2 * (1 - p1) * (1 - p2),
                ((1, 2), (0, 2)): p1 * (2 - p2) * (1 - p2),
                ((1, 2), (1, 2)): (1 - p2) * (1 + p1 - p2),
            }
            for (rows, cols), val in expected_2x2.items():
                assert zf.det_exact(zf.submatrix(A02, rows, cols)) == val
                assert val > 0

            # Verify two-parameter explicit D(s1, s2) whenever (1 + s1)(1 + s2) > 2
            if (1 + s1) * (1 + s2) > 2:
                t0 = Q(1) / (s2 * p1)
                d0 = (s1 * s1 * (1 + s2) ** 2 + (1 - s2) ** 2) / (
                    2 * s1 * s1 * s2 * p1 * p2 * p2
                )
                lpm = zf.leading_principal_minors(zf.lyap_sym(A0, [Q(1), t0, d0]))
                fac1 = (1 + s1) - s2 * (1 - s1)
                fac2 = (1 + s1) * (1 + s2) - 2
                assert lpm == [
                    Q(2),
                    fac1 * fac2 / (s2 * s2 * p1),
                    (fac1 * fac2) ** 2 / (2 * s1 * s1 * s2 * s2 * p1 * p1 * p2 * p2),
                ]
                assert all(x > 0 for x in lpm)
            elif (1 + s1) * (1 + s2) < 2:
                # Verify trailing 2x2 minor negativity at boundary t = t_+, d3 = t_+ / (p2 * s1)
                t_plus = Q(1) / ((1 - s1) ** 2)
                d_edge = t_plus / (p2 * s1)
                trailing = 4 * t_plus * d_edge - (t_plus + p2 * d_edge) ** 2
                expected_tr = (
                    t_plus * t_plus
                    * ((1 + s1) * (1 + s2) - 2)
                    * (s2 * (1 + s1) + 1 - s1)
                    / (p2 * s1 * s1)
                )
                assert trailing == expected_tr and trailing < 0


def test_theorem4b_sharp_within_stp3():
    # For eps = 1/100, s1 = eps, s2 = 1 - 2*eps: (1+s1)(1+s2) = 2 - 2*eps^2 < 2
    # while p1 + p2 = (1 - s1^2) + (1 - s2^2) = 1 + 4*eps - 5*eps^2 < 1.04
    for eps in [Q(1, 20), Q(1, 100), Q(1, 1000)]:
        s1 = eps
        s2 = Q(1) - 2 * eps
        assert (1 + s1) * (1 + s2) == 2 - 2 * eps * eps
        assert (1 + s1) * (1 + s2) < 2
        p1 = Q(1) - s1 * s1
        p2 = Q(1) - s2 * s2
        assert p1 + p2 == 1 + 4 * eps - 5 * eps * eps
