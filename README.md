# Resolution of the Berman-Hershkowitz Diagonal Stability Problem for Oscillatory and Strictly Totally Positive Matrices

Author: **Lluis Eriksson**
License: **MIT**

This repository contains the manuscript and four automated verification layers for the complete resolution of the 1983 open problem of Berman and Hershkowitz (highlighted in Kushel's 2019 *SIAM Review* survey): *Are oscillatory or strictly totally positive matrices diagonally stable?*

## Summary of Main Results

1. **Complete dimensional resolution and classification of $A_m$ (Theorem 1):** Every $2 \times 2$ oscillatory matrix is diagonally stable, whereas for every $n \ge 3$ diagonal stability fails on a nonempty open cone inside $\operatorname{STP}_n \subset \operatorname{OSC}_n$. The integer $\operatorname{STP}_3$ Toeplitz family $A_m$ ($m \ge 3$, single-digit for $3 \le m \le 9$, $\det A_m = 1$) is diagonally stable if and only if $m \in \{3, 4, 5\}$.
2. **Exact two-parameter algebraic phase transition (Theorem 2):** The oscillatory Hessenberg family $A_0(p_1, p_2)$ ($(p_1, p_2) \in (0, 1)^2$) is diagonally stable if and only if $(1 + \sqrt{1 - p_1})(1 + \sqrt{1 - p_2}) > 2$ (specializing at $p_1 = p_2 = p$ to $0 < p < p^* = 2\sqrt{2} - 2 \approx 0.8284271247461901$), and fails even diagonal semistability whenever $(1 + \sqrt{1 - p_1})(1 + \sqrt{1 - p_2}) < 2$.
3. **Sharp sparsity dichotomy and structured $\operatorname{STP}_n$ witnesses (Proposition 3):** Every oscillatory $n \times n$ matrix with at most $3n - 2$ nonzeros is tridiagonal and diagonally stable, while explicit factored oscillatory matrices $B_n$ with $3n - 1$ nonzeros fail diagonal stability for all $n \ge 3$. Non-diagonally-stable $\operatorname{STP}_n$ matrices also occur for every $n \ge 3$ in the Toeplitz, Cauchy, and Vandermonde (exponential-kernel) classes.
4. **Sharp sufficient conditions (Theorem 4):** Nonsingular diagonally symmetrizable $\operatorname{TN}_n$ matrices are always diagonally stable. Within $\operatorname{OSC}_3$ and $\operatorname{STP}_3$, $\frac{a_{12}a_{21}}{a_{11}a_{22}} + \frac{a_{23}a_{32}}{a_{22}a_{33}} \le 1$ guarantees diagonal stability and the constant $1$ is sharp within $\operatorname{STP}_3$ (yielding also the sharp contiguous ratio bound $\lambda = 2$ in $\mathbb{R}_{>0}^{3 \times 3}$). For all $n \ge 2$, contiguous $2 \times 2$ ratios $\ge \lambda_{\mathrm{univ}} \approx 4.8105828063137565$ guarantee both $\operatorname{STP}_n$ and diagonal stability.

## Repository Structure

* `paper/main.tex` and `paper/main.pdf`: Full self-contained manuscript.
* `verify/verify_zero_float.py`: Exact rational verifier with AST invariant `(0, 0, 0)`.
* `verify/hp_check.py`: Independent 55-digit `mpmath` verifier.
* `tests/test_all.py`: `pytest -W error` test suite including adversarial negative controls and exact two-parameter checks.
* `scripts/check_tex_constants.py`: Digit-for-digit sync audit between `paper/main.tex` and the verification suite.
* `lean/BermanHershkowitz.lean` and `lean/AuditAxioms.lean`: Constructive Lean 4.36.0 (`Init`-only, `-DwarningAsError=true`) formalization of 16 finite algebraic theorems and exact certificates using axioms at most `{propext, Quot.sound}`.

## Reproducing All Checks

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
python3 -m pytest -W error -v
python3 scripts/check_tex_constants.py
cd lean && lake build && lake env lean AuditAxioms.lean
```
