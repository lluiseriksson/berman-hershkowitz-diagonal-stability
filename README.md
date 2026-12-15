# Resolution of the Berman-Hershkowitz Diagonal Stability Problem for Oscillatory and Strictly Totally Positive Matrices

Author: **Lluis Eriksson**
License: **MIT**

This repository contains the manuscript and full five-layer formal and computational verification for the complete resolution of the 1983 open problem of Berman and Hershkowitz (highlighted in Kushel's 2019 *SIAM Review* survey): *Are oscillatory or strictly totally positive matrices diagonally stable?*

## Summary of Main Results

1. **Complete dimensional resolution and classification of $A_m$ (Theorem 1):** Every $2 \times 2$ oscillatory matrix is diagonally stable, whereas for every $n \ge 3$ diagonal stability fails on a nonempty open cone inside $\operatorname{STP}_n \subset \operatorname{OSC}_n$. The single-digit integer $\operatorname{STP}_3$ Toeplitz family $A_m$ ($m \ge 3$, $\det A_m = 1$) is diagonally stable if and only if $m \in \{3, 4, 5\}$.
2. **Exact algebraic phase transition (Theorem 2):** The oscillatory Hessenberg-Toeplitz family $A_0(p)$ ($p \in (0, 1)$) is diagonally stable if and only if $0 < p < p^* = 2\sqrt{2} - 2 \approx 0.8284271247461901$.
3. **Sharp sparsity dichotomy (Theorem 3):** Every oscillatory $n \times n$ matrix with at most $3n - 2$ nonzeros is tridiagonal and diagonally stable; for every $n \ge 3$, an explicit factored oscillatory matrix $B_n$ has exactly $3n - 1$ nonzeros and is not diagonally stable.
4. **Refutation across all classical $\operatorname{STP}_n$ families (Theorem 4):** Explicit non-diagonally-stable $\operatorname{STP}_n$ matrices exist for every $n \ge 3$ in the Toeplitz, Cauchy, and Vandermonde (exponential-kernel) classes.
5. **Sufficient conditions (Theorem 5):** Nonsingular diagonally symmetrizable $\operatorname{TN}_n$ matrices are always diagonally stable, and entrywise positive matrices satisfying $a_{ij} a_{i+1,j+1} \ge \lambda a_{i,j+1} a_{i+1,j}$ are both $\operatorname{STP}_n$ and diagonally stable for sharp $\lambda = 2$ ($n = 3$) and for $\lambda \ge \lambda_{\mathrm{univ}} \approx 4.8105828063137565$ (all $n \ge 2$).

## Repository Structure

* `paper/main.tex` and `paper/main.pdf`: Full self-contained manuscript.
* `verify/verify_zero_float.py`: Exact rational verifier with AST invariant `(0, 0, 0)`.
* `verify/hp_check.py`: Independent 55-digit `mpmath` verifier.
* `tests/test_all.py`: `pytest -W error` test suite including adversarial negative controls.
* `scripts/check_tex_constants.py`: Digit-for-digit sync audit between `paper/main.tex` and the verification suite.
* `lean/BermanHershkowitz.lean` and `lean/AuditAxioms.lean`: Constructive Lean 4.36.0 (`Init`-only, `-DwarningAsError=true`) formalization of 15 core theorems using axioms at most `{propext, Quot.sound}`.

## Reproducing All Checks

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -W error -v
python3 scripts/check_tex_constants.py
cd lean && lake build && lake env lean AuditAxioms.lean
```
