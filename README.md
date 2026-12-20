# Complete Classification of 3-Permutation Numerical Semigroups

Unconditional proof of Simone Ugolini's 2016 conjecture (arXiv:1609.01133v2): every 3-permutation numerical semigroup of multiplicity at least 12 belongs to a unique one of the 16 families `H_{1,k}` through `H_{16,k}`, together with the complete classification of all 22 examples of multiplicity at most 11 (`N = <1, 2, 3> = H_{2,0}`, `<2, 3> = <2, 3, 4> = H_{7,0}`, and 20 minimally 3-generated examples with `3 <= a <= 11`, pinpointing `<11, 13, 21>` with exact conductor `c = 63` as the unique example outside all 16 family formulas for all `k >= 0`).

Author: Lluis Eriksson

## Verification Layers

1. `lean/Ugolini3Perm.lean`: Pure-`Init` Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`, zero Mathlib, zero `native_decide`, 111 kernel-checked theorems: 44 Stage 1 leaves, 10 Stage 3 subintervals, 3 gluing/parity theorems, 26 `pos0_div3_*` identities, 26 `res_coll_*` identities, and 2 theorems for `<11, 13, 21>` including exact conductor `c = 63`). Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
2. `verify/verify_zero_float.py`: exact `int` / `fractions.Fraction` verifier with AST signature `(0, 0, 0)` (re-verifies all 44 leaves and splitting trees, 135 Stage 2 tie-line dispositions, 73 candidate 0D points, 10 Stage 3 intervals, 35 gluing checks, and 1,456 concrete subcase checks).
3. `tests/test_ugolini.py`: `pytest -W error` test suite (8 tests, including Apéry sufficiency checks on the first four members of all 16 families and enumeration of the 20 minimally 3-generated examples with `3 <= a <= 11`).
4. `verify/mpmath_crosscheck.py`: 55-decimal-digit numerical diagnostic cross-check of partition areas and interval lengths (not part of the proof logic).
5. `verify/check_tex_parity.py`: checks exact table cells and numerical counts in `paper/main.tex` against `certs/ugolini_cert.json` and `lean/Ugolini3Perm.lean`.
