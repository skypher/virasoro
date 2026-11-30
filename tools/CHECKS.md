# What the scripts of `paper.tex` check

The proofs use no computer calculation.  The scripts recompute, in exact
arithmetic, the following examples and coefficients of the colliding-poles
paper (`paper.tex`).  The Part I scripts listed in `AUDIT_MANIFEST.md`
(commands, dependencies and hashes) are also the ancillary files of the arXiv
version; the others are in the repository only.

- **Comparison with Stocco's expressions** (introduction):
  `tools/audit_stocco_comparison.py`.
- **Ising norms** gamma of Proposition 10.1 at N = 7 and N = 10, against direct
  PBW evaluations; the double-pole coefficient by Shapovalov inversion at
  N = 7, and at N = 10 with `make check-long`, not at N = 11; the Ising norms at
  levels ten and eleven from the layer formula.
- **Examples after Theorems 7.3 and 12.6** (`tools/check_c0_level5_example.py`):
  the two poles in t, their cancellation and both collision moments.  With the
  option `--torus-direct` it compares both torus moments with Shapovalov
  inversion at N = 5, and it compares both sphere moments with exact sphere
  blocks at three choices of rational external weights.
- **Lee-Yang example in Section 9**, by Shapovalov inversion up to level four:
  `tools/check_leeyang_level4_example.py`.
- **Coefficient of d^(k+1) at d = 0** mentioned in Section 9
  (`tools/check_d0_coefficient.cpp`): it is nonzero on every strict two-vector
  level with p, p' <= 13 and k <= 3.
- **Proposition 9.1**: `tools/audit_top_layer.py` and
  `tools/audit_layer_coefficients.py` against the generic recursion;
  `tools/check_prop91.py` checks the formula for one label and the two cases of
  the proof in Section 9 (2689 labels and 1004 top values in the minimal models
  with 2 <= p <= 6 and 2 <= p' <= 8).
- **Case 3 example in Appendix B** (`tools/check_case3_example.py`): the 3-adic
  valuations of the norm ratios and of H_6 and H_2 at d_1 and d_2 for
  (p, p') = (7, 9), the blocks both by the truncated recursion and by Shapovalov
  inversion, X_1 and v_3(H_rat - 1) = 3; with `--search`, the levels with equal valuations at
  d_1 for p <= 13, p' <= 33, k <= 2 and max(M^+, M^-) <= 14.
- **Example in Appendix A** (the coefficient [T^0 Y^1]) and the 5-adic count in
  the Lee-Yang example: `tools/check_worked_levels.py`.
- **Recursion of Theorem 7.14** (`tools/fixed_charge/fixed_charge_recursion.py`),
  run from H_0 = 1 with only the chain values and the fixed-charge coefficients
  already computed; for the tested charges and levels it compares every
  principal part at every Kac weight with Theorem 7.3 (torus) or Theorem 12.6
  (sphere), and with the option `--check-cut` it checks the identity of
  Lemma 7.10 exactly.
- **Cutting identities of Sections 8.1 and 8.2** (`tools/check_chain_cuts.py`):
  (8.2) to (8.5) and the recursions in the proofs of Theorems 8.8 and 8.11(ii),
  from the leading residues at d = 3/7, for 800 node pairs at interior weights of
  five minimal models and 285 at boundary weights of four (8600 chain cuts).
- **Sections 8.1 and 8.2** (`tools/fixed_charge/`): the formula of Theorem 8.8
  against the recursion of Lemma 8.7(i) for bases of layer at most 7 and
  D <= 9; Theorem 8.8 and Theorem 8.11(i),(ii) against the chain functions of
  the script above in six and three minimal models; Theorem 8.11(iii) against
  Shapovalov inversion at c = 0 (two boundary weights, through levels 8 and 9);
  Corollary 7.16 against Shapovalov inversion at c = 0 and at (p, p') = (2, 5).
- **Sphere confluence of Part II** (`sphere/tools/`), through level seven for
  (p, p') = (2, 3), (2, 5), (3, 4) and through level three at b*^2 = sqrt(2),
  including the c = 0 level-five coefficient (Ribault, arXiv:1809.03722,
  (3.24)), the Ising norm gamma = -700700, and selected sharpness witnesses
  through shifted degree four.
