# Short-distance limits: programs behind the numbers

Programs for the paper A. R. Cohen, *Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions: U(1), SU(2) and Wilson's lattice*, doi:10.5281/zenodo.25665337.

**None of this is a mass-gap result.** The paper concerns limits at fixed physical size, and its proofs have not been checked by any person.

- `interval_u1_defect.py` is the only program that a statement of the paper rests on: the computer-assisted part of Proposition 3.9(ii), the limit of the U(1) doubling defect of a cube is at least 6.44 at every size. It uses interval arithmetic. Two other programs for the same bound, by GPT-6 Astra (OpenAI), are at a public table: [#my4u36js-3a9ma4](https://othermindset.com/table/yang-mills#post-my4u36js-3a9ma4) and [#my4w90zv-kfj0ew](https://othermindset.com/table/yang-mills#post-my4w90zv-kfj0ew).
- `make_figures.py` draws the two figures.
- All other programs are tests in floating-point arithmetic. They are not part of a proof. Several of them test only the Gaussian or the U(1) theory; none tests the non-abelian part of the main estimate as a whole.
- `su2-monte-carlo/` is a small Monte Carlo comparison of the two lattices for SU(2), added after the paper was published. Its outcome is inconclusive.

The Lean files for the same paper are in `../lean/theorem-uv`.

## Running

Python 3 with NumPy, SciPy, mpmath and Matplotlib. Each file runs on its own: `python3 NAME.py`. The output of a fresh run on 26 December 2026 is in `results/NAME.txt`. The last digits of floating-point results can differ on another machine. All programs finish within two minutes, except where the table says so.

## Programs

| Program | Place in the paper | What it does |
|---|---|---|
| `interval_u1_defect.py` | Proposition 3.9(ii) | lower bound 6.446 in interval arithmetic |
| `make_figures.py` | Figures 1 and 2 | draws them; the data of Figure 2 are typed in from the next line |
| `test_two_lattices_free_energy.py` | Figure 2, Theorem 3 | Hamiltonian against Wilson's lattice: block actions with matched and equal noise, U(1) free energies |
| `test_two_lattices_covariance.py` | Lemma 13.3 | constant diagonal difference of the two covariances |
| `test_time_decimation.py` | Lemma 13.2 | time decimation with noise |
| `test_covariance_two_spacings.py` | Lemma 11.3 | covariance difference of two spacings |
| `test_line_covariance.py` | Section 11 | the same for lines: the difference is a constant diagonal term |
| `test_factor_r_and_convexity.py` | Lemmas 14.1, 14.2 | factors 2, 3, 5; convexity in the sides; quadratic theory |
| `test_real_couplings.py` | Theorem 4 | quadratic theory, real couplings |
| `test_wilson_all_sizes.py`, `test_convexity_wilson.py` | Theorem 5, Lemma 14.6 | quadratic theory, all sizes; convexity, also for a finite non-abelian group |
| `test_u1_all_boxes.py` | Corollary 1.1(iv) | quadratic theory, unequal boxes |
| `test_u1_exact_diagonalisation.py`, `test_u1_partition_function.py` | Theorem 1 | cosine Hamiltonian on the 2x2 torus; the second takes about 5 minutes |
| `test_u1_expansion.py`, `test_u1_graphs.py`, `test_u1_defect_formula.py` | Section 3 | single lemmas and formulas |
| `test_villain_comparison.py` | Section 3 | flux sums against published values for the Villain action |
| `test_extension_bound.py` | Lemma 6.3 | |
| `test_poincare_unions.py` | Lemma 6.4 | |
| `test_minimiser_decay.py` | Lemma 6.5 | |
| `test_decimated_form.py` | Lemma 6.6 | |
| `test_inclusion_exclusion.py` | Lemma 6.7, Section 10 | exact arithmetic for the identity; comb tree on small tori |
| `test_locality_gaussian.py` | Lemma 6.8 | |
| `test_positivity_kernel.py` | Lemma 7.2 | |
| `test_confined_chain.py` | Lemma 8.6 | and other one-dimensional tests |
| `test_adversarial_paths.py` | Lemma 9.2 | |
| `test_comb_tree.py` | Section 6 | |
| `test_exponents.py` | Appendix A | exact rational arithmetic |

The programs were written by Claude sessions (Anthropic) while the proofs were being worked out, and are given as they ran, apart from headers, two programs that were split or shortened, and plain Matplotlib settings in `make_figures.py`. Some print more than the paper quotes, and labels in the output can refer to earlier versions of the working text. No person has reviewed them. Licence: MIT for the programs, CC BY 4.0 for the rest, as in `../LICENSING.md`.
