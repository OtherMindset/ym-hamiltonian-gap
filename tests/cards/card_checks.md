# Card: checks written by the authors (`src/cells/check_small.py`, `src/cells/verifier/`, `src/levels/checks/`)

None of these is on the certified chain; each tests one step by other means. All were written by the session that
wrote the step it tests.

| program | what it tests | how | needs | run for this repository? |
|---|---|---|---|---|
| `src/cells/check_small.py name j ...` | enclosures of `rig.cpp` (N, D, W inside, V below its bound) | expands a stored trial vector (`vec/<name>.vec`) to all configurations without symmetry; N and D in exact rationals, W and V in 200-bit Arb balls, with a separately written matrix element | python-flint; a trial vector from `./run_chain.sh en_small` | see REPRODUCE.md section 7 |
| `src/cells/verifier/verify_all.py` (run through `runall.py all_1.txt all_2.txt`) | the propagation for the 38 cells of [0, 0.475], free rectangles | separately written condensed program (one T0, fewer rules, own tail constants) on reduced plain-text inputs; prints gap >= 0.0179 | python-flint | original output in `out_all.txt`; the public table's runner matched it |
| `src/cells/verifier/verify_cell.py` (through `runv.py data_15.txt`) | one cell | as above | python-flint | original output `out_15.txt` |
| `src/cells/verifier/make_all.py`, `make_data.py` | write the reduced inputs from the level tables and energies | rounds outwards to 11 decimals and checks the rounding with rationals | python-flint (imports `cell.py`) | not rerun |
| `src/levels/checks/runner_head.py`, `runner_head2.py` with `mk_runner.py`, `mk_runner2.py` | level tables, second implementation | no directed rounding: M and V rounded to integers, V^T V and MV as exact integer matrix products (`fmpz_mat`) | python-flint | not rerun; the author reports 65 of 96 tables recertified |
| `src/levels/checks/break_test.py` | `ver.c` | random instances against 300-bit arithmetic with perturbed eigenvectors | python-flint, compiled `ver` | not rerun |
| `src/levels/checks/cmp_h3.py` | integer tables of `gen.py` against H3's generator | entry by entry (sign, numerator, denominator) | numpy | not rerun |

A check written by the author of the step is weaker than one written by somebody else; the checks of session R2
(REPRODUCE.md section 7) are by another session of the same model family.
