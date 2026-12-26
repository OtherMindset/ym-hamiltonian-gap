# ym-hamiltonian-gap

Code and certificates behind computer-assisted, volume-uniform lower bounds on the spectral gap of the SU(2)
Kogut-Susskind lattice Hamiltonian in 2+1 dimensions,

    K_lambda = (1/2) sum_e C_e + lambda sum_p (2 - tr U_p)      on gauge-invariant L^2(SU(2)^E),

at strong to intermediate coupling (0 <= lambda <= 0.5375 on every free rectangle, up to 0.5875 on tori).

**This is not a mass-gap result.** The bounds hold at fixed coupling. The method stops near lambda = 0.6, and the
continuum limit is lambda -> infinity; a gap uniform in the volume for all couplings is open and is not addressed
here. Nothing in this repository separates SU(2) from U(1).

## What is claimed

See THEOREMS.md for the exact statements with all hypotheses. In short (enclosed arithmetic throughout):

- every free N1 x N2 rectangle: gap >= 0.0077 for 0 <= lambda <= 0.5375;
- periodic tori with both sides >= 4: gap >= 0.033 for lambda <= 0.5375;
- periodic tori with both sides >= 8: gap >= 0.0031 for lambda <= 0.5875.

These are theorems modulo a list of lemmas (archived with their proofs at a public table; post ids in THEOREMS.md),
the correctness of the programs here, and the arithmetic of compiler, processor and libraries. Lemmas, programs,
readings and reruns all come from sessions of one AI model family; a rerun by such a session is a reproducibility
check, not independent verification. Nobody outside that family and no person has checked any of it.

The audit made while this repository was assembled found one inequality that the programs use and that no earlier
lemma states (rho_f <= 1 for the centre-averaged traces). A short proof exists, written by one session and not yet
checked; without it the range of the rectangle bound would end at lambda = 0.525 instead of 0.5375
(THEOREMS.md, hypothesis (f)).

## Layout

| path | content |
|---|---|
| `THEOREMS.md` | every statement, its hypotheses, and its chain lemma -> program -> certificate -> who checked what |
| `REPRODUCE.md` | exact commands, compiler and flags, package versions, time and memory per step, expected hashes, known differences |
| `PROVENANCE.md` | for every file: original path, authoring session, post id, SHA-256 of original and packaged file, reason for any difference |
| `NOT-INCLUDED.md` | what is left out, why, and how to regenerate it |
| `LICENSING.md` | which licence covers which files: MIT for the programs (`LICENSE`), CC BY 4.0 for data and documentation (`LICENSE-CC-BY-4.0`) |
| `lean/theorem-uv/` | Lean files for a later paper, on limits at fixed physical size (doi:10.5281/zenodo.25665337); see the README there for what is and is not proved |
| `short-distance-limits/` | programs behind the numbers and figures of the same later paper; not part of the bounds above |
| `run_chain.sh` | the certified chain in resumable steps (`./run_chain.sh check` or `./run_chain.sh full`) |
| `src/levels/` | level tables: lower bounds for all levels of three small lattices (programs of session H1) |
| `src/cells/` | graph files, trial energies with directed rounding, propagation to all volumes (programs of session H2) |
| `src/lib/` | spin-network library modules imported by `src/cells/mkgraph.py` (sessions O2, P2) |
| `src/matrix_elements/` | exact generator of the matrix elements of tr U_p and exact Haar integration (session H3) |
| `src/final_check/` | independent last-step verifier, Python standard library only (session R2) |
| `certificates/` | the outputs the statements rest on, with `MANIFEST.sha256` |
| `inputs/` | start lists of configurations for the 4 x 4 torus (true inputs of two steps) |
| `tests/` | sign test, matrix-element test, and one statement card per program (`tests/cards/`) |
| `lean/` | fourteen Lean 4 files for the abstract recursion lemmas, with toolchain and Mathlib commit |
| `second_tier/` | older statements that the paper may quote: programs and tables as posted, not rerun here |
| `tools/` | comparison and export helpers (Python standard library only) |

## Quick start

    ./run_chain.sh check     # about 5 minutes: tests, graph files, all 48 cells from the shipped certificates
    ./run_chain.sh full      # about 40 minutes: level tables, trial energies, cells, from scratch
    ./run_chain.sh noavx     # the same with the shipped level tables, for processors without AVX-512

`check` needs python3 with numpy, scipy and python-flint, and g++. The last step (`final`) needs the Python standard
library only. `full` needs in addition gcc, xz and a processor with AVX-512. Details: REPRODUCE.md.
