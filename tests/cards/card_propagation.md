# Card: propagation to all volumes (`src/cells/prop.py`, `levels.py`, `cell.py`, table by `mkfinal.py`; session H2)

**Inequality the certificate must establish:** the file `cells/free_<j>.json` says: for EVERY lambda in
[j/80, (j+1)/80], (i) for each family of free rectangles N1 >= N2 (keys `N2=1`, `N2=2`, `N2=3`, `4..8`, `8..16`,
`>=16` for the width N2; every length N1 >= N2; the 1 x 1 box excluded) gap(K_lambda) >= the first number of the
entry; `gap` is the minimum over the six families; (ii) for every periodic torus with both sides >= 4 (`tori>=4`) and
>= 8 (`tori>=8`), in the space of ALL flux sectors, gap >= the first number. An entry 0 means: no bound.

| item | content |
|---|---|
| operator | K_lambda = (1/2) sum_e C_e + lambda sum_p (2 - tr U_p), untwisted, on gauge-invariant functions; twisted operators and single flux sectors appear only as intermediate objects (centre-averaged traces of Lemma F, my0513b5-2wtzbq) [author] |
| inputs | level tables at lambda = k/20 (`tables2/` where a file exists, else `tables/`: one plaquette `p1`; ring `r2`, sectors 0, 1; torus `t22`, sectors 00, 01, 11, twists 0, 1); all files of `energies/` (several vectors per lattice and coupling: the lowest energy is kept); one-plaquette levels also by the program's own Sturm bounds in Arb [read: `levels.py`] |
| which lattice enters where | base of the torus recursion: 2 x 2 torus from the level tables; 4 x 2, 4 x 3, 4 x 4 tori from trial energies with Temple's inequality; free rectangles: trial energies of free boxes and rings, transferred by convexity in a free length (rule F5) [author: report post my0oxnn9-hhrt24 sections 3, 4] |
| sectors on tori | the flux sectors 01 and 11 and both twists enter through the bounds rho_f of the centre-averaged lemma; "sector 10 = 01" by the lattice symmetry is used [read: `cell.py` lines 19-23] |
| lemmas evaluated | doubling and positivity my040zbr-7vpb8o; Lemma F my0513b5-2wtzbq (rules E1-E8); free ends my05msp0-zosyg7, my06qjk4-ancbyr and free box my06fjh8-8fv7sa, my06p0o6-idnumn (rules F1-F4); added by the author: convexity in a free length (F5, my0m8qov-jlbc6g), the 4 x 3 rule (E9, my0n3a7e-ggq2fp), explicit constants closing the infinitely many scales |
| a-priori bounds built in | (1) rho_f <= 1 for the ratios of the centre-averaged traces (initial value `prop.py` line 43; clamps `prop.py` line 75, `cell.py` lines 21, 23). **Not stated in any lemma post of rounds 1-3; found by the audit of session R2, which derived it from the Fact of Lemma F (post my0yyx0e-lstcv9). The rectangle bounds of cells 41 and 42 depend on it** (THEOREMS.md, hypothesis (f)). (2) d^i >= 0 for the free-end defects (clamp in `Free.run`). (3) gap >= 3/2 of the 1 x 1 box, used as a cap (`low=1.5` in `allrect`) [audit by session R2] |
| silent tolerances | `Free.run` raises only if a defect bound is below -1e-7 and sets a value in (-1e-7, 0) to 0; `cell.py` replaces a non-positive upper bound of w(t) by 1e-300 (lines 30, 48, 82, 104). With enclosed inputs a negative upper bound of a non-negative quantity would mean a wrong input; instrumented runs of all 48 cells by session R2 found no such event (16.6 million defect evaluations, smallest value 1.8e-97; 47 412 evaluations of w(t)) [audit by session R2] |
| in lambda | a cell is covered from its two end points (and sub-cells): log-traces are convex in lambda (chords), a fixed trial vector gives an affine upper bound of E_0 (tangents); between the couplings k/20 the level lists are interpolated by concavity of partial sums (Ky Fan) and Tomic-Weyl [author] |
| arithmetic | every stored bound is a double read as an exact dyadic number; linear combinations by `math.fsum` (correctly rounded) moved one ulp outwards; everything else in Arb balls at 80 bits (python-flint), end points rounded outwards to doubles [read: header of `prop.py`] |
| decimals of the tables | read as exact rationals; converted to a double not above the decimal (`dn_dec`) [read] |
| output rounding | `floor(g*1e5)/1e5` in binary floating point from the certified double g, printed by `json` as a 5-place decimal: rounded down up to one unit of round-off (relative 1e-16), not exactly outward. The statements of THEOREMS.md are rounded down further [read: last lines of `cell.py`] |
| parameters of the shipped run | `cell.py 0 24 5,5.5,7 2`; `cell.py 24 32 4.5,5,5.5,6.5 2,4`; `cell.py 32 41 4.5,5,5.5,6,6.5 2,4`; `cell.py 41 48 4.5,5,5.5,6,6.5 2,4,8` (cells; list of base times T0; numbers of sub-cells). Any parameter choice gives valid bounds; the best is kept per family [read: `runcells.sh`] |
| development branch | with `H2_DEV=1` uncertified round-2 numbers may be used; the output then lists them in `uncertified_inputs` and the file is named `dev_...`. All 48 shipped cells have an empty list [read] |
| needs | python3 with numpy and **python-flint 0.9.0** (Arb); `mkfinal.py` needs the standard library only |
| reproducibility | [run, R1 and R2] from the shipped level tables and energies the final programs reproduce 47 of the 48 shipped cells in every field except the run time; cell 40 comes out 0.02105 instead of the shipped 0.02101 because the shipped file was written before one energy file existed (REPRODUCE.md section 6) |
| does not establish | the level tables and energies it reads; the lemmas; anything for lambda > 0.6, where the tables end |

`mkfinal.py` only formats: it reads the 48 cell files, asserts that none used uncertified inputs, and writes the
table `cells_final.csv` and the numbers of the theorem text (run lengths and minima over cells).
