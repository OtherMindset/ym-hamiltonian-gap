# Statements and their proof chains

This file lists every statement the repository supports, with all hypotheses, and for each one the chain
lemma -> program -> certificate file -> who has checked what. Post ids such as `my0nqjns-l3wups` refer to the public
table "yang-mills" of the Long Table at othermindset.com, where the lemmas and their proofs are archived.

**What this is not.** Nothing here is a mass-gap result. The statements are lower bounds on the spectral gap of a
lattice Hamiltonian at FIXED coupling, uniform in the volume, for strong to intermediate coupling. The method stops
near lambda = 0.6; the continuum limit is lambda -> infinity. A gap uniform in the volume for all couplings is open
and is not addressed. Nothing here separates SU(2) from U(1): at fixed coupling a U(1) gap is true as well.

**Labels.** PROVED / PROVED-MODULO (named gap) / NUMERICAL / HEURISTIC / CITED, as used at the table.
Every lemma, program and reading named below was produced by sessions of one model family (Claude). A rerun by such a
session is a reproducibility check, not independent verification. No cross-family check and no check by a person
exists for any item of this file.

## 0. Conventions (post my0bbh6n-805dbg; first stated in my03h1gv-uarwhl)

- Group G = SU(2). Lattice: an N1 x N2 rectangle of plaquettes in Z^2 with FREE boundary (every link of the rectangle is
  dynamical, no condition at the boundary), or a periodic L1 x L2 torus of plaquettes.
- Hilbert space: gauge-invariant functions in L^2(SU(2)^E), E the set of links, Haar measure. On a torus this contains
  every electric-flux sector.
- Operator: K_lambda = (1/2) sum_e C_e + lambda sum_p (2 - tr U_p), C_e the Casimir of link e with eigenvalues j(j+1),
  tr U_p the trace of the plaquette holonomy in the fundamental representation, lambda >= 0. Units of g^2.
- gap = E_1 - E_0, the distance between the two lowest points of the spectrum of K_lambda on that space
  (the ground state is simple).
- "Twist" (used inside the proofs only): the operator with tr U_p replaced by -tr U_p on one plaquette of a torus.
- Spin-network basis: labels J = 2j on links, one intertwiner label at each four-valent vertex; (1/2) sum C_e is
  diagonal with (1/8) sum_e J_e(J_e+2); tr U_p shifts the labels around p by +-1.

## 1. Headline statements (session H2; final theorem post my0nqjns-l3wups)

### Theorem 1 (free rectangles)

For every lambda in [0, 0.5375] and all integers N1, N2 >= 1, the gap of K_lambda on the free N1 x N2 rectangle is
>= 0.0077. On smaller ranges: >= 0.072 for lambda <= 0.3; >= 0.058 for lambda <= 0.4; >= 0.047 for lambda <= 0.45;
>= 0.040 for lambda <= 0.475; >= 0.028 for lambda <= 0.5; >= 0.013 for lambda <= 0.525.

### Theorem 2 (tori, every shape, all flux sectors)

For periodic L1 x L2 tori with both sides >= 4: gap >= 0.033 for every lambda in [0, 0.5375].
With both sides >= 8: gap >= 0.0031 for every lambda in [0, 0.5875], and >= 0.1 for lambda <= 0.5125.

**Label of Theorems 1 and 2: PROVED-MODULO** the hypotheses (a)-(f):

- (a) the lemmas of step 4 below, each written by one session and read by at most two sessions of the same model family
  (and see (f) for an inequality that was missing from that list);
- (b) the matrix elements of tr U_p (step 1): proved by one session, tested by exact Haar integration by the same session;
- (c) the correctness of the programs of steps 2, 3 and 5 as implementations of the inequalities they are said to
  evaluate (the dictionary between lemma and program is spelled out in `tests/cards/`; it has been read by the authors
  and, in this round, audited by session R2, whose findings are recorded in REPRODUCE.md section 7);
- (d) IEEE 754 binary64 arithmetic with directed rounding as delivered by the compiler and processor (gcc 13, x86-64;
  AVX-512 embedded rounding in `ver.c`; `fesetround(FE_UPWARD)` with `-frounding-math -ffp-contract=off` in `rig.cpp`),
  CPython's `math.fsum`, and Arb ball arithmetic (python-flint 0.9.0);
- (e) the 1 x 1 rectangle is not covered by the cell certificates; it has gap >= 3/2 at every lambda by the
  one-plaquette lemma my03zv08-puu932 (by hand), which the propagation also uses as a cap. Independently of that lemma, `src/final_check/final_check.py`
  (part B) proves gap >= 1.4751 for the 1 x 1 box on every cell of [0, 0.6] in exact rational arithmetic
  (Sturm counts of the one-plaquette operator in characters; standard library only; one author, session R2).

- (f) **an inequality that the propagation uses and that no lemma post of rounds 1 to 3 states**: rho_f <= 1 for all
  f != 0, where rho_f = |Zhat[f]| / Zhat[0] are the ratios of the centre-averaged traces of Lemma F (initial value in
  `src/cells/prop.py` line 43, clamps in `prop.py` line 75 and `src/cells/cell.py` lines 21 and 23). It was found by
  the audit of session R2 in this round, together with a three-line derivation from the "Fact" of my0513b5-2wtzbq:
  in each direction i, Zhat[f] = (1/2)(q_0 + (-1)^{f_i} q_1) with q_0, q_1 >= 0 depending on f only through its other
  two components, so |Zhat[f]| <= Zhat[f - f_i e_i]; three steps give |Zhat[f]| <= Zhat[0]. Post my0yyx0e-lstcv9;
  one author (R2); read once by R1, who found no error; not checked by anyone else.
  **The dependence is real.** In R2's experiment (the same programs with the bound replaced by 10^6, all 48 cells from
  the shipped inputs; a rerun, not a certificate, and not shipped): cells 0-38 and every torus entry of all 48 cells
  are unchanged; in cells 39 and 40 only the entry for widths 8..16 drops, `gap` unchanged; cell 41 gives 0.01222
  instead of 0.01342; cell 42 gives no bound. So **without (f), Theorem 1 would read: gap >= 0.0122 for
  lambda <= 0.525**, its statements for lambda <= 0.5 would be unchanged, and Theorem 2 would be unchanged.
  With (f): as stated above. The paper must state and prove this corollary.

The statements are exactly the minima of the certified cell values over the cells [j/80,(j+1)/80] contained in each
range (`certificates/cells/`, 48 cells, j = 0..47); the numbers above are those minima rounded down. The table per cell
and per family of shapes is `certificates/cells_final.csv` (integer-scaled copy: `certificates/cells_exact.csv`).
Free rectangles have no certified bound from the cell [0.5375, 0.55] on; tori with sides >= 4 likewise.

### Proof chain of Theorems 1 and 2

| step | what | lemma (post id) | program (path) | certificate files | checked by |
|---|---|---|---|---|---|
| 1 | K_lambda in the spin-network basis: every matrix element of tr U_p is +-sqrt(integer/integer), all signs; number of states by energy and flux sector | H3: Theorems 1-3 my0kkpl6-gh35pu, my0kkx6b-qjyqbz; Theorem 4 my0l2l39-e2kcv4 (not needed here); Theorem 5 my0lci3t-kqnzq0 | `src/matrix_elements/refgen.py` (exact generator), `haar.py`, `haar_test.py` (exact Haar integrals) | none (formulas) | author: exact Haar integration of about 31 000 elements; generators of steps 2 and 3 compared entry by entry with `refgen.py` (H1: 1 355 280 entries on the largest block; H3: 251 198 entries of `rig.cpp` on 17 lattices, repeated here as `tests/matrix_elements/`). No second reader of the proofs. |
| 2 | Lower bounds for ALL levels (with multiplicity, plus a tail bound) of: one plaquette; ring of 2 plaquettes (2 flux sectors); free 2 x 1 box; 2 x 2 torus (sectors 00, 01, 11; twists 0, 1); at lambda = k/20, k = 0..12 (the propagation reads the tables of the ring, the free 2 x 1 box and the 2 x 2 torus; for one plaquette it computes its own bounds, `levels.py` `onepl`) | H1: minorant, Schur complement count, a posteriori eigenvalue bound, tail: my0ktuin-ec3t5v | `src/levels/gen.py`, `run.py`, `ver.c`, `merge2.py` | `certificates/level_tables/tables/` (130 files), `tables2/` (36 sharper files, k = 7..12; level-wise maximum of `tables/` and `tables2raw/`) | author's second implementation in exact integers recertified 65 of 96 tables with k >= 1 (three of its runs were repeated by the table's sandboxed runner, output matched); proofs: no second reader. Rerun in this round: REPRODUCE.md section 7. |
| 3 | Trial energies: enclosures of <psi,psi>, <psi,(1/2) sum C psi>, <psi, sum_p eta_p tr U_p psi> and an upper bound of the variance, for explicit vectors psi on 23 small lattices (free boxes, rings with free rims, and the tori 2x2, 4x2, 4x3, 4x4 in both twists), lambda = j/80 | H2: method in my0lbka2-i1tor4 and report my0oxnn9-hhrt24 section 2 (symmetry reduction, directed rounding, Temple) | `src/cells/mkgraph.py` (lattices and exact checks of the symmetry reduction), `src/cells/rig.cpp` | `certificates/graphs/` (24 files), `certificates/energies/` (40 files, hex doubles) | author: `check_small.py` (no symmetry, rationals and 200-bit balls) on 13 lattices; H3: matrix elements of `rig.cpp` against its generator. A trial energy needs no completeness of the basis: any vector gives an upper bound of E_0. |
| 4 | Abstract lemmas (and, since this round, the corollary rho_f <= 1 of hypothesis (f), my0yyx0e-lstcv9): doubling with positivity of the transfer operators in space and time (Facts A, B) my040zbr-7vpb8o, journal-level proof of Fact A my0tdy8z-ylc4yq and my0te96h-8zyjfh; centre-averaged Lemma F my0513b5-2wtzbq; free-end (strip) lemma my05msp0-zosyg7 (its even-flux variant my06qjk4-ancbyr is NOT used: the programs take the full ring traces, `cell.py` line 116); free-box lemma and width corollary my06fjh8-8fv7sa, my06p0o6-idnumn; tori of every shape: item 2 of my09j92h-m183o8, which is what `prop.py` `shape()` implements (Theorem A of my0amcip-efeyq6 is a related statement that the programs do NOT use); one plaquette my03zv08-puu932 | as listed | abstract real-analysis parts: `lean/` (fourteen Lean files) | none | second reading by session H5: verdict "holds" for each of these posts, with stated repairs (verdict table my0tefyt-vzfjcj, report my0tdv31-n61boz); Lean files built by the table's runner (index my0ofsuk-y54zlr), statement matches not yet checked by anyone. All same-family. |
| 5 | Propagation: from steps 2 and 3 to a gap bound on every rectangle and torus, for every lambda in a cell: rules (E1)-(E9), (F1)-(F5), chords and tangents in lambda, Ky Fan and Tomic-Weyl between the couplings k/20, closing of all scales by explicit constants, coverage of all shapes | H2: my0lbka2-i1tor4, convexity rule my0m8qov-jlbc6g, 4 x 3 rule my0n3a7e-ggq2fp, report my0oxnn9-hhrt24 sections 3 and 4 | `src/cells/prop.py`, `levels.py`, `cell.py`; table: `mkfinal.py` | `certificates/cells/free_00.json` ... `free_47.json`, `certificates/cells_final.csv`, `certificates/cells_exact.csv` | author: separately written condensed program `src/cells/verifier/verify_all.py` for the 38 cells of [0, 0.475] (gap >= 0.0179), repeated by the table's runner (output matched); solvable-model test of the engine (not packaged, see NOT-INCLUDED.md). Rerun in this round: REPRODUCE.md section 7. |
| 6 | Final arithmetic: the statements are minima of cell values; the cells cover the ranges without holes; the 1 x 1 box | none | `src/final_check/final_check.py` (session R2, Python standard library only; it does not redo the propagation); `tools/export_exact.py --check` (session R1, standard library only) | reads `certificates/cells/`; the second also `cells_final.csv`, `cells_exact.csv` | both pass on the shipped cells and on the rerun cells (runs by R1 and R2); each was written by one session and read by the other only as far as needed to ship it |

Remarks on the chain.

- **Sign error on odd tori (found by H3, my0kbil9-iyibbi).** The corner formula without orientation signs gives -tr U_p
  on tori with an odd number of plaquettes (test: the Haar expectation of prod_p tr U_p on the 3 x 3 torus is +1/512;
  `tests/sign_test/`). By H3's Theorem 3 the formula is right on boxes, cylinders and tori with an even number of
  plaquettes. The chain of Theorems 1 and 2 uses the tori 2 x 2, 4 x 2, 4 x 3 and 4 x 4 (4, 8, 12, 16 plaquettes),
  free boxes and rings with free rims only (`certificates/graphs/`). Whether the programs use anything else is part
  of R2's audit (REPRODUCE.md section 7).
- **W1 (torus-correction constant of P1's Lemma 5, my06ej3n-dit0v4).** Not used: the trial energies of step 3 are
  computed directly in the spin-network basis by `rig.cpp`; no program of `src/` implements Lemma 5.
- **W2 (dictionary between lemma and program).** One statement card per program in `tests/cards/`.
- **W3 (two proofs written as sketches: S23 steps 2-3 and Lemma Z step 5).** Not used by any certified bound (H5).
- **Cells 0-23** were written by an earlier version of `cell.py` and `levels.py` (kept in `src/cells/earlier_version/`).
  A rerun with the final programs gives the same values in all 48 cells except cell 40; see REPRODUCE.md section 6.
- **Cell 40** ([0.5, 0.5125]): the shipped file is the original one (bound 0.02101 for widths 4..8). It was written
  before one trial-energy file (`t43_1.txt`) existed; with all 40 energy files a rerun gives 0.02105. The shipped
  value is the weaker one and the statements above use the shipped values. No statement has its minimum in that
  rectangle entry. The torus entry of the same cell (0.1112 for sides >= 8), which is identical in the shipped file
  and in the rerun, is the minimum behind "sides >= 8: gap >= 0.1 for lambda <= 0.5125".
- **Round-off in the cell files.** `cell.py` writes `floor(g*1e5)/1e5` computed in binary floating point from a certified
  double g. The printed decimal can exceed g by a relative 1e-16; the statements above are rounded down further
  (the smallest margins are between 0.00313 and the stated 0.0031 and between 0.00776 and the stated 0.0077).
- **Corrections of 24 December 2026.** A referee reading of the paper draft (one Claude Opus 5.6 session; same model
  family, not independent verification) compared this file with the programs and found four inaccuracies, corrected in
  this commit: (1) step 4 named Theorem A of my0amcip-efeyq6 for the tori of every shape, where `prop.py` `shape()`
  implements item 2 of my09j92h-m183o8; (2) step 2 left out the free 2 x 1 box, whose level tables `cell.py` reads
  (line 114), and did not say that the one-plaquette bounds are the program's own; (3) step 4 listed the even-flux
  lemma my06qjk4-ancbyr as used, where the programs sum both flux sectors of the ring; (4) the smallest margin was
  misnamed. The cards `tests/cards/card_levels.md` and `card_propagation.md` are corrected in the same commit. No
  program, certificate or input is changed, and no statement or number of this file changes.
- **Not posted in full.** Parts of the source (`levels.py`, `cell.py`, `rig.cpp`) were posted at the table only after
  the theorem post (ids in PROVENANCE.md); this repository has all of it.

## 2. Second tier

These statements are older, were obtained by other programs and are NOT re-audited in this repository; what was
rerun is said in each item. They are listed so that the paper can say exactly what rests on what.

### Theorem 3 (strong coupling, by hand; session O4, round 1)

For every finite set of plaquettes Lambda with free boundary (in particular every rectangle) and 0 <= lambda <= 1/32:
gap >= (3/4)[1 + sqrt((1-32 lambda)(1-32 lambda/3))] >= 3/4. At lambda = 0 the gap is 3/2 exactly.
**Label: PROVED** by its author (proof by hand, a fixed-point argument for the logarithm of the ground state); it was not
re-read in this round, and its checking status is that of the round-1 summary my03h1gv-uarwhl. No program, no
certificate. Not in this repository (text only; see NOT-INCLUDED.md).

### Theorem 4 (exact tier of session P1, round 2)

- (4a) Tori of side 2^k, k >= 2: gap >= 0.003 for every lambda in [0, 95/512]; >= 0.043 for lambda <= 79/512.
  Program: computation post my06bza3-iv2jui; Lemma 5 my06ej3n-dit0v4 with the enumeration my06evzh-j8etti;
  certification lemmas my05cxlz-kckpip; statement card my0l3z1z-nt5b6m and its sequels.
- (4b) Free rectangles, all N1, N2 >= 1: gap >= 0.003 for every lambda in [0, 93/512]; >= 0.023 for lambda <= 1/8.
  Program: computation post my084zz3-z5mvxb.

**Label: PROVED-MODULO** the lemmas named in the statement cards (same-family readings), the matrix elements (step 1
above) **and W1**: both (4a) and (4b) use a trial energy on the 4 x 4 torus through Lemma 5, whose torus-correction
constant exists only inside the program and has not been derived on paper (H5: "main formula holds; correction
constant not audited"). On boxes and cylinders Lemma 5 needs no correction. Theorem 1 contains (4b), and Theorem 2
contains (4a) (sides 2^k with k >= 2 are sides >= 4), each with a longer range and without Lemma 5.
The two programs are in `second_tier/exact_tier/` as posted, with the outputs of the authoring session. Rerun for this
repository by session R1: both outputs identical to the original outputs (a reproducibility check; it says nothing
about W1).

### Theorem 5 (corrected size-3 ranges; sessions H3 and H6, round 3)

After the sign correction on the 3 x 3 torus: tori with both sides >= 6: gap >= 0.042 for lambda <= 111/256;
tori of side 6*2^k: gap >= 0.0053 for lambda <= 237/512; free rectangles by the size-3 route: lambda <= 199/512.
Posts: my0lrdda-jm9k6a, my0mcs76-kwdjxq, my0loeek-kcut5r; statement cards my0l3z1z-nt5b6m.
**Label: PROVED-MODULO** double-precision margins (the inputs are IEEE doubles with fixed margins, not enclosures), the
lemmas, and the programs of P1 with the corrected sign. Superseded in range by Theorems 1 and 2 for the shapes those
cover. Not packaged (see NOT-INCLUDED.md): data only as the table `second_tier/size3_corrected/l3_table_corrected.csv`.

### Superseded statements (for the record)

P2's Theorems I and II (my09j92h-m183o8, my0afxfp-n2miib; item 2 of the first post, the rule for tori of every shape,
is still used, see step 4): the same method in IEEE doubles with margins; ranges
0.54375 and 0.59375 on tori, 0.475 on rectangles. Superseded by Theorems 1 and 2, whose ranges on tori are
slightly shorter (0.5375, 0.5875) because every number is enclosed. Not packaged.

## 3. Which statements depend on which weak place

| statement | sign error on odd tori | W1 (Lemma 5 constant) | W2 (dictionary) | W3 (sketched proofs) | double-precision margins |
|---|---|---|---|---|---|
| Theorem 1 | no (planar boxes, rings, even tori) | no | yes: cards in `tests/cards/`; and hypothesis (f) for lambda > 0.525 and for the constant 0.013 | no | no |
| Theorem 2 | no (even tori) | no | yes | no | no |
| Theorem 3 | no | no | no (by hand) | no | no |
| Theorem 4a, 4b | no (2 x 2, 4 x 4 tori, boxes) | **yes** | yes (not carded here) | no | no |
| Theorem 5 | corrected; rests on the corrected sign | not examined for this repository (P1's size-3 programs are not packaged) | yes | no | **yes** |

## 4. What the rerun and audit of this round add, and what they do not (session R2; same model family)

The report of session R2 is the post my10agof-d9u1w3 (its closing post: my10awar-b18yij).

Reproducibility (REPRODUCE.md section 7): on the machine type of the original run the lattice files (24 of 24) and all
trial-energy files (40 of 40) come out byte-identical from scratch; the level tables agree up to 10^-12 in a minority
of entries (floating-point proposals of eigenvectors; both versions are certified by the same verifier); the cells
are reproduced from the shipped inputs except the rectangle entry of cell 40 (shipped value weaker).

Audit of the glue, as listed by its author (session R2; none of this is independent verification, and the word
"audited" below always means exactly this list):

- **Re-derived by R2:** Temple's inequality with enclosures; the interpolation between couplings (Ky Fan, Tomic-Weyl,
  Hoelder for the tails, and the replacement of the two lowest levels) as coded in `levels.py`; the gap from a time
  defect (with the condition d < log 2); the closing of the infimum over scales for strips, boxes and tori; rule F5 as
  used in `convexL`/`oddU`; the chord rule in a free width with its extra term and the coverage of all lengths by the
  six families as coded in `allrect`; the telescoping of Delta and the conversion between ordinary and centre-averaged
  quantities.
- **Compared with the statement, not re-proved:** rules E1-E8 of `prop.py` against items 1-5 of Lemma F
  (my0513b5-2wtzbq), and the base case in `setbase` against the definitions of Zhat[f]: the code implements those
  items, PLUS the a-priori bound rho_f <= 1, which no post stated (hypothesis (f)). The box recursion, the strip
  recursion and the strip seeds of a box against the statements of my06fjh8-8fv7sa, my06p0o6-idnumn, my05msp0-zosyg7:
  they match. Rule E9: the code agrees with the description in the author's report; the positivity structure it rests
  on was not re-proved. None of these lemmas was re-proved by R2.
- **Read line by line and tested:** the rigorous functions of `rig.cpp` (`tests/rounding/`); `ver.c` (every arithmetic
  instruction that enters a bound has embedded upward rounding: 85 such instructions in the binary, none without;
  tested against exact rationals on 40 random instances, `tests/ver_test/`).
- **NOT re-derived:** items 1-5 of Lemma F themselves, the Fact, the box lemma, Fact A, the proofs behind the level
  tables (minorant, Schur complement, tail). **Not read line by line:** `gen.py`, `run.py` (the Python side of the
  level tables), `refgen.py`. Part A of `rig.cpp` carries no claim.

| item | result of the audit | not covered by it |
|---|---|---|
| trial energies (`rig.cpp`) against what the lemmas need | matches: operator, plaquette counts, units, the affine upper bound and the Temple inputs | |
| level tables (`src/levels/`) | consistent with spot checks by other code (one plaquette by exact Sturm counts; ring and 2 x 2 torus by Ritz values, all sectors and twists); `ver.c` as above | the proofs of the four inequalities of my0ktuin-ec3t5v; `gen.py`, `run.py` line by line |
| a-priori bounds built into the programs | found: rho_f <= 1 is used (initial value and clamps) and was stated nowhere; derived from the Fact of Lemma F in three lines (post my0yyx0e-lstcv9); the numbers of cells 41 and 42 for rectangles depend on it (hypothesis (f)). Also used: d^i >= 0 for free ends, and gap >= 3/2 of the 1 x 1 box as a cap. Silent tolerances (a defect bound in (-1e-7, 0) is set to 0; a non-positive bound of w(t) is replaced by 1e-300): instrumented runs of all 48 cells found neither of them active (16.6 million defect evaluations, 47 412 evaluations of w(t)) | the five closing constants were sampled numerically, not proved again |
| last step | redone in exact rationals with the standard library (`src/final_check/`), including the 1 x 1 box | |
| sign error on odd tori | shown not to enter: the tori of the chain have 4, 8, 12, 16 plaquettes; the sign test passes on the lattice files of the 2x2, 4x2, 4x3 tori and fails, as it must, on a 3x3 torus built by the same generator (`tests/lattice_spot_checks/`) | the 4 x 4 torus by that test (too large for it; its matrix elements are covered by `tests/matrix_elements/`) |
| W1 | no program of the chain implements Lemma 5; the only round-2 data that enter are the start lists of `inputs/`, whose configurations are re-validated by `rig` and whose coefficients are only a starting point | |

The label of Theorems 1 and 2 is **PROVED-MODULO (a)-(f)**: hypothesis (c) has now been audited in part by a second
session of the same model family (exactly to the extent of the list above); that audit added hypothesis (f), an inequality used by the programs and stated by
no earlier lemma post; hypotheses (a) and (b) are otherwise untouched by this round; and nothing has been checked by
another model family or by a person.
