# Card: trial energies with directed rounding (`src/cells/rig.cpp`; session H2)

**Inequality the certificate must establish:** for one lattice file and each coupling lambda = j/den, the line
`RIG j den n | -N_lo N_hi -D_lo D_hi -W_lo W_hi | V | c | next` says: there is a vector psi (n symmetry orbits, float
coefficients) in the gauge-invariant, flux-neutral, symmetric subspace with
<psi,psi> in [N_lo,N_hi], <psi,(1/2) sum C psi> in [D_lo,D_hi], <psi, sum_p eta_p tr U_p psi> in [W_lo,W_hi], and
||(K - c) psi||^2 <= V (V = -1: not computed). Consequences used downstream: E_0 <= D/N + lambda (2P - W/N) for EVERY
lambda >= 0 (a fixed vector gives an affine upper bound; P = number of plaquettes), and Temple's lower bound of E_0
where a variance and a lower bound of E_1 are available.

| item | content |
|---|---|
| operator | K = (1/2) sum_e C_e + lambda sum_p (2 - eta_p tr U_p); eta from the lattice file (twist) [read: header] |
| lattice | whatever the graph file says (card_mkgraph.md) |
| sectors | zero flux through every cut of the file and trivial representation of the symmetry group of the file; labels below 16 (tested at run time) [read] |
| matrix elements | +-sqrt(num/den) with integers num <= 384^6, den <= 240^6 < 2^53, exact as doubles (tested at run time); sign (-1)^{number of corners (down, up)} times eta; the same integers as H3's Theorem 2 [read: header; author] |
| sign convention | corner formula; correct on the lattices used (boxes, rings with free rims, tori with 4, 8, 12, 16 plaquettes) by H3's Theorem 3. On a torus with an odd number of plaquettes the same code would compute -tr U_p |
| part A (no claim) | ordinary double arithmetic: choice of configurations (`-grow`), sparse matrix, minimisation; its only output is the list of labels and FLOAT coefficients |
| part B (rigorous) | rounding mode FE_UPWARD set once, tested before and after (`upward()`); an interval [a,b] is stored as (-a, b), so only upward rounding is needed; products by the four corner products; square roots: upper end sqrt rounded up, lower end the double below the up-rounded sqrt; sums in blocks of 1024 [read; author's proof in report post my0oxnn9-hhrt24 section 2] |
| compile flags | `g++ -O2 -std=c++17 -march=native -ffp-contract=off -frounding-math -fno-fast-math -include array` [read: original README; run] |
| libm calls in part B | `sqrt` (inlined as the hardware instruction; the libm call is the errno path only) and `nextafter` [audit by session R2] |
| what the flags do | `-frounding-math` is REQUIRED: without it GCC folds `-((-a)/b)` and `(-a)*b`, and all products and a quarter of the roots come out on the wrong side; `-ffast-math` must be absent; `-ffp-contract=off` is not needed for the correctness of these primitives but is kept. The certified binary contains no fused multiply-add and no embedded-rounding instruction. In each bad case `rig` refuses to run: its self-test `upward()` is evaluated before and after the rigorous part [audit by session R2; `tests/rounding/`] |
| test of the rounding | `tests/rounding/run.sh` (session R2): cuts the interval primitives out of `rig.cpp`, compiles them with the certified flags and checks 84 096 random cases against exact rationals (PASS 1); the same binary without the rounding mode gives tens of thousands of violations, so the test can see an ignored mode (PASS 2); a build without `-frounding-math` is caught by `upward()` (PASS 3); the real `rig` aborts with "FATAL rounding mode" and writes no file when `fesetround` is made a no-op by a preloaded shim (PASS 4) [run, R2 and R1] |
| completeness | none needed for an energy: every psi gives a valid upper bound. The variance needs ALL matrix elements out of the support: orbits outside the support are found through an orbit-invariant hash and confirmed by comparing full labels; a collision aborts [author] |
| inputs | graph file; optionally a start list (`-init p2:file.bin`: configurations and coefficients from round 2, used for the 4 x 4 torus; `-init file.vec`: an earlier vector) |
| output | hex doubles (exact binary rationals; `float.fromhex` in Python reads them exactly, standard library) |
| needs | g++ only (C++17, IEEE 754 doubles, x86-64 SSE2). No Python, no python-flint |
| reproducibility | [run, R2] on the machine type of the original run the energy files come out byte-identical; on another processor or compiler the search in part A may choose other vectors, which gives other, equally valid enclosures |
| does not establish | lower bounds of energies without the level tables; anything about excited states |
