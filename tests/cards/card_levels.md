# Card: level tables (`src/levels/gen.py`, `run.py`, `ver.c`, `merge2.py`; session H1)

**Inequality the certificate must establish** (lemma post my0ktuin-ec3t5v): for each table, with l_0 <= l_1 <= ... the
listed values written out with multiplicity, E_n >= l_n for every n < NLEV, where E_0 <= E_1 <= ... are ALL levels
(with multiplicity) of the operator below in the stated sector; and for every t allowed by a T line,
log sum_{n >= NLEV} exp(-t E_n) <= the bound of that line. Optional R line: a vector in the sector with
<K> <= rho and variance <= var.

| item | content |
|---|---|
| operator | K = (1/2) sum_e C_e + lambda sum_p (2 - s_p tr U_p), s_p = -1 on one plaquette if TWIST 1, else +1 [read: `run.py`, FORMAT.md] |
| coupling | lambda = k/20 exactly (rational), k = 0..12 [read] |
| lattices | `p1`: one plaquette, class functions; `r2`: ring of 2 plaquettes with free rims; `t22`: periodic 2 x 2 torus; `ff10`: free 2 x 1 box (read by `cell.py`, line 114, as the level table of the free 2 x 1 box; corrected on 24 December 2026, an earlier version of this card said it was not read). The propagation does not read the `p1` tables: it computes its own one-plaquette bounds (`levels.py`, `onepl`) [read: `gen.py`] |
| multigraph? | yes for `r2` (the two plaquettes share two links) and `t22` (side 2: neighbouring plaquettes share two links, each plaquette meets itself around the torus). The matrix elements used there are those of H3's Theorem 2; Theorem 4 (a plaquette running twice through a link, side 1) is not needed [author H3] |
| sectors | `p1`: "0"; `r2`: "0", "1" = parity of the flux around the ring; `t22`: "00", "01", "11" = parities of the two fluxes ("10" equals "01" by the reflection x <-> y, which maps the twisted plaquette to itself; no file) [read: FORMAT.md] |
| twists | 0 and 1 on `t22`; only 0 on `p1`, `r2`, `ff10` (free boxes and the ring with free rims: the sign can be removed by a link flip) [author] |
| sign convention | corner formula with the sign rule of `gen.py` (one factor -1 for a corner "down, up"); equal to H3's generator after conjugation by a diagonal +-1 matrix, compared entry by entry (1 355 280 entries on the largest block) [author]; all four lattices have no closed surface with an odd number of plaquettes |
| units | g^2: electric energy (1/8) sum_e J_e(J_e+2), J = 2j; at lambda = 0 the tables are the exact electric levels [read] |
| completeness | the list of states with electric energy up to the cutoff equals an independent count (weights of SU(2) representations) at every energy and in every flux sector; the Schur-complement bound needs the minimum of the minorant over ALL states outside the cutoff, taken from that count [author] |
| arithmetic | exact rationals (python-flint `fmpq`, `Fraction`) for theta, e*, mu, thresholds, multiplicities; `ver.c` encloses ||MV - V Lambda||_F and ||V^T V - 1||_F with AVX-512 instructions whose rounding direction (toward +infinity) is part of the instruction; intervals stored as (-lower, upper) [read: header of `ver.c`] |
| test of the verifier | `tests/ver_test/test_ver.py` (session R2): `ver` against exact rationals on 40 random instances with interval data (160 matrices drawn from the intervals): all bounds valid, smallest eigenvalue minus certified bound 2.6e-15. R2 also read `ver.c` line by line: every arithmetic instruction that enters a bound has embedded upward rounding (85 in the binary, none without) [audit by session R2; run, R2 and R1] |
| floating point without claim | numpy/LAPACK proposes eigenvectors V and eigenvalues; they are taken as exact dyadic numbers [author] |
| rounding of the output | L values: 12 decimals, rounded DOWN; T lines and R lines: rounded in the safe direction (FORMAT.md) [read] |
| `merge2.py` | `tables2/` = level-by-level maximum of two valid tables (`tables/`, `tables2raw/`), exact decimals [read] |
| needs | python3 with numpy, scipy and **python-flint 0.9.0**; gcc; a processor with AVX-512 (for `ver.c`) |
| reproducibility | [run, R2] not byte-reproducible: the proposed eigenvectors depend on the LAPACK build; a rerun on the original machine gave 80 of 130 base tables identical and the others equal up to 10^-12 in some level entries (both versions are certified by the same verifier) |
| does not establish | anything between the couplings k/20 (done in `levels.py` by Ky Fan and Tomic-Weyl); trial energies of larger boxes; the matrix-element formula itself (H3) |

First things to attack (author): the Schur-complement step with the minimum over all of Q; that the enumerated labels
are all gauge-invariant states; the interval products of `ver.c`.
