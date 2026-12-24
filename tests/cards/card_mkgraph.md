# Card: lattice files (`src/cells/mkgraph.py` with `src/lib/snlib.py`, `torus.py`, `graphs.py`; sessions H2, O2, P2)

**What it must establish:** each file in `graphs/` describes the stated lattice (edges with weights, faces with their
cyclic edge lists and legs, nodes, parity cuts) together with a list of symmetries g (edge permutations with sign
strings A_g) for which the operators U_g|s> = (-1)^{A_g.s}|g s> form a group representation commuting with
(1/2) sum C and with sum_p eta_p tr U_p. Only then is the orbit-reduced computation of `rig.cpp` a computation of
<psi, K psi> for a symmetric psi.

| item | content |
|---|---|
| lattices | tori `t22`, `t42`, `t43`, `t44` (twist 0 and 1); free boxes `ff10` (2x1), `ff11` (2x2), `ff20` (4x1), `ff21` (4x2), `ff22` (4x4), `FF32` (3x2), `FF33` (3x3), `FF43` (4x3); rings with free rims `pf10`, `pf11`, `pf20`, `pf21`, `pf12`, `pf22`, `PF23`, `PF43` (first index: periodic direction). Lower-case names give sizes as powers of 2 (2^a x 2^b), upper-case names give the sizes themselves [read] |
| representation | trivalent graphs: a four-valent vertex of a torus is split by a virtual edge of weight 0; links in series on a free boundary are merged into one edge whose weight is the number of links; the electric energy is (1/8) sum_e w_e J_e(J_e+2) [read] |
| multigraph? | `t22` and the rings of length 2 are multigraphs in the sense that two plaquettes share two links; the face lists come from the library classes `Torus`, `Graph`, `Cyl` |
| twist | eta = -1 on one face for the files `*_1.txt`, eta = +1 otherwise (second number of each face line) [read] |
| sectors | the parity cuts written to the file define "zero flux": `rig.cpp` rejects every label with odd parity on a cut [read: `admissible` in `rig.cpp`] |
| exact checks | in integer arithmetic, with `assert`: the maps form a group; each maps faces, nodes and weights to faces, nodes and weights; eta_{g f} = eta_f (-1)^{|A_g cap f|}; U_g U_h = U_{gh} on admissible neutral labels (GF(2) span of node parities and flux cuts) [read; author's description in report post my0oxnn9-hhrt24 section 2] |
| arithmetic | integers only; no floating point enters the output |
| needs | python3 with numpy and scipy (imported by the library modules); no python-flint |
| reproducibility | [run, R1 and R2] all 24 files byte-identical to `certificates/graphs/` |
| does not establish | that the library classes build the intended lattice. That rests on two tests by other code: (i) the matrix elements generated from these files against H3's generator, which is built from its own lattice description (`tests/matrix_elements/`: 19 of the 24 files; `FF32`, `FF33`, `FF43`, `PF23`, `PF43` are not in it, because the test program does not parse their names); (ii) the structure check of session R2 on all 24 files (`tests/lattice_spot_checks/spot.py structure`: links, plaquettes, 4 links per plaquette, dual multigraph of the named lattice) and its consistency check (commuting face operators, Haar moments, sign test on the tori 2x2, 4x2, 4x3) [run, R2 and R1] |
