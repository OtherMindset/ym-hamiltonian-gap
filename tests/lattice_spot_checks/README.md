# Spot checks of the lattice files, level tables and one free box (session R2, round 4)

Written by the auditing session with code of its own: `sn.py` reads the plain-text lattice files and applies
eta_f tr U_f by the formula stated in the header of `rig.cpp` (written from the formula, not by translating the
loops of `rig.cpp`); `spot.py` uses it. Floating point (numpy); these are NUMERICAL checks, labelled as such by their
author, and necessary conditions only. `sn.py` is shipped unchanged; in `spot.py` the absolute folder names were
replaced (PROVENANCE.md). Environment: `CERT` (certificates folder, default `../../certificates`), `SCRATCH`
(folder for the four extra lattice files of `consistency`, default the current folder).

| command | what it checks | time | needs | expected |
|---|---|---|---|---|
| `python3 spot.py structure` | each of the 24 lattice files is the lattice its name says: number of links and plaquettes, 4 links per plaquette, at most 2 plaquettes per link, and the dual multigraph (plaquettes joined by shared links) against the dual of the named lattice built from coordinates (spectrum of the adjacency matrix with multiplicities); number of faces with eta = -1. Covers FF32, FF33, FF43, PF23, PF43, which the matrix-element test of `tests/matrix_elements/` does not | 1 s | numpy | 24 lines `PASS`, `structure verdict: ALL PASS` |
| `python3 spot.py sturm` | the one-plaquette level table against exact Sturm counts | seconds | standard library | `sturm verdict: ALL PASS` |
| `python3 spot.py ff10` | the free 2 x 1 box end to end: K from the 6j symbols of the theta graph (independent of the lattice files and of the formula of `rig.cpp`) against K from the lattice file, against the level table `L_ff10`, against the certified trial energy, and the true gap against the cell bound for the family N2 = 1 | seconds | numpy, sympy | `ff10 verdict: ALL PASS` |
| `python3 spot.py levels` | level tables of the ring of two plaquettes and of the 2 x 2 torus (all sectors, both twists; lambda = 0.25/0.3, 0.5, 0.6) against Ritz values computed from the lattice files: every Ritz value must lie above the certified lower bound of the same index | 1 to 2 min | numpy | 28 lines `PASS`, `levels verdict: ALL PASS` |
| `python3 spot.py consistency` | on every lattice file: the face operators commute; Haar moments <W^2> = 1, <W^4> = 2; joint moment 1 of neighbouring plaquettes; on the tori 2x2, 4x2, 4x3 the sign test <0\|prod_f eta_f tr U_f\|0> = (prod eta) 2^(-number of plaquettes). Then the same on four tori the chain does NOT use, built by the same generator: 3x3 (both twists), 3x2, 5x2 | 4 to 6 min (the 4 x 3 torus: 5 million intermediate configurations per twist) | numpy | 26 lines `PASS` and **2 lines `FAIL`, by design**: on the 3 x 3 torus the corner formula gives -1/512 where the Haar value is +1/512. That is the sign error on tori with an odd number of plaquettes (post my0kbil9-iyibbi); it shows that the test can see a wrong sign, and that the generator must not be used on odd tori. The last line therefore reads `FAILURES` |

Original outputs of the author's runs (in its own folder): `consistency.original_output.txt`,
`levels.original_output.txt`. Outputs of the packaging session's runs in this layout: `structure.output_packaged_run.txt`,
`sturm.output_packaged_run.txt`, `ff10.output_packaged_run.txt` (numbers of the size of round-off can differ between
machines). The packaging session also ran `consistency` and `levels` in this layout: the same PASS and FAIL lines and
the same values of the sign test as in the author's outputs (254 s for `consistency`). None of these is run by
`run_chain.sh`.
