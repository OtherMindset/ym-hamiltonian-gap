# Tests

| folder | test | expected result | run by `./run_chain.sh tests` |
|---|---|---|---|
| `sign_test/` | `haar_sign_test.py`: exact Haar integrals against the matrix-element formula on six small lattices; prints <prod_p tr U_p>, on the 3 x 3 torus +1/512 (the corner formula without orientation signs gives -1/512 there) | output identical to `haar_sign_test.expected.txt` | yes |
| `matrix_elements/` | `compare_rig_refgen.py`: matrix elements of `src/cells/rig.cpp` against the exact generator `src/matrix_elements/refgen.py` on the shipped lattice files | output identical to `compare_rig_refgen.expected.txt` (17 lattices, the author's run) and to `compare_rig_refgen_t43.expected.txt` (4 x 3 torus in both twists, added by the packaging session) | yes |
| `rounding/` | `run.sh` (session R2): directed rounding of `src/cells/rig.cpp`. The interval primitives are cut out of the source, compiled with the certified flags and compared with exact rationals; the same binary without the rounding mode must violate the enclosures; a build without `-frounding-math` must be caught; the real `rig` must refuse to run when `fesetround` is ignored | four lines `PASS 1` ... `PASS 4`, then `ROUNDING TEST: ALL PASS` | yes |
| `lattice_spot_checks/` | `spot.py` (session R2, own code): every lattice file is the named lattice; level tables against Ritz values; the free 2 x 1 box end to end through 6j symbols; the sign test on the tori actually used, and its failure on the 3 x 3 torus | see its README | no (optional; minutes) |
| `ver_test/` | `test_ver.py path/to/ver 40` (session R2): the verifier kernel of the level tables (`src/levels/ver.c`, compiled by the step `build_ver`) against exact rational arithmetic on random small instances with interval data: its bounds rF, dF, eta and every eigenvalue lower bound | `VERDICT ALL PASS` (6 s; needs numpy, mpmath, AVX-512) | no (optional) |
| `cards/` | statement cards, one per program: operator, lattice, multigraph or not, sectors, sign convention, rounding direction, package needs | (documents) | no |

The sign test is the test that found the sign error of the earlier programs on tori with an odd number of
plaquettes (post my0kbil9-iyibbi). It needs numpy only. The matrix-element test needs numpy and g++. The rounding test
needs g++, gcc, objdump and the Python standard library; it uses a preloaded shim library (`nofe.c`) for its last part.
