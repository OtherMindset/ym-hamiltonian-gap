# Card: matrix elements and the sign test (`src/matrix_elements/`, `tests/sign_test/`, `tests/matrix_elements/`; session H3)

**Statements** (posts my0kkpl6-gh35pu, my0kkx6b-qjyqbz, my0l2l39-e2kcv4, my0lci3t-kqnzq0; short version in
`src/matrix_elements/FORMULAS.md`): the spin networks are a real orthonormal basis of the gauge-invariant space;
(1/2) sum C_e is diagonal with (1/8) sum J(J+2); tr U_p has matrix elements +-sqrt of an explicit rational, with an
explicit sign rule (Theorems 1, 2); the "corner formula" without orientation signs is correct exactly when the lattice
has no closed surface with an odd number of plaquettes: right on boxes, cylinders and even tori, and equal to -tr U_p
on odd tori (Theorem 3); number of states by energy and flux sector (Theorem 5).

| program | what it does | arithmetic | needs |
|---|---|---|---|
| `src/matrix_elements/refgen.py` | exact generator: lattices n1 x n2 with each direction periodic or free, states, the action of tr U_p as (sign, rational) | integers and fractions | numpy |
| `src/matrix_elements/haar.py`, `haar_test.py` | the same matrix elements as exact Haar integrals, with node tensors as polynomials and int a^i b^j c^k d^l dU = delta_il delta_jk (-1)^j i! j!/(i+j+1)!; no 6j symbols | fractions | numpy |
| `src/matrix_elements/count.py` | state counts by energy and flux sector against the generator | integers | numpy |
| `tests/sign_test/haar_sign_test.py` | the sign test: prints <prod_p tr U_p> for six lattices from exact Haar integrals, among them the 3 x 3 torus: +0.001953125 = +1/512, and the value of the corner formula without the orientation sign there: -0.001953125 | fractions | numpy |
| `tests/matrix_elements/compare_rig_refgen.py` with `nb_h2.cpp` | the neighbour routine of `rig.cpp` (compiled into a small harness) against `refgen.py` on random states of each lattice file: every entry as a signed rational, twist included | integers and fractions | numpy, g++ |

Sign convention being tested: the operator is +tr U_p (so that lambda sum_p (2 - tr U_p) >= 0 and vanishes at U = 1).
A program with the wrong sign on an odd torus computes K with one unit of centre flux: its ground energy is too high,
and a "lower bound of the gap" derived from it is a bound for another operator.

Coverage of `compare_rig_refgen.py` as shipped: the 17 lattice files of the first run (ff10, ff11, ff20, ff21, ff22,
pf10, pf11, pf12, pf20, pf21, pf22, t22, t42, t44, tori in both twists); the expected output is the author's. The test
does not parse the upper-case names (FF32, FF33, PF23, PF43), so those four lattices and FF43 are not compared.
Added for this repository [run, R1, with the author's program]: the 4 x 3 torus in both twists, 29 510 and 29 483
entries identical as signed rationals (`compare_rig_refgen_t43.expected.txt`).

The four lattices not parsed by that test are covered by the structure and consistency checks of session R2
(`tests/lattice_spot_checks/`), which also repeat the sign test on the tori 2x2, 4x2 and 4x3 from the lattice files
themselves and show its failure on a 3x3 torus built by the same generator.

Run for this repository: [run, R1] `haar_sign_test.py` and `compare_rig_refgen.py` give outputs identical to the
expected files. Not rerun: `haar_test.py`, `count.py` (their original outputs are shipped beside them).
