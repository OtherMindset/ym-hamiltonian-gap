# SU(2) Monte Carlo of the doubling defect, small lattices

**The outcome is inconclusive.** It neither supports nor contradicts Theorem 3 of the paper (one limit for the Hamiltonian and Wilson's lattice). It is not a mass-gap result and no proof uses it.

This is the simulation mentioned in the limitations section of doi:10.5281/zenodo.25665337. The paper says that its program is not in the repository; that is true of the commit the paper cites (404b37b). It was added afterwards.

## What is computed

The doubling defect `8 log Z(n^3) - log Z((2n)^3)` of cubes for SU(2), n = 2, 3, 4, at physical size `ell = 2n/b`, for

- `W`: Wilson's cubic lattice, plaquette weight `exp(-b (2 - tr U))`;
- `H`: the Hamiltonian with 2 (for n = 2 also 4) time steps per lattice spacing and heat-kernel temporal plaquettes, couplings matched as in Theorem 3.

`log Z` is the integral of its derivative in `b` from 0, by Gauss-Legendre quadrature (7 + 3 + 3 points up to ell = 5, 4, 3).

## Results

Difference of the defects, Hamiltonian with 2 time steps minus Wilson (all values in `results.txt`):

| ell | n = 2 | n = 3 | n = 4 |
|---|---|---|---|
| 3 | 0.91(5) | 0.85(10) | 1.03(32) |
| 4 | 0.49(4) | 0.91(10) | 1.25(31) |
| 5 | 0.04(4) | 0.27(9) | 0.89(30) |

Theorem 3 says that the difference tends to zero as n grows at fixed ell. It does not decrease at these sizes. The lattices are coarse, and corrections of first order in the spacing can be of this size. Larger lattices are needed.

Limits of the data: errors are statistical only, from 20 blocks per run; the error of the quadrature and of the 2 time steps is not included (4 steps at n = 2 agree with 2 within errors).

## Running

    gcc -O3 -march=native -o su2defect su2defect.c -lm
    python3 ana.py                          # table from the stored data res.jsonl
    OUT=new.jsonl python3 scan.py 900 600   # new data: first pass number (sets the seeds), seconds

Python 3 with NumPy. `scan.py` without `OUT` appends to `res.jsonl`; passes with a number used before repeat its random numbers. Written by a Claude session (Anthropic); no person has reviewed it.
