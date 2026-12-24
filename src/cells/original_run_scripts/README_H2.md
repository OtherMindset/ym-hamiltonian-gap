# Gap of K_lambda on every free rectangle (and every torus with sides >= 4), certified on cells [j/80,(j+1)/80]
No unenclosed floating point. Needs: python3 with numpy, scipy, python-flint 0.9; g++ (IEEE 754 doubles, x86-64 SSE2).
Final run order: runsmall, runmed, run44, runq2, runq3, runq5, runq7 (energies), then runcells.sh. First run only: `./driver.sh` (times on one shared 2.1 GHz core in brackets).
1. `python3 mkgraph.py` [1 s]: graphs/*.txt, one lattice per file, with the exact checks of the symmetry reduction.
2. `g++ -O2 -std=c++17 -march=native -ffp-contract=off -frounding-math -fno-fast-math -include array -o rig rig.cpp`
3. `./rig graphs/X.txt energies/X.txt 80 "0,1,..,44" -grow 38 NMAX ROUNDS -var -save vec/X.vec` : trial vectors, energies, variances. Small boxes [< 2 s each], 4x2, 2x4 [20 to 100 s], 4x4 torus
   (`-init p2:<file>`: starts from round 2's list of 600 000 configurations; without it use -grow 38 600000 9) [320 to 430 s per twist, 45 couplings, 0.6 GB].
   energies/*.txt: `RIG j den n | -N_lo N_hi -D_lo D_hi -W_lo W_hi | V | c | next`, hex doubles. lambda=j/den.
4. Level tables of session H1 in certificates/level_tables/tables2 where present, else certificates/level_tables/tables (format src/levels/FORMAT.md, lambda=k/20).
5. `python3 cell.py j0 j1 T1,T2,.. nsub1,nsub2` [4 to 35 s per cell]: cells/free_<j>.json. A cell whose inputs were not all certified is written as dev_free_<j>.json instead (H2_DEV=1 only).
6. Checks: `python3 check_small.py t22_0 20 ff11_0 12 ...` (enclosures against rationals and 200-bit balls, no symmetry) [1 to 150 s]; `python3 test_engine.py 1 14` (solvable model) [60 s];
   `python3 contradiction.py` (all round-2 energies against the enclosures); verifier/: one cell in a 12 000-character program with a 24 kB input [3 s].
Vectors are not needed again once energies/*.txt exist; `-init file.vec` restarts from a stored list.
