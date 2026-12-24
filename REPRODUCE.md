# How to reproduce

All commands are run from the root of the repository. Everything is written under `build/<mode>/` (`build/check`,
`build/full`, `build/noavx`; `build/steps` for single steps; or `$YMGAP_BUILD`); `src/` and `certificates/` are never
written to. Shipped and regenerated inputs are kept apart: a build folder in which `cells_check` has copied the shipped
energies refuses every from-scratch step, and a folder with regenerated energies refuses `cells_check`.

Status of the numbers in this file: times, memory and "identical / different" results come from runs by sessions R1
(packaging tests) and R2 (clean rerun) on the machine type of the original computation. Both are sessions of the
model family that wrote the programs: these are reproducibility checks, not independent verification.

## 1. Requirements

| | version used | needed by |
|---|---|---|
| Linux x86-64 | Ubuntu 24.04, 2 cores Intel Xeon 2.1 GHz, 15 GB | everything |
| processor with AVX-512F | | only `src/levels/ver.c` (steps `build_ver`, `levels`, `levels2`) |
| g++ / gcc | 13.3.0 | `rig.cpp` (g++), `ver.c` (gcc), `tests/matrix_elements/nb_h2.cpp` (g++) |
| Python | 3.13.18 | all Python steps |
| numpy, scipy | 2.5.3, 1.18.1 (OpenBLAS 0.3.34, one thread) | `src/levels/run.py`, `gen.py`; `src/cells/mkgraph.py` (through `src/lib/`), `levels.py`; tests |
| **python-flint** | **0.9.0** | see the table below |
| mpmath | 1.3.0 | only `lean/check_constants.py` and `second_tier/exact_tier/` |
| xz | 5.4.5 | step `inputs` |

**Which steps need python-flint, and which run with the Python standard library and a C/C++ compiler alone**

| step of `run_chain.sh` | program | python-flint | numpy / scipy | compiler | standard library only |
|---|---|---|---|---|---|
| `manifest` | `sha256sum` | no | no | no | yes (no Python at all) |
| `build_rig`, `en_*` | `rig.cpp` | no | no | g++ | (no Python at all) |
| `build_ver` | `ver.c` | no | no | gcc, AVX-512 | (no Python at all) |
| `tests` | `haar_sign_test.py`, `compare_rig_refgen.py`, `tests/rounding/run.sh` | no | numpy, scipy (the rounding test: none) | g++, gcc, objdump | no |
| `graphs` | `mkgraph.py` | no | numpy, scipy | no | no |
| `levels`, `levels2` | `run.py`, `merge2.py` | **yes (0.9.0)** | yes | (uses `ver`) | no |
| `cells_check`, `cells_full` | `cell.py`, `levels.py`, `prop.py` | **yes (0.9.0)** | numpy | no | no |
| `table` | `mkfinal.py` | no | no | no | **yes** |
| `final` | `src/final_check/` (session R2), `tools/export_exact.py` | no | no | no | **yes** |
| all comparisons | `tools/compare.py` | no | no | no | **yes** |
| optional checks | `check_small.py`, `verifier/`, `src/levels/checks/` | **yes (0.9.0)** | some | some | no |

So a reader without python-flint can (i) verify the manifest, (ii) rebuild `rig` and regenerate every trial energy,
(iii) regenerate the lattice files and run the sign and matrix-element tests (numpy), (iv) run the last step
(`final`) on the shipped cell files. The level tables and the propagation (`cell.py`) need python-flint (Arb).
The certificates read by the last step are plain text: decimals with a fixed number of places and hex doubles, all
exact rationals for Python's `fractions.Fraction` and `float.fromhex`; `certificates/cells_exact.csv` is the
integer-scaled copy of the cell bounds.

If the environment sets `PYTHONSAFEPATH=1` (or Python is run with `-P`), `python3 cell.py` cannot import its sibling
modules; `run_chain.sh` sets `PYTHONPATH` for the steps concerned, and so must anyone who runs the programs by hand.

## 2. Check from the shipped certificates (about 5 minutes)

    ./run_chain.sh check

| step | what it does | time | peak memory |
|---|---|---|---|
| `env` | prints versions | 1 s | |
| `manifest` | `sha256sum -c certificates/MANIFEST.sha256` | 1 s | |
| `build_rig` | compiles `rig` (only for the matrix-element test) | 3 s | 0.2 GB |
| `tests` | sign test; matrix elements of `rig.cpp` against the exact generator; rounding test of `rig.cpp` | 30 s | |
| `graphs` | `mkgraph.py`, compared byte for byte with `certificates/graphs/` (strictly) | 1 s | |
| `cells_check` | all 48 cells with `cell.py` from `certificates/energies/` and `certificates/level_tables/` | 3 to 4 min | 1.3 GB |
| `table` | `mkfinal.py` | 1 s | |
| `final` | last-step verifiers (standard library) on the shipped cell files | 1 s | |

Expected result: `build/check/COMPARISON.txt` says

    compare bytes: 24 of 24 byte-identical ...                      (graphs)
    compare cells: 47 of 48 equal in every field but "seconds"; 1 different ...   (against certificates/cells: cell 40, section 6)
    compare cells: 48 of 48 equal in every field but "seconds" ...   (against certificates/rerun_reference/cells)
    compare bytes: 0 of 1 byte-identical ...                         (cells_final.csv against the original: the line of cell 40)
    compare bytes: 1 of 1 byte-identical ...                         (cells_final.csv against certificates/rerun_reference)

the step `tests` prints `ROUNDING TEST: ALL PASS`, and the step `final` prints `VERDICT: ALL CHECKS PASSED` twice
(shipped cells, rerun cells) and ends with "all ten range statements of THEOREMS.md (Theorems 1 and 2) follow from the
cell files: ok".

Without python-flint: `./run_chain.sh env manifest build_rig tests graphs final` runs everything of the check that
does not need Arb (manifest, sign and matrix-element tests, rounding test, lattice files, last step).

## 3. Full chain from scratch (about 40 minutes on one core; in the original run the energies alone took 1.5 hours on cores shared by many jobs)

    ./run_chain.sh full

Steps in order, each resumable (a finished step leaves `build/full/stamps/<step>`; `FORCE=1` repeats it; to continue
step by step use `YMGAP_BUILD=build/full ./run_chain.sh <step>`). In the step `final` the last-step verifier also runs
on the cells computed in the build folder. The step `tests` stops the chain if any test fails; it prints one compiler
warning about `rig.cpp` (its `main`, renamed by the test harness, has no return statement), which is expected. One job at a
time; `NICE="nice -n 10"` by default. Times: wall time of session R2's rerun on one core of the machine above;
in brackets the time of the original run where it is known.

| step | commands (see `run_chain.sh` for the literal lines) | output under `build/full/` | time | peak memory |
|---|---|---|---|---|
| `build_rig` | `g++ -O2 -std=c++17 -march=native -ffp-contract=off -frounding-math -fno-fast-math -include array -o rig rig.cpp` | `cells/rig` | 3 s | 0.2 GB |
| `build_ver` | `gcc -O2 -march=native -frounding-math -ffp-contract=off -o ver ver.c -lm` | `levels/ver` | 1 s | |
| `graphs` | `python3 src/cells/mkgraph.py` | `cells/graphs/` (24 files) | 1 s | |
| `levels` | `run.py p1 0-12`, `run.py r2 0-12`, `run.py ff10 0-12`, `run.py t22 0-12` | `levels/tables/` (130 files) | 1 s, 56 s, 2 s, 118 s | 0.5 GB |
| `levels2` | for k = 10, 11, 9, 12, 8, 7: `H1_CUT=56 H1_SHIFTS=<5/2,5/2,3,2,3,3> run.py t22 k`, then `merge2.py k` | `levels/tables2raw/`, `levels/tables2/` (36 files each) | 15 s each | 0.3 GB |
| `inputs` | `xz -dc inputs/p2_trial_lists/*.bin.xz`, hashes checked | `inputs/*.bin` (141 MB) | 10 s | |
| `en_small` | 8 runs of `rig ... -grow 38 ... -var` (t22 both twists, ff10, pf10, ff11, ff20, pf11, pf20), couplings j = 0..44 | `cells/energies/`, `cells/vec/` | 1 s | |
| `en_med` | 5 runs (t42 both twists, pf21, ff21, pf12), j = 0..44 | | 90 s [4 min] | 0.2 GB |
| `en_t44` | 2 runs `rig graphs/t44_<t>.txt ... -init p2:t44_tw<t>.bin`, j = 0..44 | | 65 to 90 s each [5 to 7 min each] | 0.5 GB |
| `en_hi` | 13 runs `-grow 45`, j = 45..48, files `*_hi.txt` | | 30 s | 0.2 GB |
| `en_22` | ff22, pf22: `-grow 43 1000000 8 -tf .1`, j = 33..48 | | 52 s, 28 s [5 min, 3 min] | 0.6 GB |
| `en_t44big` | 2 runs `-init p2:t44big_tw<t>.bin`, j = 33..48 | | 153 s, 179 s [10 min each] | 1.1 GB |
| `en_q3` | FF32, PF23 (with variance), FF33, PF43, j = 24..48 | | 30 s [3 min] | 0.3 GB |
| `en_t43` | t43_0 (`-grow 43 400000 8`), t43_0_big (`-grow 43 900000 10`), t43_1 (`-grow 43 700000 9`), t43_0_big2 (`-init vec/t43_0_big.vec`) | | 83 s, 307 s, 374 s, 257 s [7, 10, 10, 6 min] | 2.1 GB (2.6 GB in the original run) |
| `en_compare` | `tools/compare.py energies` | `COMPARISON.txt` | 1 s | |
| `cells_full` | the four `cell.py` commands of section 2 on the regenerated tables and energies | `cells/cells/` | 3 to 4 min [15 min] | 1.3 GB |
| `table`, `final` | as in section 2 | | 1 s | |

Expected result of `full` on the compiler and processor type of the original run: `build/full/COMPARISON.txt` begins
its nine summary lines with

    compare bytes: 24 of 24 byte-identical ...                       (lattice files)
    compare tables: 80 of 130 byte-identical; 50 different ...       (base tables; section 5)
    compare tables: 0 of 36 byte-identical; 36 different ...         (tables2raw: comment lines; a few level values by 1e-12)
    compare tables: 0 of 36 byte-identical; 36 different ...         (tables2: the same)
    compare energies: 40 of 40 byte-identical ...
    compare cells: 47 of 48 equal in every field but "seconds"; 1 different ...   (against the original cells: cell 40)
    compare cells: 48 of 48 equal in every field but "seconds" ...   (against certificates/rerun_reference/cells)
    compare bytes: 0 of 1 byte-identical ...                         (cells_final.csv against the original)
    compare bytes: 1 of 1 byte-identical ...                         (cells_final.csv against certificates/rerun_reference)

Every `DIFFERENT` line of a table reports level values that differ by at most 10^-12 or not at all (then only the
trial line or comment lines differ); these differences do not change any cell value. The step `final` prints
`VERDICT: ALL CHECKS PASSED` three times (shipped cells, rerun cells, the cells of the run). On another processor or
compiler the energy files may differ (section 5), and with them the last digits of some cells.

On a processor without AVX-512 the level tables cannot be regenerated (`ver.c`); `./run_chain.sh noavx` runs
everything else from scratch and takes the level tables from `certificates/` (step `cells_mixed`).

Memory stays below 3 GB in every step. Disk: about 1 GB under `build/full/` (the trial vectors).

Environment variables (set by `run_chain.sh`; needed when a program is run by hand):
`H1_WORK` (folder with the compiled `ver`, `data/`, `tables/`, `tables2raw/`, `tables2/`), `H1_TAB` (output folder of
`run.py`, default `$H1_WORK/tables/`), `H1_CUT`, `H1_SHIFTS` (options of the sharper runs), `H2_WORK` (folder with
`graphs/`, `energies/`, `vec/`, `cells/`, and the compiled `rig`), `H1_TABLES` (folder `tables/` read by `levels.py`;
the sharper tables are looked for in the folder obtained by replacing `/tables/` by `/tables2/` in that path, so no
other part of the path may contain `/tables/`), `P2_LISTS` (decompressed start lists), `OPENBLAS_NUM_THREADS=1`.

## 4. Expected hashes

Per file: `certificates/MANIFEST.sha256` (check with `cd certificates && sha256sum -c MANIFEST.sha256`).
Per folder, the digest printed by `cd <folder> && sha256sum * | sha256sum`:

| folder (under `certificates/`) | files | digest | a rerun is expected to give |
|---|---|---|---|
| `graphs/` | 24 | `9e2b15c3dbbeb89c5111d75b7a05b5ef2f8ddf71f5a0215781b8f13a3ba956f9` | the same bytes on any machine (integer program) |
| `energies/` | 40 | `ec172d9a122135209550e3d44f808b3646124efd2f864c578d366cd9e03a606e` | the same bytes on the same compiler and processor type (section 5) |
| `level_tables/tables/` | 130 | `52a73736d5114c9809bb41ab3b342fac41bd22163a64d5efbb7d994a759c409a` | NOT the same bytes (section 5) |
| `level_tables/tables2/` | 36 | `99016e8777d94e35eab6e335c20e3e1f00a511f1840024689fce53aa733493ec` | NOT the same bytes |
| `level_tables/tables2raw/` | 36 | `dc668c16f2ec9072693ed4d0ca8845198773fa86c01c2f4cb37b6fdbb7e94fe1` | NOT the same bytes |
| `cells/` (original files) | 48 | `e9acb3b684e9157b65796d5a712388663bf1b67796ed62b4075bc4a96865d899` | never the same bytes: each file contains its run time in the field `seconds`; compare with `tools/compare.py cells` |
| `rerun_reference/cells/` | 48 | `1fe5cf8289a99c6472d74e34b1b72081800f018ebb49446426e4c7bac768be4f` | equal in every field but `seconds` |

Single files: `cells_final.csv` `55b6cf4c81b254b0c0a3c6ab3d00b4cf7a76a9f7c22e904fcad24901c87d39a9` (original table);
`rerun_reference/cells_final.csv` `8644fa1bb390e3beff84505d029eacd635c5de9ab0919d816037cd46bef91073` (what `mkfinal.py`
writes after a rerun of the cells from the shipped inputs); `cells_exact.csv`
`8d7ca3256b96203a2831fc953305fc40fb1da0a0107c0aeed2fc96114c17c575`.
Start lists: `inputs/p2_trial_lists/SHA256SUMS` (compressed) and `SHA256SUMS.decompressed` (= the original files).
Trial vectors (not shipped): NOT-INCLUDED.md section 5.

## 5. What is deterministic and what is not

- **Lattice files**: integer arithmetic; byte-identical.
- **Trial energies**: part A of `rig` (choice of configurations, minimisation) is ordinary floating point compiled with
  `-march=native`; the random numbers have a fixed seed. On the same compiler and processor type the files are
  byte-identical (all 40, section 7). Elsewhere the search may choose other vectors; the enclosures are then different and equally valid,
  and the cells computed from them can differ in the last digits. Which path gives the expected hashes of the 4 x 4
  torus: the start lists of `inputs/p2_trial_lists/` with `-init p2:`. Without them (`-grow 38 600000 9`, as the
  original README suggests) other vectors and other hashes result.
- **Level tables**: LAPACK (through OpenBLAS) proposes the eigenvectors; the certified bound depends on them in the
  last printed decimal. A rerun on the original machine reproduced the structure of every table (levels counted,
  multiplicities, tail lines) and all level values up to differences of 10^-12 in a minority of entries, in both
  directions; `tools/compare.py tables` reports the largest difference. Both the shipped and the regenerated tables
  are certified by the same verifier. No hash can be promised.
- **Cells**: given the same tables and energies, equal in every field except `seconds`.

## 6. Known differences between the shipped certificates and a rerun

1. **Cell 40, [0.5, 0.5125].** `certificates/cells/free_40.json` is the original file: bound 0.02101 (family `4..8`).
   It was written before the energy file `t43_1.txt` existed; cell 40 uses the coupling j = 41, where that file
   contributes. With all 40 energy files the final programs give 0.02105 (`certificates/rerun_reference/cells/`).
   Both are valid bounds; the shipped one is weaker. Only the rectangle entry `4..8` (and with it `gap`) of cell 40
   differs; no statement of THEOREMS.md uses the rectangle entry of cell 40 as a minimum. The torus entry `tori>=8` of
   cell 40 (0.1112), identical in both files, is the minimum of the statement "sides >= 8: gap >= 0.1 for
   lambda <= 0.5125". The original table `cells_final.csv` differs from a rerun in the line of cell 40 only.
2. **Cells 0-23** were written by an earlier version of `cell.py` and `levels.py` (`src/cells/earlier_version/`).
   The final programs reproduce them exactly (all fields but `seconds`).
3. **Original run order.** The original README of the cell programs (`src/cells/original_run_scripts/README_H2.md`)
   lists the run scripts without `runq4.sh`, which produced `energies/t43_0.txt` and `t44_1_big.txt`; `runq3.sh` also
   started a job for the free 4 x 3 box (`FF43_0`) that was stopped and left no file. The scripts `runq2.sh` and
   `runq4.sh` contain waits and `pkill` lines of the original session and must not be run as they are.
   `run_chain.sh` issues the same `rig` command lines in a fixed order.
4. **Development files.** Five files `dev_free_*.json` of the original folder (uncertified inputs) are not shipped.

## 7. Reruns done so far

(Each is a reproducibility check by a session of the same model family. This section is updated with the commit.)

Session R1, packaging tests in the packaged tree (not a clean clone):
- `./run_chain.sh env manifest build_rig build_ver tests graphs`: tests passed, 24 of 24 lattice files identical.
- `./run_chain.sh cells_check table final`: 47 of 48 cells equal to the shipped ones, cell 40 as in section 6; 203 s.
- `./run_chain.sh en_small`: the 8 small energy files byte-identical to the shipped ones.
- `check_small.py t22_0 20 ff11_0 12 pf10_0 30` on the regenerated vectors: N, D, W inside, V below its bound.
- matrix elements of `rig.cpp` against the exact generator on the 4 x 3 torus, both twists: identical.
- dry run of all energy steps with a stand-in for `rig` that only records its arguments: the 40 `rig` command lines of
  `run_chain.sh` are identical to the 40 of session R2's rerun queue (which were taken from the original scripts
  independently).
- `./run_chain.sh check` in a fresh clone of the first commit: exactly the expected output of section 2; 306 s with the
  second core busy.
- `tests` with the rounding test of session R2: `PASS 1` to `PASS 4` (84 096 cases with FE_UPWARD, all enclosures
  hold; 52 151 violations without the rounding mode; 0 fused multiply-add instructions in the `rig` binary).
- `final` with `src/final_check/final_check.py` of session R2: `VERDICT: ALL CHECKS PASSED` on the shipped cells and
  on the rerun cells.
- the level-table programs in the packaged layout on a subset (`run.py p1 0-12`, `ff10 0-12`, `t22 12`, the sharper
  run for k = 12 and `merge2.py 12`; 53 s): 18 of 32 base tables byte-identical, the others equal up to 10^-12 in some
  level values or in the trial line only; the six sharper tables: all level values equal, comment lines differ.
- the two programs of `second_tier/exact_tier/`: outputs identical to the original outputs (145 s and 350 s).
- the steps `graphs en_compare cells_mixed table final` in a build folder into which the 40 energy files regenerated
  by session R2 had been copied (a stand-in for the steps `en_*`): 40 of 40 energies identical, cells 47 of 48 against
  the shipped ones and 48 of 48 against `rerun_reference`, last step passes on all three cell sets; 226 s.
- `tests/ver_test/test_ver.py` of session R2 on the `ver` built by `run_chain.sh`: 40 of 40 instances, no failure.
- **`./run_chain.sh full` in a fresh clone, end to end** (commit c763aa8, updated to 21c89f6 for the location of
  `COMPARISON.txt`; interrupted once by a restart of the machine during `en_t43` and resumed, which repeated that
  step): 38 minutes in all with the second core busy (levels 185 s, levels2 109 s, en_med 83 s, en_t44 136 s, en_hi
  35 s, en_22 145 s, en_t44big 418 s, en_q3 31 s, en_t43 893 s, cells_full 235 s); 974 MB under `build/full/`.
  Result: exactly the nine summary lines of section 3. Tables: 80 of 130 identical; of the 50 others, 36 have level
  values differing by at most 10^-12 and 14 differ only in the trial line; sharper tables: 4 of 36 with level values
  differing by 10^-12, 32 in comment lines only. Energies 40 of 40 identical. Cells computed from the regenerated
  tables and energies: 48 of 48 equal to `rerun_reference`, 47 of 48 equal to the original cells. Last step: passed
  three times.
- NOT run by R1: the mode `noavx` from end to end (its only step not in `full`, `cells_mixed`, was exercised as said
  above), the Lean files.

- the spot checks of session R2 in the packaged layout (`tests/lattice_spot_checks/`): `structure` 24 of 24 PASS,
  `sturm`, `ff10`, `levels` ALL PASS (`levels` identical to the author's output apart from run times).

Session R2 (clean rerun in its own folder from copies of the original sources, order fixed before any output was
compared; its report is archived at the public table, id in PROVENANCE.md when known):
- `rig` rebuilt with the flags above is byte-identical to the binary of the original run.
- Lattice files: 24 of 24 byte-identical.
- Trial energies from scratch, all 40 `rig` runs: **40 of 40 files byte-identical** to `certificates/energies/`.
- Level tables, complete (130 + 36 + 36): NOT byte-reproducible. Base tables: 80 of 130 byte-identical; in the other 50
  the structure (levels counted, multiplicities, tail lines) is identical and 796 level entries differ, each by exactly
  10^-12 (184 larger, 612 smaller). Sharper tables: 6 level entries differ by 10^-12, otherwise only comment lines.
  Cause: the eigenvectors proposed by LAPACK; deterministic with one thread on that machine, different with two.
- Cells from the shipped inputs: 47 of 48 equal; cell 40 as in section 6 (found by R2 and by R1 independently).
- Audit of the glue: the exact list of what was re-derived, what was only compared with the lemma statements, what
  was read line by line and what was NOT covered is in THEOREMS.md section 4, in the author's words. Shipped parts of
  it: `tests/rounding/` (directed rounding of `rig.cpp`), `tests/ver_test/` (the verifier `ver` of the level tables
  against exact rationals), `src/final_check/` (the last step with the standard library),
  `tests/lattice_spot_checks/` (lattice files, level tables, one free box, sign test with its own code).
- The compiled `ver` is byte-identical to the binary of the original run (SHA-256 `9aad41b2...d22b19`; the same hash
  came out of the packaged build of session R1).
- **An inequality used by the programs and stated by no lemma post: rho_f <= 1** (THEOREMS.md, hypothesis (f); post
  my0yyx0e-lstcv9). With the bound removed from copies of `prop.py` and `cell.py`, a rerun of all 48 cells from the
  shipped inputs leaves cells 0-38 and all torus entries unchanged, but gives 0.01222 instead of 0.01342 in cell 41
  and no bound in cell 42. The modified copies are not shipped.
- `./run_chain.sh check` in a fresh clone of this repository (commit cc41abe): every step passed, 247 s for the cells;
  `COMPARISON.txt` as announced in section 2. Its findings on that commit (a wrong sentence about cell 40; `check` and
  `full` sharing a build folder; tests that could not fail; `final` not looking at regenerated cells) are fixed in
  commit 82fdf08 and the commits after it.
- **`./run_chain.sh full` in a fresh clone (commit 82fdf08): every step passed, 37 min 31 s**, with the same counts as
  its own rerun and as the run of session R1: tables 80 of 130 identical and the rest within 10^-12 or in the trial line
  only, energies 40 of 40 identical, cells from the regenerated inputs 48 of 48 equal to `rerun_reference` and 47 of 48
  to the original cells, last step passed three times. (At that commit the summary file was written to `build/`
  instead of `build/full/`; fixed in 21c89f6.)
- `./run_chain.sh check` in a fresh clone of commit 21c89f6: passed, 3 min 57 s, `build/check/COMPARISON.txt` at the
  documented place with the announced lines. Between 82fdf08 and 21c89f6 no program, certificate or input file
  differs (one line of `run_chain.sh`, documentation, and the optional spot checks).
