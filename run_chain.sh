#!/bin/bash
# Runs the certified chain in resumable steps.  See REPRODUCE.md for times, memory and expected hashes.
#
#   ./run_chain.sh check        from the shipped certificates: tests, graphs, propagation (all 48 cells), table, comparison
#   ./run_chain.sh full         from scratch: level tables, graphs, trial energies, cells, table, comparison
#   ./run_chain.sh noavx        as full, but with the shipped level tables (for processors without AVX-512)
#   ./run_chain.sh <step> ...   single steps (names below); a finished step leaves build/stamps/<step> and is skipped
#   FORCE=1 ./run_chain.sh ...  run the steps again even if their stamp exists
#
# Everything is written under build/<mode>/ (build/check, build/full, build/noavx; build/steps for single steps), or under
# $YMGAP_BUILD if that is set (to continue a mode step by step: YMGAP_BUILD=build/full ./run_chain.sh en_t43).
# A folder that holds copies of the shipped energies (after cells_check) refuses the from-scratch steps, and the reverse.
# The folders src/ and certificates/ are never written to.
# Needs: bash, python3 (numpy, scipy, python-flint), g++, gcc, xz.  The step "final" needs the Python standard library only.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
[ $# -ge 1 ] || { sed -n 2,15p "$0"; exit 1; }
case "$1" in check|full|noavx) MODE_DIR="$1";; *) MODE_DIR="steps";; esac
BUILD="${YMGAP_BUILD:-$ROOT/build/$MODE_DIR}"     # one folder per mode, so that shipped and regenerated files never mix
export YMGAP_BUILD="$BUILD"                       # tools/compare.py appends its summary lines to $YMGAP_BUILD/COMPARISON.txt
PY="${PYTHON:-python3}"
NICE="${NICE:-nice -n 10}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export H1_WORK="$BUILD/levels" H2_WORK="$BUILD/cells" P2_LISTS="$BUILD/inputs"
mkdir -p "$BUILD/stamps" "$BUILD/log" "$H1_WORK" "$H2_WORK"/{graphs,energies,vec,cells,posts,log} "$P2_LISTS"
CXXFLAGS_RIG="-O2 -std=c++17 -march=native -ffp-contract=off -frounding-math -fno-fast-math -include array"
CFLAGS_VER="-O2 -march=native -frounding-math -ffp-contract=off"
J44=$(seq -s, 0 44); J33=$(seq -s, 33 48); J24=$(seq -s, 24 48); J32=$(seq -s, 32 48); J41=$(seq -s, 41 48)

say(){ echo "[run_chain $(date +%H:%M:%S)] $*"; }
step(){ # step <name> <function>
  local n="$1"; shift
  if [ -e "$BUILD/stamps/$n" ] && [ -z "${FORCE:-}" ]; then say "skip $n (done)"; return 0; fi
  say "start $n"; local t0=$SECONDS
  "$@" 2>&1 | tee "$BUILD/log/$n.log"
  touch "$BUILD/stamps/$n"; say "done $n ($((SECONDS-t0)) s)"
}

s_env(){
  $PY - <<'EOF'
import sys, platform
print('python', sys.version.split()[0], platform.machine())
for m in ('numpy', 'scipy', 'flint', 'mpmath'):
    try: print(m, __import__(m).__version__)
    except Exception as e: print(m, 'MISSING:', e)
EOF
  g++ --version | head -1; gcc --version | head -1; xz --version | head -1
  if grep -q avx512f /proc/cpuinfo 2>/dev/null; then echo "AVX-512F: present"; else echo "AVX-512F: NOT FOUND (src/levels/ver.c cannot run; the steps levels* need it)"; fi
}
s_build_rig(){ ( cd "$ROOT/src/cells" && g++ $CXXFLAGS_RIG -o "$H2_WORK/rig" rig.cpp ); echo "g++ $CXXFLAGS_RIG -o rig rig.cpp"; }
s_build_ver(){ ( cd "$ROOT/src/levels" && gcc $CFLAGS_VER -o "$H1_WORK/ver" ver.c -lm ); echo "gcc $CFLAGS_VER -o ver ver.c -lm"; }
fail(){ echo "FAIL: $*"; exit 1; }
s_tests(){
  # 1. sign test of session H3 (exact Haar integrals; needs numpy only)
  ( cd "$ROOT/tests/sign_test" && $PY haar_sign_test.py > "$BUILD/log/haar_sign_test.out" ) || fail "sign test did not run"
  cmp "$BUILD/log/haar_sign_test.out" "$ROOT/tests/sign_test/haar_sign_test.expected.txt" || fail "sign test: output differs from the expected file"
  echo "sign test (H3): output identical to the expected file"
  grep -q "<prod_p tr U_p> = 0.001953125" "$BUILD/log/haar_sign_test.out" || fail "sign test: +1/512 on the 3x3 torus not found"
  echo "sign test: <prod_p tr U_p> on the 3x3 torus = +1/512"
  # 2. matrix elements of rig.cpp against the generator of session H3, on the shipped graph files (signed rationals).
  #    The compiler warns that rig.cpp's main (renamed by the harness) has no return statement; that is expected.
  ( cd "$ROOT/tests/matrix_elements" && g++ $CXXFLAGS_RIG -o "$BUILD/nb_h2" nb_h2.cpp ) || fail "harness nb_h2 did not compile"
  NB_H2="$BUILD/nb_h2" GRAPHS="$ROOT/certificates/graphs" $PY "$ROOT/tests/matrix_elements/compare_rig_refgen.py" \
     ff10_0 ff11_0 ff20_0 ff21_0 ff22_0 pf10_0 pf11_0 pf12_0 pf20_0 pf21_0 pf22_0 t22_0 t22_1 t42_0 t42_1 t44_0 t44_1 > "$BUILD/log/compare_rig_refgen.out" || fail "matrix-element comparison (17 lattices) did not pass"
  cmp "$BUILD/log/compare_rig_refgen.out" "$ROOT/tests/matrix_elements/compare_rig_refgen.expected.txt" || fail "matrix elements (17 lattices): output differs from the expected file"
  echo "matrix elements of rig.cpp = generator (17 lattices): output identical to the expected file"
  NB_H2="$BUILD/nb_h2" GRAPHS="$ROOT/certificates/graphs" $PY "$ROOT/tests/matrix_elements/compare_rig_refgen.py" t43_0 t43_1 > "$BUILD/log/compare_rig_refgen_t43.out" || fail "matrix-element comparison (4x3 torus) did not pass"
  cmp "$BUILD/log/compare_rig_refgen_t43.out" "$ROOT/tests/matrix_elements/compare_rig_refgen_t43.expected.txt" || fail "matrix elements (4x3 torus): output differs from the expected file"
  echo "matrix elements of rig.cpp = generator on the 4x3 torus, both twists: output identical to the expected file"
  # 3. directed rounding (session R2): the interval primitives are cut out of rig.cpp, compiled with the certified flags and compared with
  #    exact rationals; the same binary without the rounding mode must FAIL; the real rig must refuse to run when fesetround is ignored.
  #    Needs g++, gcc, objdump.
  bash "$ROOT/tests/rounding/run.sh" "$BUILD/rounding" "$ROOT/src/cells/rig.cpp" "$H2_WORK/rig" "$ROOT/certificates/graphs/ff10_0.txt" || fail "rounding test"
}
s_graphs(){ $PY "$ROOT/src/cells/mkgraph.py"; $PY "$ROOT/tools/compare.py" bytes "$H2_WORK/graphs" "$ROOT/certificates/graphs" --strict; }

# ---- level tables (session H1's programs).  Needs AVX-512. ----
s_levels(){
  ( cd "$ROOT/src/levels"; export PYTHONPATH="$ROOT/src/levels${PYTHONPATH:+:$PYTHONPATH}"
    $NICE $PY run.py p1 0-12; $NICE $PY run.py r2 0-12; $NICE $PY run.py ff10 0-12; $NICE $PY run.py t22 0-12 )
  $PY "$ROOT/tools/compare.py" tables "$H1_WORK/tables" "$ROOT/certificates/level_tables/tables"
}
s_levels2(){
  mkdir -p "$H1_WORK/tables2raw" "$H1_WORK/tables2"
  ( cd "$ROOT/src/levels"; export PYTHONPATH="$ROOT/src/levels${PYTHONPATH:+:$PYTHONPATH}" H1_CUT=56 H1_TAB="$H1_WORK/tables2raw/"
    for x in 10:5/2 11:5/2 9:3 12:2 8:3 7:3; do k=${x%%:*}; H1_SHIFTS=${x##*:} $NICE $PY run.py t22 $k && $PY merge2.py $k; done )
  $PY "$ROOT/tools/compare.py" tables "$H1_WORK/tables2raw" "$ROOT/certificates/level_tables/tables2raw"
  $PY "$ROOT/tools/compare.py" tables "$H1_WORK/tables2" "$ROOT/certificates/level_tables/tables2"
}

# ---- trial energies (rig.cpp).  The commands are those of the original run scripts (src/cells/original_run_scripts). ----
s_inputs(){ for f in t44_tw0 t44_tw1 t44big_tw0 t44big_tw1; do xz -dc "$ROOT/inputs/p2_trial_lists/$f.bin.xz" > "$P2_LISTS/$f.bin"; done
  ( cd "$P2_LISTS" && sha256sum -c "$ROOT/inputs/p2_trial_lists/SHA256SUMS.decompressed" ); }
scratch_only(){ [ ! -e "$BUILD/SHIPPED_INPUTS" ] || { echo "REFUSED: $BUILD holds copies of the shipped energies (step cells_check ran here); use another build folder for from-scratch steps"; exit 1; }; }
rig(){ scratch_only; ( cd "$H2_WORK" && $NICE ./rig "$@" ); }
s_en_small(){ # runsmall.sh
  r(){ echo "== $1 $2"; rig graphs/$1.txt energies/$1.txt 80 $J44 -grow 38 $2 $3 -var -lg $4 -save vec/$1.vec | tail -7; }
  r t22_0 20000 9 15; r t22_1 20000 9 15; r ff10_0 5000 9 15; r pf10_0 5000 9 15; r ff11_0 40000 9 9; r ff20_0 40000 9 9; r pf11_0 60000 9 9; r pf20_0 60000 9 9; }
s_en_med(){ # runmed.sh
  r(){ echo "== $1 $2"; rig graphs/$1.txt energies/$1.txt 80 $J44 -grow 38 $2 $3 -tf .1 -var -lg $4 -save vec/$1.vec | tail -9; }
  r t42_0 60000 8 5; r t42_1 60000 8 5; r pf21_0 80000 8 5; r ff21_0 80000 8 5; r pf12_0 100000 8 5; }
s_en_t44(){ # run44.sh
  for t in 0 1; do echo "== t44_$t"; rig graphs/t44_$t.txt energies/t44_$t.txt 80 $J44 -init p2:"$P2_LISTS"/t44_tw$t.bin -save vec/t44_$t.vec; done; }
s_en_hi(){ # runq2.sh, first part
  r(){ echo "== $1 $2"; rig graphs/$1.txt energies/$1_hi.txt 80 45,46,47,48 -grow 45 $2 $3 -tf $5 -var -lg $4 -save vec/$1_hi.vec | { grep -v grow || true; }; }
  for s in t22_0 t22_1 ff10_0 pf10_0 ff11_0 ff20_0 pf11_0 pf20_0; do r $s 60000 9 4 .03; done
  r t42_0 90000 8 4 .1; r t42_1 90000 8 4 .1; r pf21_0 80000 8 4 .1; r ff21_0 80000 8 4 .1; r pf12_0 100000 8 4 .1; }
s_en_22(){ # runq2.sh, second part
  for s in ff22_0 pf22_0; do echo "== $s"; rig graphs/$s.txt energies/$s.txt 80 $J33 -grow 43 1000000 8 -tf .1 -save vec/$s.vec; done; }
s_en_t44big(){ # runq2.sh (twist 0) and runq4.sh (twist 1), same command
  for t in 0 1; do echo "== t44big_$t"; rig graphs/t44_$t.txt energies/t44_${t}_big.txt 80 $J33 -init p2:"$P2_LISTS"/t44big_tw$t.bin -save vec/t44_${t}_big.vec; done; }
s_en_q3(){ # runq3.sh without its last job (FF43_0), which was stopped in the original run and left no file
  r(){ echo "== $1 $2"; rig graphs/$1.txt energies/$1.txt 80 $J24 -grow 43 $2 $3 -tf .1 ${5:-} -lg $4 -save vec/$1.vec; }
  r FF32_0 80000 8 6 -var; r PF23_0 80000 8 6 -var; r FF33_0 800000 8 5; r PF43_0 700000 8 5; }
s_en_t43(){ # runq4.sh (first job), runq5.sh, runq7.sh
  rig graphs/t43_0.txt energies/t43_0.txt 80 $J32 -grow 43 400000 8 -tf .1 -var -lg 3 -save vec/t43_0.vec
  rig graphs/t43_0.txt energies/t43_0_big.txt 80 41,42,43,44 -grow 43 900000 10 -tf .06 -var -lg 2 -save vec/t43_0_big.vec
  rig graphs/t43_1.txt energies/t43_1.txt 80 $J41 -grow 43 700000 9 -tf .06 -var -lg 2 -save vec/t43_1.vec
  rig graphs/t43_0.txt energies/t43_0_big2.txt 80 45,46,47,48 -init vec/t43_0_big.vec -var -lg 2; }
s_en_compare(){ scratch_only; $PY "$ROOT/tools/compare.py" energies "$H2_WORK/energies" "$ROOT/certificates/energies"; }

# ---- propagation ----
use_certificates(){ # check mode: graphs and energies of the certificates, level tables of the certificates
  if ls "$BUILD"/stamps/en_* >/dev/null 2>&1; then echo "REFUSED: $BUILD holds regenerated energies; use another build folder for cells_check"; exit 1; fi
  touch "$BUILD/SHIPPED_INPUTS"
  cp -f "$ROOT"/certificates/energies/*.txt "$H2_WORK/energies/"; cp -f "$ROOT"/certificates/graphs/*.txt "$H2_WORK/graphs/"
  export H1_TABLES="$ROOT/certificates/level_tables/tables"; echo "inputs: certificates/energies, certificates/level_tables"; }
use_build(){ scratch_only; export H1_TABLES="$H1_WORK/tables"; echo "inputs: build/cells/energies, build/levels/tables{,2}"; }
use_mixed(){ scratch_only; export H1_TABLES="$ROOT/certificates/level_tables/tables"; echo "inputs: build/cells/energies (regenerated), certificates/level_tables"; }
s_cells(){ # runcells.sh (final run): the T0 lists and subcell numbers of the original
  ( cd "$ROOT/src/cells"; export PYTHONPATH="$ROOT/src/cells${PYTHONPATH:+:$PYTHONPATH}"   # cell.py imports levels.py and prop.py from its own folder
    $NICE $PY cell.py 0 24 5,5.5,7 2
    $NICE $PY cell.py 24 32 4.5,5,5.5,6.5 2,4
    $NICE $PY cell.py 32 41 4.5,5,5.5,6,6.5 2,4
    $NICE $PY cell.py 41 48 4.5,5,5.5,6,6.5 2,4,8 )
  $PY "$ROOT/tools/compare.py" cells "$H2_WORK/cells" "$ROOT/certificates/cells"                    # original files: cell 40 differs, see REPRODUCE.md section 6
  $PY "$ROOT/tools/compare.py" cells "$H2_WORK/cells" "$ROOT/certificates/rerun_reference/cells"; }   # rerun of the final programs on the certificate inputs
s_table(){ cp -f "$ROOT/src/cells/posts/final.md" "$H2_WORK/posts/final.md"
  ( cd "$H2_WORK" && $PY "$ROOT/src/cells/mkfinal.py" > "$BUILD/log/mkfinal.out" ) && echo "mkfinal.py: wrote posts/cells_final.csv"
  $PY "$ROOT/tools/compare.py" bytes "$H2_WORK/posts/cells_final.csv" "$ROOT/certificates/cells_final.csv"
  $PY "$ROOT/tools/compare.py" bytes "$H2_WORK/posts/cells_final.csv" "$ROOT/certificates/rerun_reference/cells_final.csv"; }
s_manifest(){ ( cd "$ROOT/certificates" && sha256sum -c --quiet MANIFEST.sha256 && echo "certificates/MANIFEST.sha256: all files match" ); }
s_final(){ # Python standard library only
  $PY "$ROOT/src/final_check/final_check.py" "$ROOT/certificates"                    # session R2: statements from the shipped cells; 1x1 box; constants
  $PY "$ROOT/src/final_check/final_check.py" "$ROOT/certificates/rerun_reference"    # the same on the rerun cells (cell 40 = 0.02105)
  $PY "$ROOT/tools/export_exact.py" --check "$ROOT/certificates"                     # session R1: tables agree with the cells; ten range statements
  if [ -e "$H2_WORK/cells/free_47.json" ]; then echo "--- the cells computed in this build folder:"; $PY "$ROOT/src/final_check/final_check.py" "$H2_WORK"; fi; }

run(){ case "$1" in
  env) step env s_env;; manifest) step manifest s_manifest;; build_rig) step build_rig s_build_rig;; build_ver) step build_ver s_build_ver;;
  tests) step tests s_tests;; graphs) step graphs s_graphs;; levels) step levels s_levels;; levels2) step levels2 s_levels2;;
  inputs) step inputs s_inputs;; en_small) step en_small s_en_small;; en_med) step en_med s_en_med;; en_t44) step en_t44 s_en_t44;;
  en_hi) step en_hi s_en_hi;; en_22) step en_22 s_en_22;; en_t44big) step en_t44big s_en_t44big;; en_q3) step en_q3 s_en_q3;;
  en_t43) step en_t43 s_en_t43;; en_compare) step en_compare s_en_compare;;
  cells_check) use_certificates; step cells_check s_cells;;
  cells_full) use_build; step cells_full s_cells;;
  cells_mixed) use_mixed; step cells_mixed s_cells;;
  table) step table s_table;; final) step final s_final;;
  check) for s in env manifest build_rig tests graphs cells_check table final; do run $s; done;;
  noavx) for s in env manifest build_rig tests graphs inputs en_small en_med en_t44 en_hi en_22 en_t44big en_q3 en_t43 en_compare cells_mixed table final; do run $s; done;;
  full) for s in env manifest build_rig build_ver tests graphs levels levels2 inputs en_small en_med en_t44 en_hi en_22 en_t44big en_q3 en_t43 en_compare cells_full table final; do run $s; done;;
  *) echo "unknown step $1"; exit 2;; esac; }
for a in "$@"; do run "$a"; done
