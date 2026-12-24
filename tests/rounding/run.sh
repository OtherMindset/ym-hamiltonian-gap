#!/bin/bash
# Rounding-mode test for rig.cpp (author: session R2, round 4).
# usage: run.sh SCRATCH_DIR RIG_CPP [RIG_BINARY GRAPH_FILE]
# It PASSES only if (1) the interval primitives of rig.cpp, compiled with the flags of the certified build and run with FE_UPWARD,
# enclose the exact results in every random case (checked in exact rationals by check_round.py), (2) the SAME binary run without
# setting the rounding mode violates the enclosures (so the test has the power to see an ignored rounding mode), (3) a build without
# -frounding-math is detected by rig.cpp's own self-test upward(), and (4, if a rig binary and a graph file are given) the real
# program refuses to run when fesetround is silently ignored (LD_PRELOAD shim) and writes no energy file.
# Needs g++, python3 (standard library only). The primitives are cut out of RIG_CPP itself, so the test follows the source.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"; S="$1"; SRC="$2"; RIG="${3:-}"; GRAPH="${4:-}"; mkdir -p "$S" || exit 2
FLAGS="-O2 -std=c++17 -march=native -ffp-contract=off -frounding-math -fno-fast-math"
{ sed -n '/^#include <cstdio>/,/^using namespace std;/p' "$SRC"; echo '#include <array>'; grep -m1 '^void die(' "$SRC"
  sed -n '/^struct I{double n,h;};/,/^bool upward()/p' "$SRC"; cat "$HERE/driver.inc"; } > "$S/round_test.cpp"
for pat in 'static inline I iadd' 'static inline I imul' 'I rig_w(int sn,u64 num,u64 den)' 'void rig_acc(' 'bool upward()'; do
  grep -qF "$pat" "$S/round_test.cpp" || { echo "FAIL: could not cut '$pat' out of $SRC"; exit 1; }; done
g++ $FLAGS -o "$S/rt" "$S/round_test.cpp" || { echo "FAIL: build"; exit 1; }
g++ -O2 -std=c++17 -march=native -ffp-contract=off -fno-fast-math -o "$S/rt_nrm" "$S/round_test.cpp" || { echo "FAIL: build 2"; exit 1; }
"$S/rt" 1 20000 > "$S/up.txt"; "$S/rt" 0 20000 > "$S/near.txt"; "$S/rt_nrm" 1 2000 > "$S/nrm.txt"
python3 "$HERE/check_round.py" "$S/up.txt" > "$S/up.res"; python3 "$HERE/check_round.py" "$S/near.txt" > "$S/near.res"
ok=1
grep -q '^G upward()=1 fegetround==FE_UPWARD:1' "$S/up.txt" && grep -q '^VERDICT ALL ENCLOSURES HOLD' "$S/up.res" && echo "PASS 1: with FE_UPWARD all enclosures hold ($(grep '^cases' "$S/up.res"))" || { echo "FAIL 1: enclosure violated with FE_UPWARD"; cat "$S/up.res"; ok=0; }
grep -q '^VERDICT ENCLOSURE FAILURES' "$S/near.res" && echo "PASS 2: without the rounding mode the same binary violates them ($(grep '^VERDICT' "$S/near.res"))" || { echo "FAIL 2: the test cannot see an ignored rounding mode"; ok=0; }
grep -q '^G upward()=0' "$S/nrm.txt" && echo "PASS 3: a build without -frounding-math is caught by upward()" || { echo "FAIL 3: upward() does not catch a build without -frounding-math"; ok=0; }
if [ -n "$RIG" ] && [ -n "$GRAPH" ]; then
  gcc -shared -fPIC -o "$S/nofe.so" "$HERE/nofe.c" || { echo "FAIL: shim build"; exit 1; }
  "$RIG" "$GRAPH" "$S/e_ok.txt" 80 0,20,40 -grow 38 300 3 -var > "$S/ok.log" 2>&1; a=$?
  LD_PRELOAD="$S/nofe.so" "$RIG" "$GRAPH" "$S/e_nofe.txt" 80 0,20,40 -grow 38 300 3 -var > "$S/nofe.log" 2>&1; b=$?
  if [ $a -eq 0 ] && [ -s "$S/e_ok.txt" ] && [ $b -eq 3 ] && grep -q 'FATAL rounding mode' "$S/nofe.log" && [ ! -e "$S/e_nofe.txt" ]; then echo "PASS 4: rig runs normally (exit 0) and aborts with 'FATAL rounding mode' (exit 3, no output file) when fesetround is ignored"
  else echo "FAIL 4: normal exit $a, exit with ignored fesetround $b"; ok=0; fi
  echo "fused multiply-add instructions in the rig binary: $(objdump -d --no-show-raw-insn "$RIG" 2>/dev/null | grep -c -E 'vf(n)?m(add|sub)')"
fi
[ $ok -eq 1 ] && { echo "ROUNDING TEST: ALL PASS"; exit 0; } || { echo "ROUNDING TEST: FAILED"; exit 1; }
