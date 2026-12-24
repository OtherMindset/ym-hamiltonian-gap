#!/bin/bash
cd "$(dirname "$0")"; export OPENBLAS_NUM_THREADS=1 H1_CUT=56 H1_TAB="${H1_WORK:?set H1_WORK}/tables2raw/"
for x in 10:5/2 11:5/2 9:3 12:2 8:3 7:3; do k=${x%%:*}; H1_SHIFTS=${x##*:} python3 run.py t22 $k && python3 merge2.py $k; done
echo ALLDONE
