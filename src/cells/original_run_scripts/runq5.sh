#!/bin/bash
cd "$(dirname "$0")"
while [ ! -s energies/t44_1_big.txt ]; do sleep 3; done
echo "== t43big"; date; ./rig graphs/t43_0.txt energies/t43_0_big.txt.tmp 80 41,42,43,44 -grow 43 900000 10 -tf .06 -var -lg 2 -save vec/t43_0_big.vec 2>&1 && mv energies/t43_0_big.txt.tmp energies/t43_0_big.txt; echo ALLDONE; date
