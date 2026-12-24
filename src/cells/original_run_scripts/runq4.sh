#!/bin/bash
cd "${H2_WORK:?set H2_WORK}"
while [ ! -s energies/t44_0_big.txt ]; do sleep 2; done
pkill -f runq2.sh; pkill -f 'rig graphs/t44_1.txt energies/t44_1_big'
renice -n 10 $$ >/dev/null; echo "== t43_0"; date; ./rig graphs/t43_0.txt energies/t43_0.txt 80 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48 -grow 43 400000 8 -tf .1 -var -lg 3 -save vec/t43_0.vec 2>&1
echo "== t44big_1"; date; ./rig graphs/t44_1.txt energies/t44_1_big.txt 80 33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48 -init p2:"${P2_LISTS:?set P2_LISTS}"/t44big_tw1.bin -save vec/t44_1_big.vec 2>&1
echo ALLDONE; date
