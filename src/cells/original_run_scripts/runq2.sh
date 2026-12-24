#!/bin/bash
cd "${H2_WORK:?set H2_WORK}"
while pgrep -f 'rig graphs/t44_1' >/dev/null; do sleep 3; done
J=45,46,47,48
r(){ echo "== $1 $2"; date; ./rig graphs/$1.txt energies/$1_hi.txt 80 $J -grow 45 $2 $3 -tf $5 -var -lg $4 -save vec/$1_hi.vec 2>&1 | grep -v grow; }
for s in t22_0 t22_1 ff10_0 pf10_0 ff11_0 ff20_0 pf11_0 pf20_0; do r $s 60000 9 4 .03; done
r t42_0 90000 8 4 .1; r t42_1 90000 8 4 .1; r pf21_0 80000 8 4 .1; r ff21_0 80000 8 4 .1; r pf12_0 100000 8 4 .1
for s in ff22_0 pf22_0; do echo "== $s"; date; ./rig graphs/$s.txt energies/$s.txt 80 33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48 -grow 43 1000000 8 -tf .1 -save vec/$s.vec 2>&1; done
for t in 0 1; do echo "== t44big_$t"; date; ./rig graphs/t44_$t.txt energies/t44_${t}_big.txt 80 33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48 -init p2:"${P2_LISTS:?set P2_LISTS}"/t44big_tw$t.bin -save vec/t44_${t}_big.vec 2>&1; done
echo ALLDONE; date
