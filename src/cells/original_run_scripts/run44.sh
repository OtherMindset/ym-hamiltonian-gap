#!/bin/bash
cd "${H2_WORK:?set H2_WORK}"
J=0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44
for t in 0 1; do echo "== t44_$t"; date; ./rig graphs/t44_$t.txt energies/t44_$t.txt 80 $J -init p2:"${P2_LISTS:?set P2_LISTS}"/t44_tw$t.bin -save vec/t44_$t.vec 2>&1; done
