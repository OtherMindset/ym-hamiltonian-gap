#!/bin/bash
cd "${H2_WORK:?set H2_WORK}"
J=24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48
r(){ echo "== $1 $2"; date; ./rig graphs/$1.txt energies/$1.txt 80 $J -grow 43 $2 $3 -tf .1 $5 -lg $4 -save vec/$1.vec 2>&1 ; }
r FF32_0 80000 8 6 -var; r PF23_0 80000 8 6 -var; r FF33_0 800000 8 5; r PF43_0 700000 8 5; r FF43_0 700000 8 5
echo Q3DONE
