#!/bin/bash
cd "$(dirname "$0")"
J=41,42,43,44,45,46,47,48
echo tw1; date; ./rig graphs/t43_1.txt energies/t43_1.txt.tmp 80 $J -grow 43 700000 9 -tf .06 -var -lg 2 -save vec/t43_1.vec 2>&1 | tail -n 5; mv energies/t43_1.txt.tmp energies/t43_1.txt
echo tw0; date; ./rig graphs/t43_0.txt energies/t43_0_big2.txt.tmp 80 45,46,47,48 -init vec/t43_0_big.vec -var -lg 2 2>&1 | tail -n 5; mv energies/t43_0_big2.txt.tmp energies/t43_0_big2.txt
echo ALLDONE7; date
