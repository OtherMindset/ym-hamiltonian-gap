#!/bin/bash
# half-step couplings for the tori: lambda = j/160, j odd
cd "$(dirname "$0")"
while ! grep -q ALLDONE log/q5.log; do sleep 3; done
J=85,87,89,91,93,95
for s in t22_0 t22_1; do ./rig graphs/$s.txt energies/${s}_h.txt 160 $J -init vec/${s}_hi.vec -var 2>&1 | tail -1; done
for s in t42_0 t42_1; do ./rig graphs/$s.txt energies/${s}_h.txt 160 $J -init vec/${s}_hi.vec -var -lg 3 2>&1 | tail -1; done
date; ./rig graphs/t43_0.txt energies/t43_0_h.txt 160 $J -init vec/t43_0.vec -var -lg 3 2>&1 | tail -1
for t in 0 1; do date; ./rig graphs/t44_$t.txt energies/t44_${t}_h.txt 160 $J -init vec/t44_${t}_big.vec 2>&1 | tail -1; done
echo ALLDONE6; date
