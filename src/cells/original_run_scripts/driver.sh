#!/bin/bash
# complete certificate from scratch (energies: about 25 min on a free core; cells: about 12 min)
set -e; cd "$(dirname "$0")"; mkdir -p graphs energies vec cells log
python3 mkgraph.py; g++ -O2 -std=c++17 -march=native -ffp-contract=off -frounding-math -fno-fast-math -include array -o rig rig.cpp
[ -n "$SKIP_ENERGIES" ] || { ./runsmall.sh; ./runmed.sh; ./run44.sh; ./runq2.sh; }
./runcells.sh; python3 tab.py 0
