#!/bin/bash
# final run, one version of the programs
cd "$(dirname "$0")"
[ -n "$SKIPLOW" ] || python3 cell.py 0 24 5,5.5,7 2
python3 cell.py 24 32 4.5,5,5.5,6.5 2,4; python3 cell.py 32 41 4.5,5,5.5,6,6.5 2,4
while [ -n "$WAITBIG" ] && ! grep -q ALLDONE7 log/q7.log; do sleep 5; done
python3 cell.py 41 48 4.5,5,5.5,6,6.5 2,4,8
