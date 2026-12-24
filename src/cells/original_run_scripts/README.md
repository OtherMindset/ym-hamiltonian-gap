# Original run scripts of the cell programs (record only; do not run)

The scripts with which the authoring session produced `certificates/energies/` and `certificates/cells/`, copied with
their absolute paths replaced by `$H2_WORK` and `$P2_LISTS` (PROVENANCE.md). They are kept as the record of the exact
`rig` and `cell.py` command lines. They are NOT the way to reproduce: `runq2.sh` and `runq4.sh` contain waits on
other processes and `pkill` lines that belonged to the scheduling of that session, `runq3.sh` starts a job (FF43_0)
that was stopped in the original run, `runq6.sh` (half-step couplings) was not part of the final result, and
`README_H2.md` lists the run order without `runq4.sh`. The same command lines, in a fixed order and without the
waits, are in `run_chain.sh` at the top of the repository.

Which script wrote which energy file: `runsmall.sh`: the 8 small lattices, j = 0..44; `runmed.sh`: t42 (both twists),
pf21, ff21, pf12; `run44.sh`: t44_0, t44_1; `runq2.sh`: all `*_hi.txt`, ff22_0, pf22_0, t44_0_big; `runq3.sh`: FF32_0,
PF23_0, FF33_0, PF43_0; `runq4.sh`: t43_0, t44_1_big; `runq5.sh`: t43_0_big; `runq7.sh`: t43_1, t43_0_big2;
`runcells.sh`: the cells.
