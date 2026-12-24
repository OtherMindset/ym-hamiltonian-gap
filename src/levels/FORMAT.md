# Format of the certified level tables (H1 -> H2). Version 1, 23 Dec 2026

Directory: certificates/level_tables/tables/ (sharper tables for k = 7..12: certificates/level_tables/tables2/). One plain-text file per (box, flux sector, magnetic twist, coupling):

    L_<box>_<sector>_<twist>_<k>.txt        coupling lambda = k/20 EXACTLY (rational), k = 00, 01, ..., 12

    box:    p1  = one plaquette, class functions (sector "0")
            r2  = ring of 2 plaquettes with free rims, cylinder P2 calls pf(1,0) (sector "0" even, "1" odd: parity of the ring flux)
            t22 = 2x2 torus (sectors "00", "01", "11"; sector "10" = "01" by the lattice symmetry x<->y, no file)
            ff10 = free 2x1 box (sector "0")   [extra, not used by P2]
    twist:  0 or 1 (1: tr U_p -> -tr U_p on one plaquette). p1, r2, ff10: only 0 (free boxes: the sign can be gauged away
            by a link flip; the ring with free rims too).

A file is complete only if its last line is `END`. Files are written to a temporary name and renamed, so a file that exists is whole.

Lines (fields separated by blanks; lines starting with # are comments):

    BOX t22
    SECTOR 00
    TWIST 0
    LAMBDA 1/20                 rational
    NLEV 293288                 number of levels covered by the L lines, multiplicities counted
    L <value> <mult>            value: decimal, rounded DOWN. Sorted, non-decreasing. Write out each value mult times and call the
                                list l_0 <= l_1 <= ... <= l_{NLEV-1}; then  E_n >= l_n  for n < NLEV, where E_0 <= E_1 <= ... are ALL
                                levels of K_lambda (twisted if TWIST 1) in this sector on gauge-invariant functions, with multiplicity.
    T <theta> <e> <s> <C> <E>   tail, decimals rounded in the safe direction. For every t with t*(1-theta) >= s:
                                log sum_{n >= NLEV} exp(-t E_n) <= C - (t*(1-theta) - s)*E - t*theta*e.
                                Several lines: each is valid by itself; take the minimum over the lines that apply at your t.
    R <rho> <var>               optional: a trial vector in this sector with K-expectation <= rho (rounded UP, so E_0 <= rho) and
                                variance ||(K - mean)psi||^2 <= var (rounded UP); usable for Temple's inequality.
    END

Trace bound from a file:  Tr_sector exp(-t K) <= sum_L mult*exp(-t*value) + exp(min over T lines).
All decimals are exact decimal numbers (not bare doubles): read them as rationals / Arb balls.
At lambda = 0 the values are the exact levels of the electric energy.
