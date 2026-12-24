#!/usr/bin/env python3
"""Integer-scaled copy of the cell certificates, and a consistency check.  Python standard library only (author: session R1).

  export_exact.py --write CERT    writes CERT/cells_exact.csv from CERT/cells/free_*.json
  export_exact.py --check CERT    checks that CERT/cells_exact.csv and CERT/cells_final.csv say what the cell files say,
                                  and prints the range statements that follow from the cell files (exact arithmetic)

cells_exact.csv: one line per cell [j/80,(j+1)/80].  Every bound is an integer B meaning "gap >= B/100000"; the decimal
numbers of the cell files have five places and are read as exact decimals, so no number is changed.  0 means: no bound.
This is NOT the independent final-arithmetic checker (that one, by session R2, is src/final_check/)."""
import sys, os, json, glob
from fractions import Fraction as Fr
from decimal import Decimal
FAM = ['N2=1', 'N2=2', 'N2=3', '4..8', '8..16', '>=16']; TOR = ['tori>=4', 'tori>=8']; S = 100000
def scaled(x):
    v = Fr(Decimal(str(x))) * S; assert v.denominator == 1, x; return int(v)
def rows(cert):
    out = []
    for j in range(48):
        c = json.load(open(os.path.join(cert, 'cells', 'free_%02d.json' % j)), parse_float=Decimal)
        assert c['la'] == '%d/80' % j and c['lb'] == '%d/80' % (j + 1) and c['uncertified_inputs'] == [], j
        p = [scaled(c['pieces'][f][0]) if f in c['pieces'] else 0 for f in FAM]; t = [scaled(c['tori'][k][0]) if k in c['tori'] else 0 for k in TOR]
        g = scaled(c['gap']); assert g == min(p), (j, g, p)                      # the cell's gap is the minimum over the six families
        out.append([j, j + 1, 80, g] + p + t)
    return out
HEAD = 'j0,j1,den,rect_all,N2=1,N2=2,N2=3,N2 in 4..8,N2 in 8..16,N2>=16,tori sides>=4,tori sides>=8'
def text(R): return '# bounds scaled by 100000: gap >= B/100000 for every lambda in [j0/den, j1/den]; 0 = no bound; families N1 >= N2; 1x1 box not included\n' + HEAD + '\n' + ''.join(','.join(map(str, r)) + '\n' for r in R)
def run_len(R, col):
    n = 0
    while n < len(R) and R[n][col] > 0: n += 1
    return n
def main():
    mode, cert = sys.argv[1], sys.argv[2]; R = rows(cert); fn = os.path.join(cert, 'cells_exact.csv')
    if mode == '--write': open(fn, 'w').write(text(R)); print('wrote', fn); return
    assert open(fn).read() == text(R), 'cells_exact.csv does not match the cell files'; print('cells_exact.csv = cell files: ok (48 cells)')
    L = [l.strip().split(',') for l in open(os.path.join(cert, 'cells_final.csv')) if l[0] != '#'][1:]; assert len(L) == 48
    for r, l in zip(R, L):
        assert l[0] == '%d/80' % r[0] and l[1] == '%d/80' % r[1]
        v = [l[2]] + [x.split('(')[0] for x in l[3:9]] + l[9:11]; assert [scaled(x) for x in v] == r[3:], (r, l)
    print('cells_final.csv = cell files: ok')
    nr, n4, n8 = run_len(R, 3), run_len(R, 10), run_len(R, 11)
    def mn(col, n): return Fr(min(r[col] for r in R[:n]), S)
    print('free rectangles (all N1 >= N2 >= 1 except 1x1): positive bound on cells 0..%d, i.e. lambda in [0, %s]; minimum %s = %.5f' % (nr - 1, Fr(nr, 80), mn(3, nr), mn(3, nr)))
    for lam in ('3/10', '2/5', '9/20', '19/40', '1/2', '21/40'):
        n = int(Fr(lam) * 80); print('   lambda <= %s: minimum over cells 0..%d = %.5f' % (lam, n - 1, mn(3, n)))
    print('tori, sides >= 4: positive bound for lambda in [0, %s]; minimum %.5f' % (Fr(n4, 80), mn(10, n4)))
    print('tori, sides >= 8: positive bound for lambda in [0, %s]; minimum %.5f' % (Fr(n8, 80), mn(11, n8)))
    n01 = 0
    while R[n01][11] >= S // 10: n01 += 1
    print('tori, sides >= 8: bound >= 0.1 for lambda in [0, %s]' % Fr(n01, 80))
    claims = [(3, nr, 43, '77/10000'), (3, 24, 24, '72/1000'), (3, 32, 32, '58/1000'), (3, 36, 36, '47/1000'), (3, 38, 38, '40/1000'), (3, 40, 40, '28/1000'), (3, 42, 42, '13/1000'),
              (10, n4, 43, '33/1000'), (11, n8, 47, '31/10000'), (11, n01, 41, '1/10')]
    for col, n, need, b in claims:
        assert n >= need and mn(col, need) >= Fr(b), (col, n, need, b)
    print('all ten range statements of THEOREMS.md (Theorems 1 and 2) follow from the cell files: ok')
if __name__ == '__main__': main()
