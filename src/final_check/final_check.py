#!/usr/bin/env python3
"""final_check.py -- last-step verifier for the cell certificates of the Hamiltonian gap bounds.

Python standard library only (int, fractions, decimal, json). No python-flint, no numpy.
Author: session R2 (round 4), written without using cell.py / prop.py / levels.py as code; the formulas checked in
part C are quoted from the statement of the scale-closing constants and re-evaluated independently.

What it does
  A. (exact rationals)  Reads cells/free_00.json ... free_47.json and checks that every claimed statement
     "gap >= b for all lambda <= L" follows from the cells: the cells cover [0, L] without holes, every cell is
     marked as resting on certified inputs only, each cell's 'gap' is the minimum of its six families, and the
     minimum over the cells is >= b. Decimal numbers in the files are read as exact rationals.
  B. (exact rationals)  The 1x1 box is not one of the six families of the cells. Its operator on gauge-invariant
     functions is K = 2C + lambda (2 - tr X) on class functions of SU(2): in the characters n = 0, 1, 2, ...
     (n = twice the spin) it is tridiagonal with diagonal n(n+2)/2 + 2 lambda and off-diagonal -lambda.
     For every cell [j/80,(j+1)/80] the program proves  E_1 - E_0 >= r1(j) - r0(j+1) > 0  where
       r1(j)  <= E_1 at lambda = j/80      (Sturm count of the decoupled truncation, exact pivots),
       r0(j+1) >= E_0 at lambda = (j+1)/80 (Sturm count of the Rayleigh-Ritz truncation, exact pivots),
     and E_n(lambda) is non-decreasing in lambda because 2 - tr X >= 0.
  C. (decimal arithmetic, 130 digits, SAMPLING: a numerical consistency check, not a proof)  The five constants
     that close the infimum over all scales (strip, box, tori) are tested against their defining inequalities
     on a grid and on random points of the stated domains.

Exit status 0 if every check passes, 1 otherwise.     usage: final_check.py DIR   (DIR = a folder with free_NN.json, or a folder that contains cells/)
"""
import sys, os, json, random
from fractions import Fraction as Fr
from decimal import Decimal as De, getcontext

OK = True
def check(cond, text):
    global OK
    print(('PASS  ' if cond else 'FAIL  ') + text)
    if not cond: OK = False

# ---------------------------------------------------------------- A. cells -> statements
DEN, NCELL = 80, 48
FAMILIES = ['N2=1', 'N2=2', 'N2=3', '4..8', '8..16', '>=16']
STATEMENTS = [  # (object, key, lambda_max, claimed lower bound of the gap)
    ('free rectangles', 'gap', Fr(43, 80), Fr(77, 10000)),
    ('free rectangles', 'gap', Fr(3, 10), Fr(72, 1000)),
    ('free rectangles', 'gap', Fr(4, 10), Fr(58, 1000)),
    ('free rectangles', 'gap', Fr(45, 100), Fr(47, 1000)),
    ('free rectangles', 'gap', Fr(475, 1000), Fr(40, 1000)),
    ('free rectangles', 'gap', Fr(5, 10), Fr(28, 1000)),
    ('free rectangles', 'gap', Fr(525, 1000), Fr(13, 1000)),
    ('tori, both sides >= 4', 'tori>=4', Fr(43, 80), Fr(33, 1000)),
    ('tori, both sides >= 8', 'tori>=8', Fr(47, 80), Fr(31, 10000)),
    ('tori, both sides >= 8', 'tori>=8', Fr(41, 80), Fr(1, 10)),
]
def rat(x):
    """exact rational of a JSON number (parsed as Decimal) or of a string 'a/b'"""
    return Fr(x) if not isinstance(x, De) else Fr(str(x))

def part_A(cdir):
    print('== A. statements from the cell files in', cdir)
    cells = []
    for j in range(NCELL):
        fn = os.path.join(cdir, 'free_%02d.json' % j)
        if not os.path.exists(fn):
            check(False, 'cell file %s exists' % fn); return
        c = json.loads(open(fn).read(), parse_float=De, parse_int=De)
        la, lb = Fr(c['la']), Fr(c['lb'])
        ok = (la == Fr(j, DEN) and lb == Fr(j + 1, DEN))
        ok = ok and c.get('uncertified_inputs') == []
        pc = {k: rat(v[0]) for k, v in c['pieces'].items()}
        ok = ok and sorted(pc) == sorted(FAMILIES) and rat(c['gap']) == min(pc.values())
        if not ok: check(False, 'cell %d: interval, certified inputs, six families, gap = min of families' % j)
        val = {'gap': rat(c['gap'])}
        for k in ('tori>=4', 'tori>=8'):
            val[k] = rat(c['tori'][k][0]) if k in c.get('tori', {}) else Fr(0)
        cells.append(val)
    check(len(cells) == NCELL, 'all %d cells present; cell j is [j/%d,(j+1)/%d]; no uncertified inputs; gap = min over the six families' % (NCELL, DEN, DEN))
    for obj, key, L, b in STATEMENTS:
        n = L * DEN
        if n.denominator != 1 or n > NCELL:
            check(False, '%s: lambda_max %s is not a cell boundary' % (obj, L)); continue
        m = min(cells[j][key] for j in range(int(n)))
        jm = min(range(int(n)), key=lambda j: cells[j][key])
        check(m >= b and m > 0, '%-22s gap >= %-7s for 0 <= lambda <= %-7s  (minimum over cells 0..%d is %s, in cell %d)'
              % (obj, float(b), float(L), int(n) - 1, float(m), jm))
    for key, name in (('gap', 'free rectangles'), ('tori>=4', 'tori >= 4'), ('tori>=8', 'tori >= 8')):
        n = 0
        while n < NCELL and cells[n][key] > 0: n += 1
        print('      info: %-16s first cell without a bound: %s (lambda range of the certificate ends at %s)' % (name, n if n < NCELL else 'none', float(Fr(n, DEN))))
    return cells

# ---------------------------------------------------------------- B. the 1x1 box, exact
NCH = 24            # characters n = 0..NCH-1 kept; the rest is >= NCH(NCH+2)/2 = 312 after decoupling
def diag(lam, lowered):
    d = [Fr(n * (n + 2), 2) + 2 * lam for n in range(NCH)]
    if lowered: d[-1] -= lam      # 2|ab| <= a^2+b^2 on the coupling between n = NCH-1 and n = NCH
    return d
def negcount(d, lam, r):
    """number of negative pivots of tridiag(d, -lam) - r in exact rationals = number of eigenvalues below r"""
    c = 0; p = None
    for x in d:
        p = x - r - (lam * lam / p if p is not None else 0)
        if p == 0: return None
        c += p < 0
    return c
def approx_levels(lam):
    """floating-point bisection on the Sturm count (only proposes r; nothing is trusted)"""
    d = [float(x) for x in diag(lam, False)]; l2 = float(lam) ** 2
    def cnt(r):
        c = 0; p = 1.0; first = True
        for x in d:
            p = x - r - (0.0 if first else l2 / p); first = False
            if p == 0.0: p = 1e-300
            c += p < 0
        return c
    out = []
    for k in (0, 1):
        a, b = -1.0, 400.0
        for _ in range(80):
            m = (a + b) / 2
            if cnt(m) > k: b = m
            else: a = m
        out.append((a + b) / 2)
    return out
def part_B():
    print('== B. the 1x1 box in exact rational arithmetic (Sturm counts, %d characters)' % NCH)
    r0, r1 = {}, {}
    for j in range(NCELL + 1):
        lam = Fr(j, DEN); e0, e1 = approx_levels(lam)
        up = Fr(e0) + Fr(1, 10 ** 9); lo = Fr(e1) - Fr(1, 10 ** 9)
        c_up = negcount(diag(lam, False), lam, up)       # >= 1  =>  E_0 <= lowest Ritz value < up
        c_lo = negcount(diag(lam, True), lam, lo)        # <= 1 and lo < 312  =>  at most one level below lo  =>  E_1 >= lo
        if not (c_up is not None and c_up >= 1 and c_lo is not None and c_lo <= 1 and lo < Fr(NCH * (NCH + 2), 2)):
            check(False, '1x1 box, Sturm certificates at lambda = %s' % lam); return
        r0[j], r1[j] = up, lo
    g = [r1[j] - r0[j + 1] for j in range(NCELL)]; gp = [r1[j] - r0[j] for j in range(NCELL + 1)]
    check(min(g) > Fr(1), '1x1 box: gap >= %.6f for every lambda in [0, %s] (cellwise E_1(j/80) - E_0((j+1)/80); smallest in cell %d)'
          % (float(min(g)), float(Fr(NCELL, DEN)), g.index(min(g))))
    print('      info: at the grid couplings j/80 the certified E_1 - E_0 lies between %.6f and %.6f (j = %d and %d); value 3/2 at lambda = 0'
          % (float(min(gp)), float(max(gp)), gp.index(min(gp)), gp.index(max(gp))))
    check(min(gp) >= Fr(3, 2) - Fr(1, 10 ** 8), '1x1 box: certified E_1 - E_0 >= 3/2 - 1e-8 at each of the %d grid couplings (the value 3/2 is used as a cap in the families)' % (NCELL + 1))

# ---------------------------------------------------------------- C. scale-closing constants, sampling in 130 digits
getcontext().prec = 130      # v^4 goes down to 1e-49 on the grid
KS = De(float.fromhex('0x1.fc4354101ba81p+0'))   # strip constant kappa      (prop.py: strip_const)
KB = De(float.fromhex('0x1.af4033c393134p+1'))   # box constant kappa_b      (prop.py: box_const)
CS = De(float.fromhex('0x1.80c67a56ddb84p+1'))   # strip seeds of a box      (prop.py: box_const)
K2 = De(float.fromhex('0x1.ab7c45bf02c55p+1'))   # tori, G2                  (prop.py: g_consts)
K3 = De(float.fromhex('0x1.1b58a99610823p+4'))   # tori, G3                  (prop.py: g_consts)
def y(d):
    x = d.exp() - 1; return x / (1 + (1 - x * x).sqrt())
def f(d): return 2 * (1 + y(d) ** 2).ln()
def C(D, R):
    dl = y(R); s = dl.sqrt(); E = (D.exp() - 1) / (1 - D.exp() * s); return (1 + E * s).ln() + (1 + dl * dl).ln() / 2
def strip_step(D, R):
    c = C(D, R); return f(D + R / 2 + c) + 2 * c, 2 * f(R) + f(2 * R + f(R)), y(3 * D + R / 2 + c)
def box_step(D, h, R):
    c = C(h, R); c1 = C(D, h); u = 3 * D + h / 2 + c1; r = 3 * h + R / 2 + c
    a = f(R); Q1 = f(2 * R + a); R1 = f(4 * R + 2 * a + Q1) + 2 * Q1 + 4 * a
    Q = f(h + R / 2 + c); h1 = f(2 * h + R + 2 * c + Q) + 2 * Q + 4 * c
    B = C(D + h / 2 + c1, h + R / 2 + c) + c1 + c / 2; D1 = f(D + h + R / 4 + B) + 2 * B
    return D1, h1, R1, u, r
def G2(e): a = f(e); return 2 * a + f(2 * e + a)
def G3(e): a = f(e); b = f(2 * e + a); return 4 * a + 2 * b + f(4 * e + 2 * a + b)
def part_C():
    print('== C. scale-closing constants against their defining inequalities (decimal, 130 digits; SAMPLING, numerical)')
    rnd = random.Random(20261224)
    grid = lambda top: [top * De(10) ** (-De(k) / 8) for k in range(0, 81)]
    pts = lambda top, n: grid(top) + [top * De(repr(rnd.random())) for _ in range(n)]
    worst = De(0); bad = 0
    for U in pts(De('0.02'), 200):
        for (D, R) in [(U, U * U)] + [(U * De(repr(rnd.random())), U * U * De(repr(rnd.random()))) for _ in range(3)]:
            D1, R1, yy = strip_step(D, R); q = max(D1 / U ** 2, R1.sqrt() / U ** 2, yy / U); worst = max(worst, q); bad += q > KS
    check(bad == 0, 'strip: D<=U, R<=U^2, U<=0.02  =>  D\' <= k U^2, R\' <= (k U^2)^2, y(3D+R/2+C) <= k U with k = %.6f (largest ratio found %.6f)' % (KS, worst))
    worst = De(0); worst2 = De(0); bad = 0
    for v in pts(De('0.005'), 200):
        for (D, h, R) in [(v, v ** 2, v ** 4)] + [(v * De(repr(rnd.random())), v ** 2 * De(repr(rnd.random())), v ** 4 * De(repr(rnd.random()))) for _ in range(3)]:
            D1, h1, R1, u, r = box_step(D, h, R); q = max(D1 / v ** 2, h1.sqrt() / v ** 2, R1.sqrt().sqrt() / v ** 2); q2 = max(u / v, r.sqrt() / v)
            worst = max(worst, q); worst2 = max(worst2, q2); bad += (q > KB) or (q2 > CS)
    check(bad == 0, 'box: D<=v, h<=v^2, R<=v^4, v<=0.005  =>  the same with v\' = kb v^2, kb = %.6f (found %.6f); strip seeds max(u, sqrt r) <= cs v, cs = %.6f (found %.6f)' % (KB, worst, CS, worst2))
    check(CS * De('0.005') <= De('0.02') and KS * De('0.02') < 1 and max(KB, KS * CS) * De('0.005') < 1, 'box seeds stay in the strip domain (cs*0.005 <= 0.02) and k*0.02 < 1, max(kb, k*cs)*0.005 < 1')
    w2 = De(0); w3 = De(0); wy = De(0); bad = 0
    for e in pts(De('0.05'), 300):
        a, b, c = G2(e) / e ** 2, G3(e) / e ** 2, y(e) / e; w2 = max(w2, a); w3 = max(w3, b); wy = max(wy, c); bad += (a > K2) or (b > K3) or (c > K2)
    check(bad == 0, 'tori: e<=0.05  =>  G2(e) <= k2 e^2, y(e) <= k2 e, G3(e) <= k3 e^2 with k2 = %.6f (found %.6f, %.6f), k3 = %.6f (found %.6f)' % (K2, w2, wy, K3, w3))

if __name__ == '__main__':
    cdir = sys.argv[1] if len(sys.argv) > 1 else 'cells'
    if os.path.isdir(os.path.join(cdir, 'cells')): cdir = os.path.join(cdir, 'cells')
    part_A(cdir); part_B(); part_C()
    print('VERDICT:', 'ALL CHECKS PASSED' if OK else 'SOME CHECK FAILED'); sys.exit(0 if OK else 1)
