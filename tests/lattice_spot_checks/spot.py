"""spot.py -- R2's spot checks with code of its own (sn.py). usage: spot.py consistency | ff10 | levels | sturm
consistency: on every graph file of the chain: the face operators commute, single-plaquette Haar moments 1, 2 (Catalan), joint moment 1 of
             neighbouring plaquettes, and on tori <0|prod_f eta_f tr U_f|0> = prod(eta) 2^-NF (the sign test). Also 3x3, 3x2, 5x2 tori built by mkgraph.
ff10:        free 2x1 box end to end: K from the 6j symbols of the theta graph (independent of the graph files and of rig.cpp's formula)
             against K from the graph file, against H1's table L_ff10, against H2's certified trial energy, and the true gap against the cells.
levels:      H1's tables for the ring of two plaquettes and the 2x2 torus (all sectors, both twists) against Ritz values from the graph files.
sturm:       H1's one-plaquette table against exact Sturm counts (standard library)."""
import sys, os, math, random, glob, time, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from sn import *
from fractions import Fraction as Fr
CERT = os.environ.get('CERT', os.path.join(HERE, '..', '..', 'certificates')); RR = os.path.join(HERE, '..', '..', 'src'); GD = CERT + '/graphs/'; H1T = CERT + '/level_tables/'; H2E = CERT + '/energies/'; CELLS = CERT + '/cells/'

def apply_seq(g, faces, start=None):
    v = {start if start is not None else tuple([0] * g.NE): 1.0}
    for f in faces:
        w = {}
        for lab, a in v.items():
            for new, b in apply_face(g, f, lab): w[new] = w.get(new, 0.0) + a * b
        v = w
    return v
def vdiff(a, b): return max([abs(a.get(k, 0.0) - b.get(k, 0.0)) for k in set(a) | set(b)] + [0.0])

def consistency_one(name, g, rnd, big=True):
    z = tuple([0] * g.NE); eta = [f[0] for f in g.faces]
    m2 = max(abs(apply_seq(g, [f, f]).get(z, 0.0) - 1.0) for f in range(g.NF))
    m4 = max(abs(apply_seq(g, [f] * 4).get(z, 0.0) - 2.0) for f in range(g.NF))
    adj = [(a, b) for a in range(g.NF) for b in range(a + 1, g.NF) if set(g.faces[a][1]) & set(g.faces[b][1])]
    j1 = max([abs(apply_seq(g, [a, b, a, b]).get(z, 0.0) - 1.0) for a, b in adj] + [0.0])
    # commutators on the vacuum and on random states (random walks of 2..5 face moves)
    starts = [z]
    for _ in range(12):
        s = z
        for _ in range(rnd.randint(2, 5)):
            nb = apply_face(g, rnd.randrange(g.NF), s)
            if nb: s = rnd.choice(nb)[0]
        starts.append(s)
    cm = 0.0
    for s in starts:
        for a, b in adj: cm = max(cm, vdiff(apply_seq(g, [a, b], s), apply_seq(g, [b, a], s)))
    line = '%-8s NF=%2d faces commute: max|[W_f,W_g]s| = %.1e  <W^2>-1: %.1e  <W^4>-2: %.1e  <W_fW_gW_fW_g>-1: %.1e' % (name, g.NF, cm, m2, m4, j1)
    ok = max(cm, m2, m4, j1) < 1e-9
    if name[0] == 't' and big:
        t = time.time(); v, n = vacuum_product(g); want = math.prod(eta) * 2.0 ** (-g.NF)
        line += '   <0|prod eta W|0> = %+.12e, expected %+.12e (%d configurations, %.0f s)' % (v, want, n, time.time() - t); ok = ok and abs(v - want) < 1e-9 * abs(want) + 1e-15
    print(('PASS ' if ok else 'FAIL ') + line, flush=True); return ok

def consistency():
    rnd = random.Random(7); allok = True
    for fn in sorted(glob.glob(GD + '*.txt')):
        name = os.path.basename(fn)[:-4]
        allok &= consistency_one(name, Graph(fn), rnd, big=not name.startswith('t44'))
    # tori that the chain does not use, from the same generator: odd number of plaquettes, and two more even ones
    sys.path.insert(0, RR + '/cells'); import mkgraph
    os.makedirs(os.environ.get('SCRATCH', '.') + '/tmp', exist_ok=True)
    for nm, tw in (('t33', 0), ('t33', 1), ('t32', 0), ('t52', 0)):
        try:
            x, i = mkgraph.build(nm, tw); fn = os.environ.get('SCRATCH', '.') + '/tmp/%s_%d.txt' % (nm, tw); open(fn, 'w').write(x)
            ok = consistency_one('%s_%d*' % (nm, tw), Graph(fn), rnd); allok &= ok
        except Exception as ex: print('     %s_%d: mkgraph.build failed: %r' % (nm, tw, ex))
    print('consistency verdict (files of the chain and extra tori):', 'ALL PASS' if allok else 'FAILURES', flush=True)

def read_table(box, sec, tw, k):
    fn = H1T + 'tables2/L_%s_%s_%d_%02d.txt' % (box, sec, tw, k)
    if not os.path.exists(fn): fn = H1T + 'tables/L_%s_%s_%d_%02d.txt' % (box, sec, tw, k)
    L = []
    for l in open(fn):
        p = l.split()
        if p and p[0] == 'L': L += [float(Fr(p[1]))] * int(p[2])
    return L, os.path.basename(os.path.dirname(fn))
def rig_lines(name):
    out = {}
    for l in open(H2E + name + '.txt'):
        q = l.split()
        if q[0] != 'RIG': continue
        Nn, Nh, Dn, Dh, Wn, Wh, V, c = [Fr(float.fromhex(x)) for x in q[4:12]]; out[int(q[1])] = dict(N=(-Nn, Nh), D=(-Dn, Dh), W=(-Wn, Wh), V=V, n=int(q[3]))
    return out

def ff10():
    import numpy as np
    from sympy.physics.wigner import wigner_6j
    from sympy import Rational
    g = Graph(GD + 'ff10_0.txt'); EM = 640
    st = enumerate_states(g, EM, ()); idx = {s: i for i, s in enumerate(st)}; n = len(st)
    print('free 2x1 box = theta graph (arcs of 3, 3 and 1 links). states with 8D <= %d: %d (H1: 437)' % (EM, n))
    # independent construction: W_face(a,b; third edge c fixed) = sqrt(d_a d_a' d_b d_b') {a b c; b' a' 1/2}^2, all signs +
    Wt = np.zeros((n, n)); cache = {}
    def six(a, b, c, b2, a2):
        k = (a, b, c, b2, a2)
        if k not in cache: cache[k] = float(wigner_6j(Rational(a, 2), Rational(b, 2), Rational(c, 2), Rational(b2, 2), Rational(a2, 2), Rational(1, 2)))
        return cache[k]
    for s, i in idx.items():
        for (ea, eb, ec) in ((0, 2, 1), (1, 2, 0)):          # face through edges ea, eb; third edge ec
            a, b, c = s[ea], s[eb], s[ec]
            for da in (-1, 1):
                for db in (-1, 1):
                    a2, b2 = a + da, b + db
                    if a2 < 0 or b2 < 0: continue
                    t = list(s); t[ea] = a2; t[eb] = b2; t = tuple(t); j = idx.get(t)
                    if j is None or not g.admissible(t): continue
                    Wt[j, i] += math.sqrt((a + 1) * (a2 + 1) * (b + 1) * (b2 + 1)) * six(a, b, c, b2, a2) ** 2
    print('6j matrix symmetric: %.1e; spectral radius of W_1+W_2 on the cutoff space (must be <= 4): %.6f' % (abs(Wt - Wt.T).max(), abs(np.linalg.eigvalsh(Wt)).max()))
    D = np.array([g.elec8(s) / 8.0 for s in st]); ok = True; rig = rig_lines('ff10_0'); rig.update(rig_lines('ff10_0_hi'))
    Wg = -(K_matrix(g, st, 1.0) - np.diag(D + 2.0 * g.NF))           # sum of face operators from the graph file
    print('|entries|: max ||W_graph| - |W_6j|| = %.2e' % abs(abs(Wg) - abs(Wt)).max())
    for k in (2, 6, 10, 12):
        lam = k / 20.0; e6 = np.linalg.eigvalsh(np.diag(D + 2 * lam * g.NF) - lam * Wt); eg = np.linalg.eigvalsh(np.diag(D + 2 * lam * g.NF) - lam * Wg)
        L, src = read_table('ff10', '0', 0, k); m = min(len(L), n); viol = sum(1 for a, b in zip(e6[:m], L[:m]) if a < b - 1e-9)
        r = rig[4 * k]; rho_up = float(r['D'][1] / r['N'][0] + Fr(k, 20) * (2 * g.NF - r['W'][0] / r['N'][1])); rho_lo = float(r['D'][0] / r['N'][1] + Fr(k, 20) * (2 * g.NF - r['W'][1] / r['N'][0]))
        c = json.load(open(CELLS + 'free_%02d.json' % min(4 * k, 47))); fam = c['pieces']['N2=1'][0]
        good = abs(e6 - eg).max() < 1e-8 and viol == 0 and rho_up >= e6[0] - 1e-9 and (e6[1] - e6[0]) >= fam
        ok &= good
        print(('PASS ' if good else 'FAIL ') + 'lambda=%.2f  spectra 6j vs graph file: max diff %.1e | E0=%.9f E1=%.9f | H1 table (%s): E_n >= l_n violated %d of %d, E0-l0=%.1e, E1-l1=%.1e | H2 trial energy in [%.9f, %.9f], minus E0: %.1e | true gap %.4f vs certified bound for all 1xN, N>=2: %.5f'
              % (lam, abs(e6 - eg).max(), e6[0], e6[1], src, viol, m, e6[0] - L[0], e6[1] - L[1], rho_lo, rho_up, rho_up - e6[0], e6[1] - e6[0], fam), flush=True)
    print('ff10 verdict:', 'ALL PASS' if ok else 'FAILURES')

def levels():
    import numpy as np
    jobs = [('pf10_0', 'r2', 0, 160, {(0,): '0', (1,): '1'}, (6, 12)),
            ('t22_0', 't22', 0, 56, {(0, 0): '00'}, (5, 10, 12)), ('t22_1', 't22', 1, 56, {(0, 0): '00'}, (5, 10, 12)),
            ('t22_0', 't22', 0, 52, {(0, 1): '01', (1, 0): '01', (1, 1): '11'}, (5, 10, 12)), ('t22_1', 't22', 1, 52, {(0, 1): '01', (1, 0): '01', (1, 1): '11'}, (5, 10, 12))]
    allok = True
    for gname, box, tw, EM, secs, ks in jobs:
        g = Graph(GD + gname + '.txt')
        for fl, sname in secs.items():
            t = time.time(); st = enumerate_states(g, EM, fl); n = len(st); D = np.array([g.elec8(s) / 8.0 for s in st])
            Wg = -(K_matrix(g, st, 1.0) - np.diag(D + 2.0 * g.NF))
            for k in ks:
                lam = k / 20.0; ev = np.linalg.eigvalsh(np.diag(D + 2 * lam * g.NF) - lam * Wg); L, src = read_table(box, sname, tw, k); m = min(len(L), n)
                viol = sum(1 for a, b in zip(ev[:m], L[:m]) if a < b - 1e-9); good = viol == 0; allok &= good
                print(('PASS ' if good else 'FAIL ') + '%s twist %d flux %s (table sector %s, %s) 8D<=%d: %d states | lambda=%.2f Ritz_n >= l_n violated %d of %d; Ritz0-l0=%.2e Ritz1-l1=%.2e; smallest Ritz_n-l_n=%.2e | %.0f s'
                      % (box, tw, fl, sname, src, EM, n, lam, viol, m, ev[0] - L[0], ev[1] - L[1], min(a - b for a, b in zip(ev[:m], L[:m])), time.time() - t), flush=True)
    print('levels verdict:', 'ALL PASS' if allok else 'FAILURES')

def sturm():
    N = 90; allok = True
    def cnt(d, lam, r):
        c = 0; p = None
        for x in d:
            p = x - r - (lam * lam / p if p is not None else 0)
            if p == 0: return None
            c += p < 0
        return c
    for k in (1, 6, 10, 12):
        lam = Fr(k, 20); L = []
        for l in open(H1T + 'tables/L_p1_0_0_%02d.txt' % k):
            p = l.split()
            if p and p[0] == 'L': L += [Fr(p[1])] * int(p[2])
        dl = [Fr(n * (n + 2), 2) + 2 * lam for n in range(N)]; dr = list(dl); dl[-1] -= lam
        bad = 0; loose = 0
        for n, r in enumerate(L):
            c = cnt(dl, lam, r); bad += not (c is not None and c <= n)                    # at most n levels below l_n  =>  E_n >= l_n
            c2 = cnt(dr, lam, r + Fr(1, 10 ** 8)); loose += not (c2 is not None and c2 >= n + 1)   # E_n <= l_n + 1e-8 (Ritz)
        good = bad == 0; allok &= good
        print(('PASS ' if good else 'FAIL ') + 'one plaquette, lambda=%s: %d table levels; exact Sturm count contradicts E_n >= l_n: %d; levels not within 1e-8 of the bound: %d' % (lam, len(L), bad, loose), flush=True)
    print('sturm verdict:', 'ALL PASS' if allok else 'FAILURES')

def structure():
    """is each graph file the lattice its name says? links, plaquettes, 4 links per plaquette, and the dual multigraph (plaquettes joined by shared links) compared
    with the dual of the named lattice built here from coordinates, through the sorted spectrum of the adjacency matrix (with multiplicities)"""
    import numpy as np
    allok = True
    for fn in sorted(glob.glob(GD + '*.txt')):
        name = os.path.basename(fn)[:-4]; g = Graph(fn); nm = name.split('_')[0]
        if nm[0] in 'FP': kind, A, B = nm[:2].lower(), int(nm[2]), int(nm[3])
        elif nm[0] == 't': kind, A, B = 't', int(nm[1]), int(nm[2])
        else: kind, A, B = nm[:2], 2 ** int(nm[2]), 2 ** int(nm[3])
        px = kind in ('t', 'pf'); py = kind == 't'                       # periodic in x (first index), in y
        links = {'ff': A * (B + 1) + B * (A + 1), 'pf': A * (2 * B + 1), 't': 2 * A * B}[kind]
        # expected dual multigraph from coordinates: plaquette (x,y); horizontal link below (x,y) is shared with (x,y-1), vertical link left of (x,y) with (x-1,y)
        idx = {(x, y): x * B + y for x in range(A) for y in range(B)}; M = np.zeros((A * B, A * B))
        for (x, y), i in idx.items():
            if x + 1 < A or px:
                j = idx[((x + 1) % A, y)]; M[i, j] += 1; M[j, i] += 1
            if y + 1 < B or py:
                j = idx[(x, (y + 1) % B)]; M[i, j] += 1; M[j, i] += 1
        N = np.zeros((g.NF, g.NF))
        for a in range(g.NF):
            for b in range(g.NF):
                if a != b: N[a, b] = sum(g.wt[e] for e in set(g.faces[a][1]) & set(g.faces[b][1]))
        per_face = sorted(sum(g.wt[e] for e in f[1]) for f in g.faces)
        every = sorted(sum(1 for f in g.faces if e in f[1]) for e in range(g.NE) if g.wt[e] > 0)
        ev1 = np.sort(np.linalg.eigvalsh(M)); ev2 = np.sort(np.linalg.eigvalsh(N)) if g.NF == A * B else None
        ok = (sum(g.wt) == links and g.NF == A * B and per_face == [4] * g.NF and max(every) <= 2 and ev2 is not None and abs(ev1 - ev2).max() < 1e-9
              and sum(eta for eta, _, _ in g.faces) == g.NF - 2 * int(name.endswith('_1')))
        allok &= ok
        print(('PASS ' if ok else 'FAIL ') + '%-8s named %s %dx%d: links %d (file: %d), plaquettes %d (file: %d), links per plaquette %s, plaquettes per link <= %d, dual multigraph spectrum distance %.1e, faces with eta=-1: %d'
              % (name, {'ff': 'free box', 'pf': 'ring x width', 't': 'torus'}[kind], A, B, links, sum(g.wt), A * B, g.NF, sorted(set(per_face)), max(every), abs(ev1 - ev2).max() if ev2 is not None else -1, sum(1 for eta, _, _ in g.faces if eta < 0)))
    print('structure verdict:', 'ALL PASS' if allok else 'FAILURES')

if __name__ == '__main__':
    {'consistency': consistency, 'ff10': ff10, 'levels': levels, 'sturm': sturm, 'structure': structure}[sys.argv[1]]()
