"""Exact comparison: formulas (refgen) against exact Haar integrals (haar.py).  python3 haar_test.py part"""
import sys, time, random, itertools
from fractions import Fraction as Fr
from refgen import lattice, basis
import haar
from haar import Haar, value
t0 = time.time(); part = sys.argv[1]
def compare(H, J, p):
    """all J' reachable by unit shifts; returns number of nonzero elements.  Shifts absent from refgen are inadmissible labels (no state)."""
    n = 0
    for J1, (s, q) in H.g.apply(p, J).items():
        v = value(H.element(J1, J, p)); assert v == (s, q), (J, J1, p, v, (s, q)); n += 1
    return n
def walk(g, start, steps, cap, rng):
    J = tuple(start)
    for _ in range(steps):
        out = [k for k in g.apply(rng.randrange(g.nf), J) if all(k[e] <= cap for e in range(g.ne) if g.w[e])]
        if out: J = rng.choice(out)
    return J
def winding(g, n1, n2, per1, per2, h, v):
    J = [0] * g.ne
    if h:
        for x in range(n1): J[g.ix['H', x, 0]] += 1; 
    if v:
        for y in range(n2): J[g.ix['V', 0, y]] += 1
    for e, n in enumerate(g.names):      # virtual labels: k = parity-compatible minimum
        if n[0] == 'K':
            x, y = n[1:]; J[e] = abs(J[g.ix['H', x, y]] - J[g.ix['V', x, y]]) if (h or v) else 0
    assert g.admissible(J), J
    return J
if part == 'norm':       # orthonormality
    for L, E8 in (((2, 0, 1, 0), 40), ((2, 1, 1, 0), 40), ((2, 0, 2, 0), 30), ((2, 1, 2, 1), 22)):
        H = Haar(*L); B = basis(H.g, E8); g = H.g; key = {}
        for J in B: key.setdefault(tuple(J[e] for e in range(g.ne) if g.w[e]), []).append(J)
        n = 0
        for grp in key.values():
            for a in grp:
                for b in grp: assert value(H.element(a, b, None)) == ((1, Fr(1)) if a == b else (0, Fr(0))), (a, b); n += 1
        print('orthonormality exact on', L, 'E8 <=', E8, ':', len(B), 'states,', n, 'inner products with equal link labels', round(time.time() - t0, 1), 's', flush=True)
if part == 'theta':      # 2x1 box: every three-valent configuration with all three independent labels <= 5
    H = Haar(2, 0, 1, 0); g = H.g; n = st = 0
    for a, b, c in itertools.product(range(6), repeat=3):
        if (a + b + c) % 2 or c > a + b or c < abs(a - b): continue
        J = [0] * 7; mid = g.ix['V', 1, 0]
        for e, nm in enumerate(g.names): J[e] = c if e == mid else (a if nm in (('H', 0, 0), ('H', 0, 1), ('V', 0, 0)) else b)
        assert g.admissible(J); st += 1
        for p in range(2): n += compare(H, tuple(J), p)
    print('2x1 box (theta graph): all', st, 'states with labels <= 5:', n, 'matrix elements equal', round(time.time() - t0, 1), 's')
if part == 'box':        # 2x2 box: EVERY configuration (E,N,W,S,k) of the central four-valent vertex with link labels <= 4 (spin 2), completed outside
    H = Haar(2, 0, 2, 0); g = H.g; cen = [g.ix[k] for k in (('H', 1, 1), ('V', 1, 1), ('H', 0, 1), ('V', 1, 0), ('K', 1, 1))]; n = st = 0
    arc = {'NE': [('H', 1, 2), ('V', 2, 1)], 'NW': [('H', 0, 2), ('V', 0, 1)], 'SW': [('V', 0, 0), ('H', 0, 0)], 'SE': [('H', 1, 0), ('V', 2, 0)]}
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for E, N, W, S in list(itertools.product(range(5), repeat=4))[lo:hi]:
        if (E + N + W + S) % 2: continue
        for k in range(max(abs(E - N), abs(W - S)), min(E + N, W + S) + 1, 2):
            # arcs: NE = u, NW = u + N parity ...; take values 4/3 (all triangles then hold up to label 6)
            u = 4; ar = {'NE': u, 'NW': u - N % 2, 'SW': u - (N + W) % 2, 'SE': u - E % 2}
            J = [0] * g.ne
            for c, l in zip(cen, (E, N, W, S, k)): J[c] = l
            for q, ls in arc.items():
                for l in ls: J[g.ix[l]] = ar[q]
            assert g.admissible(J), (E, N, W, S, k, ar); st += 1
            for p in range(4): n += compare(H, tuple(J), p)
    print('2x2 box, central vertex', lo, hi, ':', st, 'configurations,', n, 'matrix elements equal', round(time.time() - t0, 1), 's')
if part == 'multi':      # rings, cylinders, tori (multigraphs), all flux sectors, random states with link spins up to 2
    rng = random.Random(3); tot = 0
    for L, cnt in (((2, 1, 1, 0), 400), ((3, 1, 1, 0), 200), ((2, 1, 2, 0), 200), ((3, 1, 3, 0), 60), ((2, 1, 2, 1), 500), ((3, 1, 2, 1), 100), ((4, 1, 2, 1), 60), ((3, 1, 3, 1), 80), ((4, 1, 4, 1), 20)):
        H = Haar(*L); g = H.g; n = 0; mx = 0; seen = set()
        for r in range(cnt):
            h = rng.random() < .5 and L[1]; v = rng.random() < .5 and L[3]
            J = walk(g, winding(g, L[0], L[2], L[1], L[3], h, v), rng.randrange(4 * g.nf), 4, rng); seen.add(J); mx = max(mx, max(J[e] for e in range(g.ne) if g.w[e]))
            p = rng.randrange(g.nf); n += compare(H, J, p)
        tot += n; print(L, len(seen), 'states, largest link label', mx, ',', n, 'elements equal, signs included', round(time.time() - t0, 1), 's', flush=True)
    print('total', tot, '; distinct vertex configurations integrated so far:', len(haar.NVERT))
