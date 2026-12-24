"""sn.py -- R2's own small spin-network toolkit (Python, floats for square roots; exact integers for labels).
Reads the plain-text graph files written by mkgraph.py and applies eta_f tr U_f by the formula stated in the header of rig.cpp:
  amplitude(s -> s') = eta * (-1)^{#corners (e_i down, e_{i+1} up)} * sqrt( prod_corners q / prod_edges n(n+1) ),  n = max(s_e, s'_e),
  q = ((L+A+B)/2+1)((A+B-L)/2) for equal moves (A,B the larger labels), ((L+b-a)/2)((L+a-b)/2+1) for a up, b down, and the mirror image.
Labels are doubled spins. Written from the formula, not by translating rig.cpp's loops."""
import math, itertools
from fractions import Fraction as Fr

class Graph:
    def __init__(s, fn):
        t = [int(x) for x in open(fn).read().split()]; p = 0
        def I():
            nonlocal p; p += 1; return t[p - 1]
        s.NE, s.NF, s.NG = I(), I(), I(); s.wt = [I() for _ in range(s.NE)]; s.faces = []
        for _ in range(s.NF):
            k = I(); eta = I(); e = [I() for _ in range(k)]; l = [I() for _ in range(k)]; s.faces.append((eta, e, l))
        s.nodes = [tuple(I() for _ in range(3)) for _ in range(I())]
        s.cuts = []
        for _ in range(I()):
            n = I(); s.cuts.append([I() for _ in range(n)])
    def admissible(s, lab):
        return all((lab[a] + lab[b] + lab[c]) % 2 == 0 and abs(lab[a] - lab[b]) <= lab[c] <= lab[a] + lab[b] for a, b, c in s.nodes)
    def flux(s, lab): return tuple(sum(lab[e] for e in c) % 2 for c in s.cuts)
    def elec8(s, lab): return sum(w * x * (x + 2) for w, x in zip(s.wt, lab))      # 8 * (1/2) sum_links j(j+1)

def qcorner(L, a, b, ua, ub):
    """integer q of one corner; a,b: current labels of the two face edges, ua,ub: True if the edge goes up"""
    if ua == ub:
        A, B = a + (1 if ua else 0), b + (1 if ub else 0)
        return ((L + A + B) // 2 + 1) * ((A + B - L) // 2)
    if ua: return ((L + b - a) // 2) * ((L + a - b) // 2 + 1)
    return ((L + a - b) // 2) * ((L + b - a) // 2 + 1)

def apply_face(g, f, lab, exact=False):
    """list of (lab', amplitude) for eta_f tr U_f applied to the basis state lab. exact: amplitude as (sign, Fraction under the root)"""
    eta, E, Lg = g.faces[f]; k = len(E); out = []
    for ups in itertools.product((False, True), repeat=k):
        if any((not u) and lab[e] == 0 for u, e in zip(ups, E)): continue
        num = 1; den = 1; sign = eta; ok = True
        for i in range(k):
            j = (i + 1) % k; q = qcorner(lab[Lg[i]], lab[E[i]], lab[E[j]], ups[i], ups[j])
            if q <= 0: ok = False; break
            num *= q
            if (not ups[i]) and ups[j]: sign = -sign
            n = lab[E[i]] + (1 if ups[i] else 0); den *= n * (n + 1)
        if not ok: continue
        new = list(lab)
        for u, e in zip(ups, E): new[e] += 1 if u else -1
        new = tuple(new)
        if not g.admissible(new): continue          # q > 0 at every corner should already imply this; kept as a check
        out.append((new, (sign, Fr(num, den)) if exact else sign * math.sqrt(num / den)))
    return out

def vacuum_product(g, order=None):
    """<0| prod_f (eta_f tr U_f) |0> with the faces applied in the given order"""
    v = {tuple([0] * g.NE): 1.0}
    for f in (order if order is not None else range(g.NF)):
        w = {}
        for lab, a in v.items():
            for new, b in apply_face(g, f, lab): w[new] = w.get(new, 0.0) + a * b
        v = w
    return v.get(tuple([0] * g.NE), 0.0), len(v)

def enumerate_states(g, emax8, flux):
    """all admissible labelings with 8*electric energy <= emax8 in the given flux sector (depth-first over edges, weight-0 edges bounded by the triangle rule)"""
    NE = g.NE; nodes_of = [[n for n in g.nodes if e in n] for e in range(NE)]
    order = sorted(range(NE), key=lambda e: -g.wt[e]); pos = {e: i for i, e in enumerate(order)}; out = []; lab = [0] * NE
    smax = 0
    while (smax + 1) * (smax + 3) <= emax8: smax += 1
    def rec(i, en):
        if i == NE:
            t = tuple(lab)
            if g.flux(t) == tuple(flux): out.append(t)
            return
        e = order[i]
        if g.wt[e] > 0: rng = range(0, smax + 1)
        else:
            lo, hi = 0, 4 * smax
            for n in nodes_of[e]:
                o = [x for x in n if x != e]
                if all(pos[x] < i for x in o): lo = max(lo, abs(lab[o[0]] - lab[o[1]])); hi = min(hi, lab[o[0]] + lab[o[1]])
            rng = range(lo, hi + 1)
        for x in rng:
            en2 = en + g.wt[e] * x * (x + 2)
            if en2 > emax8: break
            lab[e] = x; good = True
            for n in nodes_of[e]:
                if all(pos[y] <= i for y in n):
                    a, b, c = (lab[y] for y in n)
                    if (a + b + c) % 2 or c > a + b or c < abs(a - b): good = False; break
            if good: rec(i + 1, en2)
        lab[e] = 0
    rec(0, 0); return out

def K_matrix(g, states, lam):
    """dense matrix of P K P, K = D + lam * sum_f (2 - eta_f tr U_f), on the given states (numpy float64)"""
    import numpy as np
    idx = {s: i for i, s in enumerate(states)}; n = len(states); M = np.zeros((n, n))
    for s, i in idx.items():
        M[i, i] = g.elec8(s) / 8.0 + 2.0 * lam * g.NF
        for f in range(g.NF):
            for new, a in apply_face(g, f, s):
                j = idx.get(new)
                if j is not None: M[j, i] -= lam * a
    return M
