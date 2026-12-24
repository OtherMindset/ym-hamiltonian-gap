# YM3 H3. Exact check of the matrix elements of tr U_p on SU(2) spin networks (Theorem 2 of my0kkx6b-qjyqbz) against exact Haar integrals.
# The Haar side uses only: node tensors as explicit polynomials, link matrices as polynomials in the entries a,b,c,d of U, and
# int a^i b^j c^k d^l dU = delta_il delta_jk (-1)^j i! j!/(i+j+1)!. No 6j or Clebsch-Gordan coefficients. Rational arithmetic, signs included.
import itertools, random
from fractions import Fraction as F
from math import factorial as f, comb
from functools import lru_cache
import numpy as np
class Lat:                                   # n1 x n2 plaquettes, p = 1 periodic / 0 free; half-edge (edge,0) = tail, (edge,1) = head
    def __init__(s, n1, p1, n2, p2):
        X, Y = n1 + 1 - p1, n2 + 1 - p2; ix = {}; s.V = []
        H = lambda x, y: p1 or 0 <= x < n1; V = lambda x, y: p2 or 0 <= y < n2
        for x, y in itertools.product(range(X), range(Y)):
            if H(x, y): ix['H', x, y] = len(ix)
            if V(x, y): ix['V', x, y] = len(ix)
        s.nl = len(ix); arms = {}
        for x, y in itertools.product(range(X), range(Y)):
            a = [(ix['H', x, y], 0) if H(x, y) else None, (ix['V', x, y], 0) if V(x, y) else None,
                 (ix['H', (x - 1) % X, y], 1) if H(x - 1, y) else None, (ix['V', x, (y - 1) % Y], 1) if V(x, y - 1) else None]
            arms[x, y] = a
            if all(a): ix['K', x, y] = len(ix)
        s.ne = len(ix); s.nodes = []; s.at = {}
        for v, a in arms.items():            # nodes in counterclockwise order; None = zero leg
            if all(a): k = ix[('K',) + v]; t = [(a[0], a[1], (k, 1)), ((k, 0), a[2], a[3])]
            else:
                b = [h for h in a if h]; t = [tuple(b)] if len(b) == 3 else [(b[1], b[0], None) if a[0] and a[3] else (b[0], b[1], None)]
            s.V.append((t, ix.get(('K',) + v)))
            for n in t:
                for i, h in enumerate(n):
                    if h: s.at[h] = (len(s.nodes), i)
                s.nodes.append(n)
        s.faces = [s.trace(ix['H', x, y]) for x in range(n1) for y in range(n2)]
    def trace(s, e):                         # face on the left: arrive by h, leave by the leg before h in ccw order
        out, c = [], (e, 0)
        while True:
            n, i = s.at[c[0], 1 - c[1]]; b = s.nodes[n][i - 1]; l = s.nodes[n][i - 2]; out.append((c[0], b[0], l and l[0], c[1])); c = b
            if c == (e, 0): return out
    def adm(s, J):
        for n in s.nodes:
            a, b, c = [J[h[0]] if h else 0 for h in n]
            if (a + b + c) % 2 or not abs(a - b) <= c <= a + b: return False
        return True
    def formula(s, p, J):                    # Theorem 2: {J': (sign, square)}
        W = s.faces[p]; E = [c[0] for c in W]; assert len(set(E)) == len(E); out = {}
        for sh in itertools.product((1, -1), repeat=len(E)):
            u = dict(zip(E, sh)); q = F(1); sg = (-1) ** sum(c[3] for c in W)
            for a, b, l, _ in W:
                A, B, L = J[a], J[b], 0 if l is None else J[l]; P, R, Q, S = (A + B - L) // 2, (A + L - B) // 2, (B + L - A) // 2, (A + B + L) // 2
                r = {(1, 1): (P + 1) * (S + 2), (-1, -1): P * (S + 1), (1, -1): Q * (R + 1), (-1, 1): R * (Q + 1)}[u[a], u[b]]
                if r == 0: q = 0; break
                if (u[a], u[b]) == (-1, 1): sg = -sg
                m = max(A, A + u[a]); q *= F(r, m * (m + 1))
            if q: K = list(J); [K.__setitem__(e, J[e] + x) for e, x in u.items()]; out[tuple(K)] = (sg, q)
        return out
# ---- Haar side
def mul(p, q):
    r = {}
    for u, x in p.items():
        for v, y in q.items(): w = tuple(map(sum, zip(u, v))); r[w] = r.get(w, 0) + x * y
    return r
haar = lambda i, j, k, l: F((-1) ** j * f(i) * f(j), f(i + j + 1)) if i == l and j == k else 0
@lru_cache(None)
def link(A):                                 # [e_m, U e_n]_A with e_n = z1^(A-n) z2^n, (U e)(z) = e(U^-1 z), [e_m, e_(A-m)] = (-1)^m / C(A,m)
    out = {}
    for n in range(A + 1):
        P = {(0,) * 6: F(1)}
        for _ in range(A - n): P = mul(P, {(1, 0, 0, 0, 0, 1): 1, (0, 1, 0, 1, 0, 0): -1})
        for _ in range(n): P = mul(P, {(1, 0, 0, 0, 1, 0): -1, (0, 1, 1, 0, 0, 0): 1})
        for (z1, z2, *w), c in P.items():
            if c: d = out.setdefault((A - z2, n), {}); d[tuple(w)] = d.get(tuple(w), 0) + c * F((-1) ** (A - z2), comb(A, z2))
    return out
UE = {(0, 0): (1, 0, 0, 0), (0, 1): (0, 1, 0, 0), (1, 0): (0, 0, 1, 0), (1, 1): (0, 0, 0, 1)}
@lru_cache(None)
def ends(A1, A, on):                         # int E_A1 (U_ab) E_A dU = X(tail) Y(head): computed entry by entry, rank one is CHECKED
    M = {}
    for (m1, n1), p in link(A1).items():
        for (m, n), q in link(A).items():
            pq = mul(p, q)
            for (a, b), e in (UE.items() if on else (((0, 0), (0,) * 4),)):
                v = sum(c * haar(*[x + y for x, y in zip(k, e)]) for k, c in pq.items())
                if v: M[(m1, a, m), (n1, b, n)] = v
    if not M: return None
    r, c = next(iter(M)); X, Y = {}, {}
    for (i, j), v in M.items():
        if j == c: X[i] = v
        if i == r: Y[j] = v / M[r, c]
    assert all(M.get((i, j), 0) == X[i] * Y[j] for i in X for j in Y) and len(M) == len(X) * len(Y)
    def arr(Z): T = np.full((A1 + 1, 2 if on else 1, A + 1), F(0), dtype=object); [T.__setitem__(i, v) for i, v in Z.items()]; return T
    return arr(X), arr(Y)
@lru_cache(None)
def iota(A, B, C):                           # eps(1,2)^p eps(2,3)^q eps(3,1)^r
    p, q, r = (A + B - C) // 2, (B + C - A) // 2, (C + A - B) // 2; T = np.full((A + 1, B + 1, C + 1), 0, dtype=object)
    for i, j, k in itertools.product(range(p + 1), range(q + 1), range(r + 1)): T[i + r - k, p - i + j, q - j + k] += (-1) ** (i + j + k) * comb(p, i) * comb(q, j) * comb(r, k)
    return T
norm2 = lambda A, B, C: F(f((A + B + C) // 2 + 1) * f((A + B - C) // 2) * f((B + C - A) // 2) * f((C + A - B) // 2), f(A) * f(B) * f(C))
def tensor(t, J):                            # invariant tensor of a lattice vertex, with its legs
    lab = lambda n: [J[h[0]] if h else 0 for h in n]
    if len(t) == 1: T = iota(*lab(t[0])); return (T, list(t[0])) if t[0][2] else (T[:, :, 0], list(t[0][:2]))
    k = J[t[0][2][0]]; g = np.full((k + 1, k + 1), F(0), dtype=object)
    for m in range(k + 1): g[m, k - m] = F((-1) ** m, comb(k, m))
    return np.tensordot(np.tensordot(iota(*lab(t[0])), g, ([2], [1])), iota(*lab(t[1])), ([2], [0])), [t[0][0], t[0][1], t[1][1], t[1][2]]
@lru_cache(None)
def vertex(t, J1, J, use):                   # use: ((half-edge arriving, backwards?), (half-edge leaving, backwards?)) or ()
    jj, j1 = dict(J), dict(J1); T, legs = tensor(t, jj); T1, _ = tensor(t, j1); tot = F(0)
    for x in ((0, 1) if use else (0,)):
        R = T; sg = 1
        for h in legs:
            back = [b for g_, b in use if g_ == h]; Z = ends(j1[h[0]], jj[h[0]], bool(back))
            if Z is None: return F(0)
            Z = Z[h[1]]; Z = Z[:, 1 - x if back and back[0] else x, :] if back else Z[:, 0, :]; sg *= (-1) ** x if back and back[0] else 1
            R = np.tensordot(R, Z, ([0], [1]))
        tot += sg * (R * T1).sum()
    return tot
def integral(L, K, J, p):                    # (sign, square) of <K| tr U_p |J>
    links = [(e, d) for e, _, _, d in L.faces[p] if e < L.nl]; val, sq = F(1), F(1); use = {}
    for i, (e, d) in enumerate(links): g, b = links[(i + 1) % len(links)]; v = [i for i, (t, _) in enumerate(L.V) if any((e, 1 - d) in n for n in t)][0]; use[v] = (((e, 1 - d), d), ((g, b), b))
    for i, (t, k) in enumerate(L.V):
        E = sorted({h[0] for n in t for h in n if h}); val *= vertex(tuple(t), tuple((e, K[e]) for e in E), tuple((e, J[e]) for e in E), use.get(i, ()))
        for n in t: a = [h[0] if h else None for h in n]; sq /= norm2(*[0 if e is None else J[e] for e in a]) * norm2(*[0 if e is None else K[e] for e in a])
    for a, b in zip(J, K): sq *= (a + 1) * (b + 1)
    return (val > 0) - (val < 0), val * val * sq
if __name__ == '__main__':
    rng = random.Random(7)
    for lat, steps, cnt in (((2, 0, 1, 0), 9, 30), ((2, 1, 1, 0), 9, 30), ((2, 0, 2, 0), 12, 16), ((2, 1, 2, 1), 10, 14), ((3, 1, 2, 1), 9, 5), ((3, 1, 3, 1), 9, 5)):
        L = Lat(*lat); n = 0; top = 0
        for _ in range(cnt):
            J = (0,) * L.ne
            for _ in range(steps):
                o = [K for K in L.formula(rng.randrange(len(L.faces)), J) if max(K[:L.nl]) <= 3]; J = rng.choice(o) if o else J
            p = rng.randrange(len(L.faces)); top = max(top, max(J[:L.nl]))
            for K, v in L.formula(p, J).items(): assert L.adm(K) and integral(L, K, J, p) == v, (lat, J, K, p); n += 1
        # vacuum expectation of the product of all plaquettes, from the formula; exact value on a torus: 2^(vertices - links)
        A = {(0,) * L.ne: 1.0}
        for p in range(len(L.faces)):
            B = {}
            for J, x in A.items():
                for K, (sg, q) in L.formula(p, J).items(): B[K] = B.get(K, 0) + x * sg * float(q) ** .5
            A = B
        print(lat, 'random states', cnt, 'largest link label', top, '| matrix elements equal to the exact Haar integrals:', n, '| <prod_p tr U_p> = %.9f' % A.get((0,) * L.ne, 0.), '| edges against the walk:', sorted({sum(c[3] for c in w) for w in L.faces}))
    print('product of all plaquettes on an L1 x L2 torus, by hand: 2^(-L1 L2) =', [2.0 ** -n for n in (4, 6)], '%.9f' % 2.0 ** -9)
    print('corner formula without the sign (-1)^(edges against the walk) on the 3x3 torus: %.9f' % ((-1) ** 9 * 2.0 ** -9))
