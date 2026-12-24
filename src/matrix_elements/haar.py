"""Exact Haar integration of spin networks, WITHOUT recoupling theory (YM3 H3).
Only inputs: (i) node tensors = explicit polynomials eps(1,2)^p eps(2,3)^q eps(3,1)^r;  (ii) link matrices [e_m, U e_n]_A expanded in the entries a,b,c,d of U;
(iii) the Haar integral of monomials  int a^i b^j c^k d^l dU = delta_il delta_jk (-1)^j i! j!/(i+j+1)!  (|a|^2 is uniform on [0,1]).
The integral over one link of  E_{A'}(U) U E_A(U)  is computed entry by entry; it is then CHECKED to be of rank one as a matrix (tail indices | head indices),
so the integral over all links is a product of one exactly computed number per lattice vertex.  All arithmetic exact (integers with overflow guard, Fractions)."""
from fractions import Fraction as Fr
from math import factorial as f, comb, lcm, gcd
from functools import lru_cache
import numpy as np
from refgen import lattice

def haar(i, j, k, l): return Fr((-1) ** j * f(i) * f(j), f(i + j + 1)) if i == l and j == k else Fr(0)

def pmul(p, q):
    r = {}
    for (u, x) in p.items():
        for (v, y) in q.items():
            w = tuple(s + t for s, t in zip(u, v)); r[w] = r.get(w, 0) + x * y
    return {k: v for k, v in r.items() if v}
def ppow(p, n, one):
    r = {one: 1}
    for _ in range(n): r = pmul(r, p)
    return r

@lru_cache(None)
def pairing(A):
    """g[m,n] = [z1^{A-m} z2^m, z1^{A-n} z2^n]_A = (1/A!) (d2)^{A-m} (-d1)^m z1^{A-n} z2^n"""
    return {(m, A - m): Fr((-1) ** m, comb(A, m)) for m in range(A + 1)}

@lru_cache(None)
def link(A):
    """E_A[m][n] = [e_m, U e_n] as polynomial {(i,j,k,l): coefficient} in a,b,c,d;  (U e_n)(z) = e_n(U^{-1} z), U^{-1} z = (d z1 - b z2, -c z1 + a z2)"""
    out = {}
    for n in range(A + 1):
        P = pmul(ppow({(1, 0, 0, 0, 0, 1): 1, (0, 1, 0, 1, 0, 0): -1}, A - n, (0,) * 6), ppow({(1, 0, 0, 0, 1, 0): -1, (0, 1, 1, 0, 0, 0): 1}, n, (0,) * 6))
        for (z1, z2, i, j, k, l), c in P.items():     # coefficient of z1^{z1} z2^{z2}: basis vector e_{z2}
            for (m, q), g in pairing(A).items():
                if q == z2: d = out.setdefault((m, n), {}); d[i, j, k, l] = d.get((i, j, k, l), 0) + g * c
    return out

ENT = {(0, 0): (1, 0, 0, 0), (0, 1): (0, 1, 0, 0), (1, 0): (0, 0, 1, 0), (1, 1): (0, 0, 0, 1)}   # U = (a b; c d)

def integral(A1, A, strand):
    """matrix {(tail idx, head idx): value} of int E_{A1}[m1,n1] (U_ab) E_A[m,n] dU"""
    M = {}
    for (m1, n1), p in link(A1).items():
        for (m, n), q in link(A).items():
            pq = pmul(p, q)
            for (a, b), e in (ENT.items() if strand else ((((0, 0)), (0, 0, 0, 0)),)):
                v = sum((c * haar(*(x + y for x, y in zip(k, e))) for k, c in pq.items()), Fr(0))
                if v: M[(m1, a, m), (n1, b, n)] = v
    return M

@lru_cache(None)
def ends(A1, A, strand):
    """rank-one factorisation X (tail) , Y (head) as integer arrays with a common rational constant; None if the integral vanishes identically"""
    M = integral(A1, A, strand)
    if not M: return None
    (r, c) = next(iter(M)); piv = M[r, c]; rows = sorted({k[0] for k in M}); cols = sorted({k[1] for k in M})
    X = {i: M.get((i, c), Fr(0)) for i in rows}; Y = {j: M.get((r, j), Fr(0)) for j in cols}
    for i in rows:
        for j in cols: assert M.get((i, j), Fr(0)) * piv == X[i] * Y[j], 'link integral is not of rank one'
    def arr(Z):
        s = 1
        for v in Z.values(): s = lcm(s, v.denominator)
        T = np.zeros((A1 + 1, 2 if strand else 1, A + 1), np.int64)
        for (m1, a, m), v in Z.items(): T[m1, a, m] = int(v * s)
        g_ = 0
        for v in T.ravel(): g_ = gcd(g_, int(v))
        return T // g_, Fr(g_, s)
    (Xa, sx), (Ya, sy) = arr(X), arr(Y)
    return Xa, Ya, sx * sy / piv

@lru_cache(None)
def iota(A, B, C):
    """integer coefficient array of eps(1,2)^p eps(2,3)^q eps(3,1)^r, legs 1,2,3 of degree A,B,C"""
    p, q, r = (A + B - C) // 2, (B + C - A) // 2, (C + A - B) // 2; T = np.zeros((A + 1, B + 1, C + 1), np.int64)
    for i in range(p + 1):            # eps(1,2) = x1 y2 - x2 y1 : term i uses (-x2 y1)^i
        for j in range(q + 1):        # eps(2,3) = y1 w2 - y2 w1
            for k in range(r + 1):    # eps(3,1) = w1 x2 - w2 x1
                c = (-1) ** (i + j + k) * comb(p, i) * comb(q, j) * comb(r, k)
                T[i + (r - k), (p - i) + j, (q - j) + k] += c     # exponents of the second spinor components of legs 1,2,3
    return T

def td(P, Q, axes):
    chk = np.tensordot(np.abs(P).astype(float), np.abs(Q).astype(float), axes); assert chk.size == 0 or chk.max() < 2.0 ** 62, 'overflow guard'
    return np.tensordot(P, Q, axes)

@lru_cache(None)
def vertex4(E, N, k, W, S):
    """tensor [E,N,W,S] of a four-valent vertex: iota(E,N,k) and iota(k,W,S) joined by [ , ]_k with tail at the (W,S) node; scaled by L(k)"""
    s = 1
    for v in pairing(k).values(): s = lcm(s, v.denominator)
    g = np.zeros((k + 1, k + 1), np.int64)
    for (m, n), v in pairing(k).items(): g[m, n] = int(v * s)
    return td(td(iota(E, N, k), g, ([2], [1])), iota(k, W, S), ([2], [0])), s

def norm2(A, B, C):
    p, q, r = (A + B - C) // 2, (B + C - A) // 2, (C + A - B) // 2
    return Fr(f(p + q + r + 1) * f(p) * f(q) * f(r), f(A) * f(B) * f(C))

NVERT = {}
@lru_cache(None)
def vscalar(arms, J1, J, k1, k, din, dout, flipin, flipout):
    """number attached to one lattice vertex.  arms: string of present directions in ccw order E,N,W,S with end types; J1,J labels of the arms (bra, ket);
    din/dout = positions of the arms used by the loop (None if the loop does not pass), flip = strand index reversed (link run backwards)"""
    n = len(arms)
    if n == 4: (T, s), (T1, s1) = vertex4(J[0], J[1], k, J[2], J[3]), vertex4(J1[0], J1[1], k1, J1[2], J1[3])
    elif n == 3: T, s, T1, s1 = iota(*J), 1, iota(*J1), 1
    else: T, s, T1, s1 = iota(J[0], J[1], 0)[:, :, 0], 1, iota(J1[0], J1[1], 0)[:, :, 0], 1
    # apply link ends arm by arm; strand index: arriving link carries beta, departing link alpha, contracted with delta
    tot = 0
    for t in ((0, 1) if din is not None else (0,)):
        R = T; sg = 1
        for i in range(n):
            on = i in (din, dout); X = ends(J1[i], J[i], on)
            if X is None: return Fr(0)
            Z = X[0] if arms[i] == '0' else X[1]            # tail end or head end
            if on:
                fl = flipin if i == din else flipout; Z = Z[:, 1 - t if fl else t, :]; sg *= (-1) ** t if fl else 1
            else: Z = Z[:, 0, :]
            R = td(R, Z, ([0], [1]))                        # contracts leg i (always first), appends bra leg i at the end
        guard = (np.abs(R).astype(float) * np.abs(T1)).sum(); assert guard < 2.0 ** 62
        tot += sg * int((R * T1).sum())
    NVERT[(arms, J1, J, k1, k, din, dout)] = 1
    return Fr(tot, s * s1)

class Haar:
    """exact <psi_J' | tr U_p | psi_J> and <psi_J'|psi_J> for the lattice graphs of refgen.lattice (geometry rebuilt here from scratch)"""
    def __init__(s, n1, per1, n2, per2):
        s.g = lattice(n1, per1, n2, per2); ix = s.g.ix; s.v = []; X = n1 if per1 else n1 + 1; Y = n2 if per2 else n2 + 1
        for x in range(X):
            for y in range(Y):
                a = [(d, ix.get(n), e) for d, n, e in (('E', ('H', x, y), 0), ('N', ('V', x, y), 0), ('W', ('H', (x - 1) % X if per1 else x - 1, y), 1), ('S', ('V', x, (y - 1) % Y if per2 else y - 1), 1)) if ix.get(n) is not None]
                if len(a) == 2 and [d for d, _, _ in a] == ['E', 'S']: a = a[::-1]          # ccw order S,E
                s.v.append(((x, y), a, ix.get(('K', x, y))))
        s.X, s.Y = X, Y
    def element(s, J1, J, p):
        """p = plaquette index or None (inner product).  returns (r, c): value = r*sqrt(c), r,c exact rationals"""
        g = s.g; val = Fr(1); c = Fr(1); on = set()
        if p is not None:
            x, y = g.plaq[p]; X, Y = s.X, s.Y
            # tr( H(x,y) V(x+1,y) H(x,y+1)^-1 V(x,y)^-1 ): corner vertex -> (arriving direction, departing direction, arriving backwards?, departing backwards?)
            pas = {((x + 1) % X if x + 1 >= X else x + 1, y): ('W', 'N', 0, 0), ((x + 1) % X if x + 1 >= X else x + 1, (y + 1) % Y if y + 1 >= Y else y + 1): ('S', 'W', 0, 1),
                   (x, (y + 1) % Y if y + 1 >= Y else y + 1): ('E', 'S', 1, 1), (x, y): ('N', 'E', 1, 0)}
            assert len(pas) == 4; on = {g.ix['H', x, y], g.ix['V', (x + 1) % X, y], g.ix['H', x, (y + 1) % Y], g.ix['V', x, y]}; assert len(on) == 4
        for e in range(g.ne):
            if g.w[e]:
                E = ends(J1[e], J[e], e in on)
                if E is None: return Fr(0), Fr(1)
                val *= E[2]
            c *= (J[e] + 1) * (J1[e] + 1)
        for hs in g.nodes:
            t = [0 if h is None else h[0] for h in hs]; z = [0 if h is None else 1 for h in hs]
            c /= norm2(*[J[e] * q for e, q in zip(t, z)]) * norm2(*[J1[e] * q for e, q in zip(t, z)])
        for xy, a, k in s.v:
            dirs = [d for d, _, _ in a]; din = dout = None; fi = fo = 0
            if p is not None and xy in pas: di, do, fi, fo = pas[xy]; din, dout = dirs.index(di), dirs.index(do)
            val *= vscalar(''.join(str(e) for _, _, e in a), tuple(J1[i] for _, i, _ in a), tuple(J[i] for _, i, _ in a), None if k is None else J1[k], None if k is None else J[k], din, dout, fi, fo)
            if not val: return Fr(0), Fr(1)
        return val, c
def value(rc): r, c = rc; return (0 if r == 0 else (1 if r > 0 else -1), r * r * c)

if __name__ == '__main__':
    import time; t = time.time()
    # link integrals: selection rules and rank one, all pairs of labels up to 6 (spin 3)
    for A in range(7):
        for B in range(7):
            assert (ends(A, B, False) is not None) == (A == B); assert (ends(A, B, True) is not None) == (abs(A - B) == 1)
    print('link integrals exact, A,A\' <= 6: rank one; vanish unless A\'=A (no strand) resp. A\'=A+-1 (strand)', round(time.time() - t, 1), 's')
