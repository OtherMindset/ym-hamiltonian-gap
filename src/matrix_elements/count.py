"""Exact number of gauge-invariant basis states by 8*T_el = sum J(J+2), per flux sector, from the counting theorem
   #(link labels J) = prod_v dim Inv(prod_{e at v} V_J), dim Inv(a,b,c,d) = int chi_a chi_b chi_c chi_d,
by a transfer matrix in direction 2 (integers only).  Characters are integrated exactly by weight counting; no intertwiner labels are used."""
import sys, math, itertools, time, numpy as np
def dims(M):
    """D[a,b,c,d] = dim Inv, from weight multiplicities: #(weight 0) - #(weight 2)"""
    w = np.zeros((M + 1, 2 * M + 1), np.int64)
    for a in range(M + 1): w[a, [M + m for m in range(-a, a + 1, 2)]] = 1
    p = np.array([[np.convolve(w[a], w[b]) for b in range(M + 1)] for a in range(M + 1)])      # weights of a x b, centre 2M
    c = 2 * M; r = p[:, :, ::-1]; D = np.einsum('abm,cdm->abcd', p, r); s = np.zeros_like(p); s[:, :, 2:] = p[:, :, :-2]
    return D - np.einsum('abm,cdm->abcd', s, r)
def count(n1, p1, n2, p2, E8):
    """dict sector (h,v) -> array N[e], e = 0..E8 (h, v = 0 in free directions)"""
    X = n1 if p1 else n1 + 1; M = int(math.isqrt(E8 + 1)); D = dims(M); en = [j * (j + 2) for j in range(M + 1)]
    trip = lambda n, last0: [t for t in itertools.product(range(M + 1), repeat=n) if sum(en[j] for j in t) <= E8 and (not last0 or t[-1] == 0)]
    V = trip(X, False); HT = trip(X, not p1); Va = np.array(V); Ev = np.array([sum(en[j] for j in t) for t in V]); nv = len(V); T = {}
    for h in HT:                                           # row of horizontal links h[x] from x to x+1; h[X-1] = wrap link (0 if free)
        A = np.ones((nv, nv), np.int64)
        for x in range(X): A = A * D[h[x - 1], h[x]][Va[:, x][:, None], Va[:, x][None, :]]
        if A.any():
            k = (h[-1] % 2 if p1 else 0, sum(en[j] for j in h)); T[k] = T.get(k, 0) + A
    ny = n2 if p2 else n2 + 1; out = {}
    par = Va.sum(1) % 2
    # polynomials: P[(hpar,e)] = matrix/vector ; the energy of the vertical links above a row is added after each row
    if p2: cur = {(0, int(e)): np.diag((Ev == e).astype(np.int64)) for e in sorted(set(Ev))}
    else: v0 = V.index((0,) * X); cur = {(0, 0): np.eye(nv, dtype=np.int64)[v0:v0 + 1]}
    for y in range(ny):
        new = {}
        for (a, e), P in cur.items():
            for (b, f), A in T.items():
                if e + f > E8: continue
                Q = P.astype(float) @ A.astype(float); assert Q.max() < 2.0 ** 52; Q = Q.astype(np.int64)      # exact: all partial sums are integers below 2^52
                if y == ny - 1:                             # last row: close with the first vertical links (periodic) or with 0
                    for s in (0, 1):
                        z = int(np.trace(Q * (par == s))) if p2 else (int(Q[0, v0]) if s == 0 else 0)
                        if z: out.setdefault(((a + b) % 2, s), np.zeros(E8 + 1, dtype=object))[e + f] += z
                else:
                    for g in sorted(set(Ev[Ev <= E8 - e - f])):
                        m = Ev == g; R = Q * m
                        if R.any(): k = ((a + b) % 2, e + f + int(g)); new[k] = new.get(k, 0) + R
        cur = new
    return out
if __name__ == '__main__':
    import refgen; t = time.time()
    for L, E in (((1, 0, 1, 0), 480), ((2, 0, 1, 0), 128), ((2, 1, 1, 0), 128), ((2, 0, 2, 0), 64), ((3, 1, 1, 0), 64), ((2, 1, 2, 0), 48), ((3, 0, 2, 0), 40), ((2, 1, 2, 1), 48), ((3, 1, 2, 1), 32), ((3, 0, 3, 0), 32), ((3, 1, 3, 0), 24), ((3, 1, 3, 1), 24)):
        c = count(*L, E); n1, p1, n2, p2 = L; g = refgen.lattice(*L); B = refgen.basis(g, E); d = {}
        X = range(n1 if p1 else n1 + 1); Y = range(n2 if p2 else n2 + 1)
        for J in B:
            h = sum(J[g.ix['H', 0 if n1 > 0 else 0, y]] for y in Y) % 2 if p1 else 0; v = sum(J[g.ix['V', x, 0]] for x in X) % 2 if p2 else 0
            d.setdefault((h, v), np.zeros(E + 1, dtype=object))[g.energy8(J)] += 1
        ok = c.keys() == d.keys() and all((c[k] == d[k]).all() for k in c)
        print(L, '8T <=', E, 'per sector', {k: int(sum(v)) for k, v in sorted(c.items())}, 'enumeration of labels', 'EQUAL level by level' if ok else 'DIFFERENT', round(time.time() - t, 1), 's', flush=True)
        assert ok
