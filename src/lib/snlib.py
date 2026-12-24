"""Spin-network (gauge-invariant) exact diagonalisation of
      K_lambda = 1/2 sum_e C_e + lambda sum_p (2 - tr U_p),   SU(2), free boundaries,
on an Lx x Ly block of plaquettes.  (Session O2.)

Conventions
-----------
* labels are doubled spins J = 2j (integers).
* 2-valent corner vertices are eliminated: the links meeting there carry one spin, so they
  are merged into one edge whose kinetic weight w is the number of links.
* 4-valent vertices (cyclic order E,N,W,S) are resolved into two trivalent nodes
  (E,N,k) and (k,W,S) joined by a virtual edge k with weight 0 and trivial holonomy.
  k is the intertwiner label.
* trivalent planar graph => one formula for tr U_p: the product over the trivalent nodes met
  by the boundary of p of
     t(l; a,b -> a',b') = (-1)^{l+a+b'+1/2} [d_a d_a' d_b d_b']^{1/4} {l a b; 1/2 b' a'}
  where a (incoming) and b (outgoing) are the boundary edges and l is the external leg.
"""
import itertools
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spl


class Graph:
    """edges: weights w[e]; nodes: triples of edges in cyclic (ccw) order;
    faces: list of dict(edges=[...], corners=[(leg, e_in, e_out), ...])."""

    def __init__(self, Lx, Ly):
        self.Lx, self.Ly = Lx, Ly
        # --- links
        links = {}
        for x in range(Lx + 1):
            for y in range(Ly + 1):
                if x < Lx: links[('H', x, y)] = len(links)
                if y < Ly: links[('V', x, y)] = len(links)
        nl = len(links)
        self.nlinks = nl
        parent = list(range(nl))

        def find(i):
            while parent[i] != i: i = parent[i]
            return i

        def star(x, y):   # E,N,W,S
            d = {}
            if x < Lx: d['E'] = links[('H', x, y)]
            if y < Ly: d['N'] = links[('V', x, y)]
            if x > 0: d['W'] = links[('H', x - 1, y)]
            if y > 0: d['S'] = links[('V', x, y - 1)]
            return d
        verts = [(x, y) for x in range(Lx + 1) for y in range(Ly + 1)]
        for v in verts:
            s = star(*v)
            if len(s) == 2:
                a, b = s.values()
                parent[find(a)] = find(b)
        roots = sorted({find(i) for i in range(nl)})
        eid = {r: i for i, r in enumerate(roots)}
        self.link_edge = {k: eid[find(i)] for k, i in links.items()}
        w = [0] * len(roots)
        for i in range(nl): w[eid[find(i)]] += 1
        # --- nodes
        nodes, virt = [], {}
        nodeid = {}
        for v in verts:
            s = {k: eid[find(i)] for k, i in star(*v).items()}
            if len(s) == 3:
                nodeid[v] = len(nodes)
                nodes.append(tuple(s[c] for c in 'ENWS' if c in s))
            elif len(s) == 4:
                k = len(w); w.append(0); virt[v] = k
                nodeid[v] = len(nodes)
                nodes.append((s['E'], s['N'], k))
                nodes.append((k, s['W'], s['S']))
        self.w = np.array(w); self.ne = len(w); self.nodes = nodes; self.virt = virt
        # --- faces, boundary traversed counterclockwise
        faces = []
        self.plaq = []
        for x in range(Lx):
            for y in range(Ly):
                # ccw: bottom (->E), right (->N), top (->W), left (->S)
                bot = self.link_edge[('H', x, y)]; rig = self.link_edge[('V', x + 1, y)]
                top = self.link_edge[('H', x, y + 1)]; lef = self.link_edge[('V', x, y)]
                seq = [(bot, (x + 1, y), rig, 'W', 'N'), (rig, (x + 1, y + 1), top, 'S', 'W'),
                       (top, (x, y + 1), lef, 'E', 'S'), (lef, (x, y), bot, 'N', 'E')]
                fe, corners, cn = [], [], []
                for ein, v, eout, din, dout in seq:
                    if ein not in fe: fe.append(ein)
                    s = {k: eid[find(i)] for k, i in star(*v).items()}
                    if len(s) == 2: continue
                    if len(s) == 3:
                        leg = [s[c] for c in s if c not in (din, dout)][0]
                        corners.append((leg, ein, eout)); cn.append(nodeid[v])
                    else:
                        k = virt[v]
                        half = lambda c: 'EN' if c in 'EN' else 'WS'
                        mate = {'E': 'N', 'N': 'E', 'W': 'S', 'S': 'W'}
                        if half(din) == half(dout):
                            corners.append((k, ein, eout)); cn.append(nodeid[v] + (din in 'WS'))
                        else:
                            corners.append((s[mate[din]], ein, k))
                            corners.append((s[mate[dout]], k, eout))
                            cn += [nodeid[v] + (din in 'WS'), nodeid[v] + (dout in 'WS')]
                            if k not in fe: fe.append(k)
                faces.append(dict(edges=fe, corners=corners, cnodes=cn)); self.plaq.append((x, y))
        self.faces = faces; self.nf = len(faces)


def corner_table(Mb, Ml):
    """T[L,A,B,sa,sb] with sa,sb in {0:down,1:up} (shift of a, b by -/+ 1/2)."""
    L = np.arange(Ml + 1)[:, None, None]; A = np.arange(Mb + 1)[None, :, None]; B = np.arange(Mb + 1)[None, None, :]
    T = np.zeros((Ml + 1, Mb + 1, Mb + 1, 2, 2))
    ok = ((L + A + B) % 2 == 0) & (L <= A + B) & (L >= abs(A - B))

    def dd(A, B):       # both down from (A,B)
        with np.errstate(all='ignore'):
            v = np.sqrt(np.maximum(((L + A + B) / 2 + 1) * (A + B - L) / 2, 0)) / (A * (A + 1.) * B * (B + 1.))**.25
        return np.where((A > 0) & (B > 0), np.nan_to_num(v, nan=0., posinf=0.), 0.)

    def ud(A, B):       # A up, B down
        with np.errstate(all='ignore'):
            v = np.sqrt(np.maximum((L + B - A) / 2 * ((L + A - B) / 2 + 1), 0)) / ((A + 1.) * (A + 2.) * B * (B + 1.))**.25
        return np.where(B > 0, np.nan_to_num(v, nan=0., posinf=0.), 0.)
    T[..., 0, 0] = np.where(ok, dd(A, B), 0)
    T[..., 1, 1] = np.where(ok, dd(A + 1, B + 1), 0)
    T[..., 1, 0] = np.where(ok, ud(A, B), 0)                                   # a up, b down : +
    T[..., 0, 1] = np.where(ok, -ud(B, A), 0)                                  # a down, b up : -
    return T


class Basis:
    def __init__(self, g, M, Ecut=None, Mk=None):
        """M = 2 j_max on physical edges; Mk = cap on virtual labels (default 2M: no cap);
        Ecut = optional cap on the electric energy 1/2 sum w j(j+1)."""
        self.g, self.M = g, M
        Mk = 2 * M if Mk is None else Mk
        self.cap = np.where(g.w > 0, M, Mk)
        self.Mmax = int(self.cap.max()); self.Ecut = Ecut
        ne = g.ne
        order = []; left = set(range(ne))     # greedy ordering: close nodes early
        while left:
            def score(e):
                s = 0
                for nd in g.nodes:
                    if e in nd:
                        k = sum((x in order) for x in nd)
                        s += {0: 0, 1: 1, 2: 10}[k]
                return s
            e = max(sorted(left), key=score); order.append(e); left.remove(e)
        S = np.zeros((1, ne), dtype=np.int16); En = np.zeros(1)
        done = set()
        for e in order:
            r = np.arange(self.cap[e] + 1)
            nn = [nd for nd in g.nodes if e in nd and all((x in done) or x == e for x in nd)]
            keepS, keepE = [], []
            for J in r:
                m = np.ones(len(S), bool)
                for nd in nn:
                    a, b = [S[:, x] for x in nd if x != e]
                    m &= (J <= a + b) & (J >= np.abs(a - b)) & ((a + b + J) % 2 == 0)
                En2 = En + 0.5 * g.w[e] * J * (J + 2) / 4
                if Ecut is not None: m &= En2 <= Ecut + 1e-9
                T = S[m].copy(); T[:, e] = J
                keepS.append(T); keepE.append(En2[m])
            S = np.concatenate(keepS); En = np.concatenate(keepE); done.add(e)
        # 64-bit linear hash (wraparound); uniqueness is checked here and every match is verified in index()
        rng = np.random.default_rng(12345)
        while True:
            self.radix = rng.integers(1, 2**63 - 1, size=ne, dtype=np.int64) | 1
            key = S.astype(np.int64) @ self.radix
            o = np.argsort(key, kind='stable'); kk = key[o]
            if len(kk) < 2 or np.all(kk[1:] != kk[:-1]): break
        # keep the vacuum first: order by (energy, key) for the states, keep a sorted key view
        o2 = np.lexsort((key, En)); self.S, self.E = S[o2], En[o2]
        key = key[o2]; self._srt = np.argsort(key); self.key = key[self._srt]
        self.N = len(o2)

    def index(self, S):
        k = S.astype(np.int64) @ self.radix
        i = np.searchsorted(self.key, k); i = np.minimum(i, self.N - 1); i = self._srt[i]
        return i, np.all(self.S[i] == S, axis=1)

    def plaquette(self, f):
        """sparse matrix of tr U_f"""
        g = self.g; T = corner_table(self.Mmax + 1, self.Mmax + 1)
        F = g.faces[f]; fe = F['edges']; pos = {e: i for i, e in enumerate(fe)}
        rows, cols, vals = [], [], []
        for sig in itertools.product((1, 0), repeat=len(fe)):
            if sig[0] == 0: continue            # first edge goes up; the rest by symmetry
            v = np.ones(self.N)
            for (l, a, b) in F['corners']:
                v = v * T[self.S[:, l], self.S[:, a], self.S[:, b], sig[pos[a]], sig[pos[b]]]
            m = np.nonzero(v)[0]
            if len(m) == 0: continue
            S2 = self.S[m].copy()
            for e, s in zip(fe, sig): S2[:, e] += 2 * s - 1
            okk = np.all(S2 >= 0, axis=1) & np.all(S2 <= self.cap, axis=1)
            m, S2 = m[okk], S2[okk]
            if len(m) == 0: continue
            i, ok = self.index(S2)
            rows.append(i[ok]); cols.append(m[ok]); vals.append(v[m[ok]])
        if not rows: return sp.csr_matrix((self.N, self.N))
        A = sp.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(self.N, self.N))
        return (A + A.T).tocsr()

    def W(self):
        out = sp.csr_matrix((self.N, self.N))
        for f in range(self.g.nf): out = out + self.plaquette(f)
        out.sort_indices(); return out

    # ---- lattice symmetries that act by permuting labels (sign +1, see report)
    def perm(self, emap):
        """emap[e] = image edge. returns sparse permutation matrix R with (R psi)"""
        S2 = np.empty_like(self.S)
        for e, f in enumerate(emap): S2[:, f] = self.S[:, e]
        i, ok = self.index(S2); assert ok.all()
        return sp.csr_matrix((np.ones(self.N), (i, np.arange(self.N))), shape=(self.N, self.N))


def edge_map(g, fn):
    """fn maps a link key ('H'|'V',x,y) to a link key; returns the map on merged edges
    (virtual edges mapped via vertex image; only valid when the pairing EN|WS is preserved)."""
    m = [None] * g.ne
    for k, e in g.link_edge.items(): m[e] = g.link_edge[fn(k)]
    for v, k in g.virt.items(): m[k] = g.virt[fn(('P',) + v)[1:]]
    return m


def symmetries(g):
    Lx, Ly = g.Lx, g.Ly
    def Rx(k):   # x -> Lx - x
        t, x, y = k
        return (t, Lx - 1 - x, y) if t == 'H' else (t, Lx - x, y)
    def Ry(k):
        t, x, y = k
        return (t, x, Ly - 1 - y) if t == 'V' else (t, x, Ly - y)
    def R2(k): return Rx(Ry(k))
    def Dg(k):   # transpose (x,y)->(y,x), only for Lx==Ly
        t, x, y = k
        return ({'H': 'V', 'V': 'H', 'P': 'P'}[t], y, x)
    return dict(Rx=Rx, Ry=Ry, R2=R2, Dg=Dg)


def lowest(H, k=6, v0=None, tol=1e-10, ncv=None):
    if H.shape[0] <= 400:
        w, v = np.linalg.eigh(H.toarray()); return w[:k], v[:, :k]
    rng = np.random.default_rng(0)
    if v0 is None: v0 = rng.standard_normal(H.shape[0])
    # shift by +1: ARPACK's relative stopping rule never accepts an eigenvalue that is exactly 0
    w, v = spl.eigsh(H + sp.identity(H.shape[0], format='csr'), k=k, which='SA', v0=v0, tol=tol, ncv=ncv or max(4 * k + 1, 40), maxiter=20000)
    o = np.argsort(w); return w[o] - 1, v[:, o]


def one_plaquette(lam, N=400, k=4):
    from scipy.linalg import eigh_tridiagonal
    j = np.arange(N) / 2
    w = eigh_tridiagonal(2 * j * (j + 1) + 2 * lam, -lam * np.ones(N - 1), select='i', select_range=(0, k - 1), eigvals_only=True)
    return w


def solve(b, Ws, lams, k=6, tol=1e-9, v0=None, on_result=None):
    """lowest k levels of K_lambda for every lambda, with diagnostics of the low states"""
    W = sum(Ws[1:], Ws[0].copy()).tocsr(); Np = b.g.nf; out = []
    k = min(k, b.N - 1)
    for lam in lams:
        H = (sp.diags(b.E + 2 * lam * Np) - lam * W).tocsr()
        w, v = lowest(H, k=k, v0=v0, tol=tol)
        g0 = v[:, 0]; Wg = [A @ g0 for A in Ws]
        ov = [[float(v[:, i] @ x) for x in Wg] for i in range(1, k)]
        ev = [float(v[:, i] @ (W @ v[:, i])) for i in range(k)]
        el = [float((v[:, i]**2) @ b.E) for i in range(k)]
        r = dict(lam=float(lam), Ecut=b.Ecut, M=int(b.S[:, b.g.w > 0].max()), N=b.N, E=[float(x) for x in w], overlaps=ov, trU=ev, elec=el,
                 tail=float((v[:, 1]**2)[b.E > 0.8 * b.E.max()].sum()))
        out.append(r)
        if on_result: on_result(r)
        v0 = v[:, :min(4, k)].sum(1)
    return out
