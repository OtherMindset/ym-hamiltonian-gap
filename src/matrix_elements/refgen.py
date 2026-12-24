"""Reference generator for tr U_p on SU(2) spin networks (YM3 H3, round 3).  Standard library + numpy.  Shares no code with snlib.py.

Labels are doubled spins J = 2j.  A ribbon graph is a list of trivalent nodes, each a tuple of three HALF-EDGES in counterclockwise order;
a half-edge is (edge, end), end 0 = tail, 1 = head.  Faces are TRACED from this rotation system, never typed in.
Exact result (FORMULAS.md, Theorem 2):   <J'|tr U_p|J> = sign * sqrt(num/den),  J' = J +- 1 on every edge of the boundary of p.
"""
from fractions import Fraction
import itertools, numpy as np

def theta(A, B, C):
    """N(A,B,C)^2 = (S+1)! P! Q! R! / (A! B! C!)"""
    from math import factorial as f
    P, Q, R = (A + B - C) // 2, (B + C - A) // 2, (C + A - B) // 2; assert min(P, Q, R) >= 0 and (A + B + C) % 2 == 0
    return Fraction(f(P + Q + R + 1) * f(P) * f(Q) * f(R), f(A) * f(B) * f(C))

class Ribbon:
    """nodes: list of 3-tuples of half-edges (ccw); None marks a zero leg (spin 0).  weight[e] = 1 (link) or 0 (virtual edge)."""
    def __init__(s, nodes, weight, names, faces_at):
        s.nodes = nodes; s.w = weight; s.names = names; s.ne = len(weight); s.ix = {n: i for i, n in enumerate(names)}
        s.where = {}
        for n, hs in enumerate(nodes):
            for i, h in enumerate(hs):
                if h is not None: assert h not in s.where; s.where[h] = (n, i)
        assert len(s.where) == 2 * s.ne
        s.faces = [s.trace(e, d) for (e, d) in faces_at]         # d = 0: start along the orientation of e, face on the LEFT
        s.nf = len(s.faces)

    def trace(s, e, d):
        """walk with the face on the left: arriving by half-edge h, leave by the half-edge that precedes h in ccw order"""
        out = []; cur = (e, d)                                   # (edge, direction) ; direction 0 = tail -> head
        while True:
            arr = (cur[0], 1 - cur[1]); n, i = s.where[arr]; k = (i - 1) % 3
            if s.nodes[n][k] is None: k = (k - 1) % 3; zero = True
            else: zero = False
            dep = s.nodes[n][k]; leg = s.nodes[n][3 - i - k]
            nxt = (dep[0], dep[1])
            if zero: raise ValueError('zero leg inside a face')
            out.append(dict(node=n, a=cur[0], b=nxt[0], leg=None if leg is None else leg[0], against=cur[1]))
            cur = nxt
            if cur == (e, d): break
        return out                                               # list of corners: incoming edge a, outgoing edge b, third leg; 'against' refers to a

    def edges_of(s, p): return [c['a'] for c in s.faces[p]]
    def distinct(s, p): E = s.edges_of(p); return len(set(E)) == len(E)
    def against(s, p): return sum(c['against'] for c in s.faces[p])

    def admissible(s, J):
        for hs in s.nodes:
            A, B, C = [0 if h is None else J[h[0]] for h in hs]
            if (A + B + C) % 2 or C > A + B or C < abs(A - B): return False
        return True
    def energy8(s, J): return sum(w * j * (j + 2) for w, j in zip(s.w, J))      # 8 * electric energy

    def apply(s, p, J, corner_only=False):
        """tr U_p |J>  =  sum over J' of  sign*sqrt(q) |J'>;  returns {J': (sign, q)} with q a Fraction"""
        F = s.faces[p]; E = [c['a'] for c in F]; assert len(set(E)) == len(E), 'edge met twice'
        out = {}; sg0 = 1 if corner_only else (-1) ** s.against(p)
        for sig in itertools.product((1, -1), repeat=len(E)):
            up = dict(zip(E, sig)); num = 1; den = 1; sg = sg0
            for c in F:
                A, B, L = J[c['a']], J[c['b']], 0 if c['leg'] is None else J[c['leg']]
                P, R, Q, S = (A + B - L) // 2, (A + L - B) // 2, (B + L - A) // 2, (A + B + L) // 2
                u, v = up[c['a']], up[c['b']]
                if u == 1 and v == 1: num *= (P + 1) * (S + 2)
                elif u == -1 and v == -1: num *= P * (S + 1)
                elif u == 1: num *= Q * (R + 1)
                else: num *= R * (Q + 1); sg = -sg
                m = max(A, A + u); den *= m * (m + 1)
                if num == 0: break
            if num == 0: continue
            K = list(J)
            for e, u in up.items(): K[e] += u
            out[tuple(K)] = (sg, Fraction(num, den))
        return out

    # ---- Theorem 4: faces that run twice through an edge (periodic side of length 1).  Exact, valid for every face of refgen.lattice.
    def _plan(s, p):
        """strand order on doubly traversed edges and a compatible order of the corners at every node"""
        F = s.faces[p]; n = len(F); trav = {}
        for i, c in enumerate(F): trav.setdefault(c['a'], []).append(i)          # traversal i of the walk runs along edge a_i, from corner i-1 to corner i
        dbl = [e for e in trav if len(trav[e]) == 2]; assert all(len(t) <= 2 for t in trav.values())
        for flip in itertools.product((0, 1), repeat=len(dbl)):
            rank = {i: 0 for i in range(n)}                                       # rank of a strand on its edge: 0 fuses first, 1 second
            for e, f in zip(dbl, flip): rank[trav[e][1 - f]] = 1; rank[trav[e][f]] = 0
            order = []; ok = True
            for nd in {c['node'] for c in F}:
                cs = [i for i, c in enumerate(F) if c['node'] == nd]; less = {(i, j) for i in cs for j in cs if i != j for (u, x) in ((i, F[i]['a']), ((i + 1) % n, F[i]['b']))
                                                                              for (v, y) in ((j, F[j]['a']), ((j + 1) % n, F[j]['b'])) if x == y and rank[u] < rank[v]}
                todo = list(cs)
                while todo:
                    m = [j for j in todo if not any((i, j) in less for i in todo)]
                    if not m: ok = False; break
                    order.append(m[0]); todo.remove(m[0])
                if not ok: break
            if ok: return F, trav, rank, order
        raise ValueError('no compatible order')

    def apply_walk(s, p, J):
        """like apply(), any face; returns {J': (sign, Fraction q)} with element = sign*sqrt(q).  Also stores unnormalised coefficients in s.raw"""
        F, trav, rank, order = s._plan(p); n = len(F); c = {}
        for sig in itertools.product((1, -1), repeat=n):                          # sig[i] = shift made by traversal i
            before = {}; w = Fraction(1); K = list(J); bad = False
            for e, t in trav.items():
                A = J[e]
                for i in sorted(t, key=lambda i: rank[i]):
                    before[i] = A
                    if A + sig[i] < 0: bad = True; break
                    if sig[i] < 0: w /= A * (A + 1)
                    A += sig[i]
                if bad: break
                K[e] = A
            if bad: continue
            lab = {nd: [0 if h is None else J[h[0]] for h in s.nodes[nd]] for nd in {q['node'] for q in F}}
            for i in order:
                q = F[i]; nd = q['node']; hs = s.nodes[nd]; j = (i + 1) % n
                ia = hs.index((q['a'], q['against'] ^ 1)); ib = (ia - 1) % 3; il = 3 - ia - ib; A, B, L = lab[nd][ia], lab[nd][ib], lab[nd][il]; assert (A, B) == (before[i], before[j])
                P, R, Q, T = (A + B - L) // 2, (A + L - B) // 2, (B + L - A) // 2, (A + B + L) // 2; u, v = sig[i], sig[j]
                w *= (1 if v == 1 else Q) if u == 1 else (-R if v == 1 else P * (T + 1))
                if not w: break
                lab[nd][ia] += u; lab[nd][ib] += v
            if w: K = tuple(K); c[K] = c.get(K, 0) + w
        s.raw = {K: (-1) ** s.against(p) * w for K, w in c.items() if w}; out = {}
        for K, w in s.raw.items():
            r = Fraction(1)
            for a, b in zip(J, K): r *= Fraction(a + 1, b + 1)
            for hs in s.nodes: r *= theta(*[0 if h is None else K[h[0]] for h in hs]) / theta(*[0 if h is None else J[h[0]] for h in hs])
            out[K] = (1 if w > 0 else -1, w * w * r)
        return out

    def apply_array(s, p, S, corner_only=False):
        """vectorised: S = int64 array (states x edges).  yields (shift vector, sign array, num array, den array); exact int64 (labels <= 60)"""
        F = s.faces[p]; E = [c['a'] for c in F]; assert len(set(E)) == len(E)
        S = S.astype(np.int64); sg0 = 1 if corner_only else (-1) ** s.against(p); zero = np.zeros(len(S), np.int64)
        for sig in itertools.product((1, -1), repeat=len(E)):
            up = dict(zip(E, sig)); num = np.ones(len(S), np.int64); den = np.ones(len(S), np.int64); sg = sg0
            for c in F:
                A, B, L = S[:, c['a']], S[:, c['b']], zero if c['leg'] is None else S[:, c['leg']]
                P, R, Q, T = (A + B - L) // 2, (A + L - B) // 2, (B + L - A) // 2, (A + B + L) // 2
                u, v = up[c['a']], up[c['b']]
                if u == v: num = num * ((P + 1) * (T + 2) if u == 1 else P * (T + 1))
                elif u == 1: num = num * Q * (R + 1)
                else: num = num * R * (Q + 1); sg = -sg
                m = A + (u == 1); den = den * np.maximum(m * (m + 1), 1)
            d = np.zeros(s.ne, np.int64)
            for e, u in up.items(): d[e] = u
            yield d, sg, num, den

    def sign_set(s):
        """edge set X with |X n boundary(p)| = against(p) mod 2 for every p, or None.  Then D_X W_p D_X = corner formula, D_X = (-1)^{sum_X J}"""
        n = s.nf; rows = []
        for p in range(n):
            r = 0
            for e in s.edges_of(p): r ^= 1 << e
            rows.append(r | ((s.against(p) & 1) << s.ne))
        piv = {}
        for r in rows:
            for b, q in piv.items():
                if r >> b & 1: r ^= q
            low = r & ((1 << s.ne) - 1)
            if low == 0:
                if r: return None
                continue
            b = low.bit_length() - 1
            for c in piv:
                if piv[c] >> b & 1: piv[c] ^= r
            piv[b] = r
        return sorted(b for b, q in piv.items() if q >> s.ne & 1)


def lattice(n1, per1, n2, per2):
    """n1 x n2 plaquettes, direction i periodic (1) or free (0).  Links run E and N; four-valent vertex (E,N,W,S) -> (E,N,k),(k',W,S), k runs from
    the (W,S) node to the (E,N) node.  Names ('H',x,y), ('V',x,y), ('K',x,y)."""
    X = n1 if per1 else n1 + 1; Y = n2 if per2 else n2 + 1; names = []
    hasH = lambda x, y: per1 or 0 <= x < n1
    hasV = lambda x, y: per2 or 0 <= y < n2
    for x in range(X):
        for y in range(Y):
            if hasH(x, y): names.append(('H', x, y))
            if hasV(x, y): names.append(('V', x, y))
    links = len(names)
    arms = {}
    for x in range(X):
        for y in range(Y):
            a = {}
            if hasH(x, y): a['E'] = (('H', x, y), 0)
            if hasV(x, y): a['N'] = (('V', x, y), 0)
            if hasH(x - 1, y): a['W'] = (('H', (x - 1) % X, y), 1)
            if hasV(x, y - 1): a['S'] = (('V', x, (y - 1) % Y), 1)
            arms[x, y] = a
            if len(a) == 4: names.append(('K', x, y))
    ix = {n: i for i, n in enumerate(names)}; nodes = []
    for (x, y), a in arms.items():
        h = {c: (ix[n], e) for c, (n, e) in a.items()}
        if len(a) == 4:
            k = ix['K', x, y]; nodes.append((h['E'], h['N'], (k, 1))); nodes.append(((k, 0), h['W'], h['S']))
        elif len(a) == 3: nodes.append(tuple(h[c] for c in 'ENWS' if c in h))
        else:                                                    # two-valent corner of a box: zero leg on the outside
            for c, d in (('E', 'N'), ('N', 'W'), ('W', 'S'), ('S', 'E')):
                if c in h and d in h: nodes.append((h[c], h[d], None))
    pl = [(x, y) for x in range(n1) for y in range(n2)]
    g = Ribbon(nodes, [1] * links + [0] * (len(names) - links), names, [(ix['H', x, y], 0) for x, y in pl]); g.plaq = pl
    return g


def basis(g, E8, flux=None):
    """all admissible labels with 8*T_el <= E8 (independent depth-first enumeration)"""
    order = []; left = set(range(g.ne)); inc = {e: [n for n, hs in enumerate(g.nodes) if any(h is not None and h[0] == e for h in hs)] for e in left}
    known = lambda n, S: sum(1 for h in g.nodes[n] if h is None or h[0] in S)
    done = set()
    while left:
        e = max(left, key=lambda e: (sum(known(n, done) == 2 for n in inc[e]), sum(known(n, done) for n in inc[e]), g.w[e], -e)); order.append(e); done.add(e); left.remove(e)
    out = []; J = [0] * g.ne; pos = {e: i for i, e in enumerate(order)}
    chk = [[n for n in inc[e] if all(h is None or pos[h[0]] <= i for h in g.nodes[n])] for i, e in enumerate(order)]
    def go(i, en):
        if i == g.ne:
            if g.admissible(J): out.append(tuple(J))             # needed only when an edge is a loop at a node
            return
        e = order[i]; lo, hi, par = 0, None, None
        for n in chk[i]:
            o = [0 if h is None else J[h[0]] for h in g.nodes[n] if h is None or h[0] != e]
            if len(o) < 2: o = None
            if o is None: continue
            lo = max(lo, abs(o[0] - o[1])); hi = o[0] + o[1] if hi is None else min(hi, o[0] + o[1]); q = (o[0] + o[1]) % 2
            if par is None: par = q
            elif par != q: return
        j = lo
        if hi is None: hi = 10 ** 9
        step = 1 if par is None else 2
        if par is not None and lo % 2 != par: j += 1
        while j <= hi:
            e2 = en + g.w[e] * j * (j + 2)
            if e2 > E8: break
            if g.w[e] == 0 and j * (j + 2) > 2 * E8: break      # guard only: k <= sum of two spins at its vertex
            J[e] = j; go(i + 1, e2); j += step
        J[e] = 0
    go(0, 0); out.sort(key=lambda s: (g.energy8(s), s)); return out


if __name__ == '__main__':
    for L in ((1, 0, 1, 0), (2, 0, 1, 0), (2, 0, 2, 0), (3, 0, 3, 0), (2, 1, 1, 0), (3, 1, 1, 0), (2, 1, 2, 0), (3, 1, 3, 0), (4, 1, 2, 0), (2, 1, 2, 1), (3, 1, 2, 1), (4, 1, 2, 1), (4, 1, 4, 1), (6, 1, 6, 1), (3, 1, 3, 1), (5, 1, 5, 1), (5, 1, 3, 1)):
        g = lattice(*L); X = g.sign_set()
        print(L, 'edges', g.ne, 'faces', g.nf, 'corners', sorted({len(f) for f in g.faces}), 'distinct edges:', all(g.distinct(p) for p in range(g.nf)),
              'against:', sorted({g.against(p) for p in range(g.nf)}), 'signs removable:', 'NO' if X is None else 'yes, |X| = %d' % len(X))
