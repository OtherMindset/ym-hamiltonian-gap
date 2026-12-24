"""PERIODIC tori (session O2, extra).  L1,L2 >= 2: same corner formula as snlib (all boundary edges of a plaquette are
distinct).  1x1 torus: two links A,B at one vertex, solved in polynomials of trA, trB, trAB on the 3-d orbit space.
Sector convention: Tr_phys runs over ALL gauge-invariant functions, i.e. all four Z2 x Z2 electric-flux (winding) sectors."""
import numpy as np
from snlib import *

class Torus:
    def __init__(self, Lx, Ly):
        assert Lx >= 2 and Ly >= 2
        self.Lx, self.Ly = Lx, Ly; n = Lx * Ly; self.nlinks = 2 * n
        H = lambda x, y: 2 * ((x % Lx) * Ly + (y % Ly)); V = lambda x, y: H(x, y) + 1; K = lambda x, y: 2 * n + H(x, y) // 2
        nd = lambda x, y: 2 * (H(x, y) // 2)
        self.w = np.array([1] * (2 * n) + [0] * n); self.ne = 3 * n; self.nodes = []; self.virt = {}
        for x in range(Lx):
            for y in range(Ly):
                self.nodes += [(H(x, y), V(x, y), K(x, y)), (K(x, y), H(x - 1, y), V(x, y - 1))]
        self.faces = []; self.plaq = []
        for x in range(Lx):
            for y in range(Ly):
                b, r, t, l = H(x, y), V(x + 1, y), H(x, y + 1), V(x, y); k1, k2 = K(x + 1, y), K(x, y + 1)
                # ccw: bottom -> [NW corner at (x+1,y)] -> right -> [WS at (x+1,y+1)] -> top -> [ES at (x,y+1)] -> left -> [EN at (x,y)]
                corners = [(V(x + 1, y - 1), b, k1), (H(x + 1, y), k1, r), (K(x + 1, y + 1), r, t),
                           (V(x, y + 1), t, k2), (H(x - 1, y + 1), k2, l), (K(x, y), l, b)]
                cn = [nd(x + 1, y) + 1, nd(x + 1, y), nd(x + 1, y + 1) + 1, nd(x, y + 1), nd(x, y + 1) + 1, nd(x, y)]
                fe = [b, k1, r, t, k2, l]; assert len(set(fe)) == 6
                self.faces.append(dict(edges=fe, corners=corners, cnodes=cn)); self.plaq.append((x, y))
        self.nf = n

    def winding(self, S):
        """Z2 electric flux through the two non-contractible cuts (parity of 2j summed over the cut links)"""
        n = self.Lx * self.Ly; Lx, Ly = self.Lx, self.Ly
        h = sum(S[:, 2 * (0 * Ly + y)] for y in range(Ly)) % 2; v = sum(S[:, 2 * (x * Ly) + 1] for x in range(Lx)) % 2
        return h, v


def torus11(lam, N, k=None):
    """1x1 torus: K = 1/2 (C_A + C_B) + lam (2 - tr ABA^-1B^-1);  potential = 4 lam (1+2xyz-x^2-y^2-z^2)"""
    nq = N + 5
    th = np.arange(1, nq + 1) * np.pi / (nq + 1); cx = np.cos(th); wx = 2 / (nq + 1) * np.sin(th)**2
    gu, gw = np.polynomial.legendre.leggauss(nq); gw = gw / 2
    X, Y, U = np.meshgrid(cx, cx, gu, indexing='ij'); W = (wx[:, None, None] * wx[None, :, None] * gw[None, None, :]).ravel()
    X, Y, U = X.ravel(), Y.ravel(), U.ravel(); Z = X * Y + np.sqrt((1 - X**2) * (1 - Y**2)) * U
    # orthonormal tensor basis U_a(x) U_b(y) P_c-like: use characters times associated polynomials in z via products, then orthonormalise by sector
    def cheb(x):
        P = [np.ones_like(x), 2 * x]; Q = [np.zeros_like(x), 2 * np.ones_like(x)]
        for n in range(2, N + 1):
            P.append(2 * x * P[-1] - P[-2]); Q.append(2 * P[n - 1] + 2 * x * Q[-1] - Q[-2])
        return P, Q
    (px, dx), (py, dy), (pz, dz) = cheb(X), cheb(Y), cheb(Z)
    ev = {}
    for sx in (0, 1):
        for sy in (0, 1):     # parity under A->-A, B->-B : (a+c, b+c) mod 2
            idx = [(a, b, c) for a in range(N + 1) for b in range(N + 1 - a) for c in range(N + 1 - a - b) if (a + c) % 2 == sx and (b + c) % 2 == sy]
            F = np.array([px[a] * py[b] * pz[c] for a, b, c in idx]); Fx = np.array([dx[a] * py[b] * pz[c] for a, b, c in idx])
            Fy = np.array([px[a] * dy[b] * pz[c] for a, b, c in idx]); Fz = np.array([px[a] * py[b] * dz[c] for a, b, c in idx])
            q = lambda P, c, Q: (P * (W * c)) @ Q.T
            G = q(F, 1., F); cxz = q(Fx, (Y - X * Z) / 4, Fz); cyz = q(Fy, (X - Y * Z) / 4, Fz)
            Hm = .5 * (q(Fx, (1 - X**2) / 4, Fx) + q(Fy, (1 - Y**2) / 4, Fy) + 2 * q(Fz, (1 - Z**2) / 4, Fz) + cxz + cxz.T + cyz + cyz.T)
            Hm = Hm + 4 * lam * q(F, 1 + 2 * X * Y * Z - X**2 - Y**2 - Z**2, F)
            s, V = np.linalg.eigh(G); keep = s > 1e-11 * s.max(); Q = V[:, keep] / np.sqrt(s[keep])
            ev[(sx, sy)] = np.linalg.eigvalsh(Q.T @ Hm @ Q)
    return ev
