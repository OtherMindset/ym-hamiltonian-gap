"""test_ver.py -- R2's test of H1's verifier kernel `ver` (mode 0) against exact rational arithmetic.
For random small instances (n not a multiple of 8 included, interval data of non-zero width) it checks, for matrices M drawn from the
interval data (end points and interior points), in exact rationals:
   rF^2 >= ||M V - V diag(w)||_F^2 ,  dF^2 >= ||V^T V - 1||_F^2 ,  eta >= dF*max|w| + sqrt(1+dF)*rF  (squared, exact),
   lo_k <= min((w_k-eta)/(1+dF), (w_k-eta)/(1-dF)),
and, with mpmath at 60 digits, that lo_k <= the k-th eigenvalue of M (the claim of the a posteriori lemma).
usage: test_ver.py path/to/ver [instances]"""
import sys, os, struct, subprocess, tempfile, random
from fractions import Fraction as Fr
import numpy as np, mpmath as mp
mp.mp.dps = 60
ver = sys.argv[1]; NI = int(sys.argv[2]) if len(sys.argv) > 2 else 24
rnd = random.Random(424242); nprng = np.random.default_rng(424242)
def run(n, nq, c, lam, lam2, eP, d, W, X, w, V):
    td = tempfile.mkdtemp(); a, b = td + '/i', td + '/o'
    with open(a, 'wb') as f:
        f.write(struct.pack('<6q', n, nq, n, len(W), len(X), 0)); f.write(struct.pack('<6d', c[0], c[1], lam[0], lam[1], lam2[0], lam2[1]))
        f.write(np.asarray(eP, '<f8').tobytes()); f.write(np.asarray([x[0] for x in d], '<f8').tobytes()); f.write(np.asarray([x[1] for x in d], '<f8').tobytes())
        for Z in (W, X):
            f.write(np.asarray([z[0] for z in Z], '<i8').tobytes()); f.write(np.asarray([z[1] for z in Z], '<i8').tobytes())
            f.write(np.asarray([z[2] for z in Z], '<f8').tobytes()); f.write(np.asarray([z[3] for z in Z], '<f8').tobytes())
        f.write(np.asarray(w, '<f8').tobytes()); f.write(np.ascontiguousarray(V, '<f8').tobytes())
    r = subprocess.run([ver, a, b]); out = np.fromfile(b, '<f8') if r.returncode == 0 else None
    for x in (a, b):
        if os.path.exists(x): os.remove(x)
    os.rmdir(td); return r.returncode, out
def pick(lo, hi, how):
    if how == 0: return Fr(lo)
    if how == 1: return Fr(hi)
    return Fr(lo) + (Fr(hi) - Fr(lo)) * Fr(rnd.randrange(0, 1001), 1000)
bad = 0; tested = 0; mats = 0; slack = []
for inst in range(NI):
    n = rnd.choice([3, 5, 8, 11, 13, 16, 19]); nq = rnd.choice([1, 2, 4])
    wid = rnd.choice([0.0, 1e-13, 1e-9])                                  # width of the interval data
    iv = lambda x: (x, x + abs(x) * wid + wid * 1e-3) if wid else (x, x)
    eP = [rnd.randrange(0, 40) / 8.0 for _ in range(n)]; c = iv(rnd.random()); lam = iv(rnd.random() * 0.6); lam2 = iv(lam[0] * lam[0])
    d = [iv(1.0 / (2.0 + 5 * rnd.random())) for _ in range(nq)]
    W = []
    for i in range(n):
        for j in range(i + 1, n):
            if rnd.random() < 0.4:
                x = iv(rnd.uniform(-1.5, 1.5)); x = (min(x), max(x)); W.append((i, j) + x); W.append((j, i) + x)
    X = []
    for i in range(n):
        for q in range(nq):
            if rnd.random() < 0.5: x = iv(rnd.uniform(-1, 1)); X.append((i, q, min(x), max(x)))
    # floating-point proposal of V, w from the midpoint matrix, slightly perturbed
    Mf = np.diag(np.array(eP) + c[0])
    for (i, j, lo, hi) in W: Mf[i, j] -= lam[0] * lo
    Xf = np.zeros((n, nq))
    for (i, q, lo, hi) in X: Xf[i, q] = lo
    Mf -= lam2[0] * Xf @ np.diag([x[0] for x in d]) @ Xf.T
    w, V = np.linalg.eigh((Mf + Mf.T) / 2); V = V + nprng.normal(size=V.shape) * rnd.choice([0.0, 1e-12, 1e-6, 1e-3])
    code, out = run(n, nq, c, lam, lam2, eP, d, W, X, w, V)
    if code != 0: print('instance', inst, 'ver returned', code); continue
    tested += 1; rF, dF, eta = (Fr(float(x)) for x in out[:3]); lo_k = [Fr(float(x)) for x in out[3:3 + n]]
    Vq = [[Fr(float(V[i, j])) for j in range(n)] for i in range(n)]; wq = [Fr(float(x)) for x in w]
    G2 = sum((sum(Vq[k][i] * Vq[k][j] for k in range(n)) - (1 if i == j else 0)) ** 2 for i in range(n) for j in range(n))
    ok = dF * dF >= G2
    wm = max(abs(x) for x in wq); t = eta - dF * wm                      # need t >= sqrt(1+dF)*rF  <=>  t >= 0 and t^2 >= (1+dF) rF^2
    ok = ok and t >= 0 and t * t >= (1 + dF) * rF * rF
    for k in range(n):
        ok = ok and lo_k[k] <= min((wq[k] - eta) / (1 + dF), (wq[k] - eta) / (1 - dF))
    for how in (0, 1, 2, 2):                                              # matrices from the interval data
        cq, lq, l2q = pick(*c, how), pick(*lam, how), pick(*lam2, how)
        Mq = [[Fr(0)] * n for _ in range(n)]
        for i in range(n): Mq[i][i] = Fr(eP[i]) + cq
        done = {}
        for (i, j, lo, hi) in W:
            key = (min(i, j), max(i, j))
            if key not in done: done[key] = pick(lo, hi, how)
            Mq[i][j] -= lq * done[key]
        Xq = [[Fr(0)] * nq for _ in range(n)]
        for (i, q, lo, hi) in X: Xq[i][q] = pick(lo, hi, how)
        dq = [pick(*x, how) for x in d]
        for i in range(n):
            for j in range(n): Mq[i][j] -= l2q * sum(Xq[i][q] * dq[q] * Xq[j][q] for q in range(nq))
        R2 = sum((sum(Mq[i][k] * Vq[k][j] for k in range(n)) - Vq[i][j] * wq[j]) ** 2 for i in range(n) for j in range(n))
        ok = ok and rF * rF >= R2
        ev = mp.eigsy(mp.matrix([[mp.mpf(x.numerator) / x.denominator for x in row] for row in Mq]), eigvals_only=True); ev = sorted(ev)
        for k in range(n):
            s = ev[k] - mp.mpf(lo_k[k].numerator) / lo_k[k].denominator
            if s < 0: ok = False
            slack.append(float(s))
        mats += 1
    bad += not ok
    if not ok: print('instance', inst, 'FAILED', n, nq, wid)
print('instances run by ver: %d of %d; matrices drawn from the interval data: %d; failures: %d' % (tested, NI, mats, bad))
print('eigenvalue minus certified lower bound: smallest %.3e, median %.3e' % (min(slack), sorted(slack)[len(slack) // 2]))
print('VERDICT', 'ALL PASS' if bad == 0 and tested >= NI * 0.6 else 'FAILURES OR TOO FEW RUNS')
