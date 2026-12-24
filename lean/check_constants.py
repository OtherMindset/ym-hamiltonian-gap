# EXACT RATIONAL CHECK (one author, not checked) of every rational side condition used by the
# Lean theorems YM3.Gmap_le_quadratic (three directions, threshold 1/25), YM3.G2map_le_quadratic
# (strip, threshold 1/8) and YM3.Gmap_le_sharp (three directions, threshold 11/200); then a
# FLOATING-POINT ILLUSTRATION (30 digits, no error bounds, used by no proof) of how far each
# proved constant is from the true value.
# f(d) = -log(1 - (exp d - 1)^2/2);  G(e) = 4f(e) + 2f(a2) + f(a3), a2 = 2e + f(e),
# a3 = 4e + 2f(e) + f(a2);  G2(e) = 2f(e) + f(2e + f(e)).
from fractions import Fraction as Fr
import mpmath as mp

def crude(d1, c):
    # hypotheses of YM3.fpur_quad: d1 < 1, c > 0, 1 + c d1^2 <= 2 c (1 - d1)^2
    return d1 < 1 and c > 0 and 1 + c * d1**2 <= 2 * c * (1 - d1)**2

def sharp(d1, c):
    # hypotheses of YM3.fpur_quad2: d1 < 2, c > 0, W c <= 4 and
    # 0 <= (W c - 2) - d1^2 (2 c - W c^2 / 2) - c^2 d1^4, with W = (2 - d1)^2
    W = (2 - d1)**2
    return (d1 < 2 and c > 0 and W * c <= 4
            and 0 <= (W * c - 2) - d1**2 * (2 * c - W * c**2 / 2) - c**2 * d1**4)

def three(name, cond, e0, c1, a2, d2, c2, k2, a3, d3, c3, k3, C):
    ok = [cond(e0, c1),                 # f(e) <= c1 e^2 on [0, e0]
          2 + c1 * e0 <= a2,            # a2(e) <= a2 * e
          a2 * e0 <= d2,                # a2(e) <= d2
          cond(d2, c2),                 # f <= c2 d^2 on [0, d2]
          c2 * a2**2 <= k2,             # f(a2(e)) <= k2 e^2
          4 + 2 * c1 * e0 + k2 * e0 <= a3,
          a3 * e0 <= d3,
          cond(d3, c3),
          c3 * a3**2 <= k3,
          4 * c1 + 2 * k2 + k3 <= C]
    print(name, "side conditions:", ok, "all:", all(ok))
    print(name, "4 c1 + 2 k2 + k3 =", 4 * c1 + 2 * k2 + k3, "<= C =", C, "; C * e0 =", C * e0)

three("file 4, Gmap_le_quadratic", crude, Fr(1, 25), Fr(11, 20), Fr(1011, 500), Fr(81, 1000),
      Fr(3, 5), Fr(123, 50), Fr(2589, 625), Fr(83, 500), Fr(3, 4), Fr(1287, 100), Fr(20))
three("file 14, Gmap_le_sharp", sharp, Fr(11, 200), Fr(52911, 100000), Fr(1014551, 500000),
      Fr(11161, 100000), Fr(56283, 100000), Fr(57933, 25000), Fr(837131, 200000),
      Fr(11511, 50000), Fr(64973, 100000), Fr(113831, 10000), Fr(907, 50))

# strip: G2(e) <= 6 e^2 on [0, 1/8]
e0, c1, a2, d2, c2, k2, C = Fr(1, 8), Fr(2, 3), Fr(25, 12), Fr(27, 100), Fr(51, 50), Fr(9, 2), Fr(6)
ok = [crude(e0, c1), 2 + c1 * e0 <= a2, a2 * e0 <= d2, crude(d2, c2), c2 * a2**2 <= k2,
      2 * c1 + k2 <= C]
print("file 10, G2map_le_quadratic side conditions:", ok, "all:", all(ok))
print("file 10, 2 c1 + k2 =", 2 * c1 + k2, "<= C =", C, "; C * e0 =", C * e0)

# rates used by the dyadic theorems
print("20 * (1/25) =", Fr(20) * Fr(1, 25), "; 6 * (1/8) =", Fr(6) * Fr(1, 8),
      "; (907/50) * (11/200) =", Fr(907, 50) * Fr(11, 200))

# floating point, 30 digits: true values (not used by any Lean proof)
mp.mp.dps = 30
f = lambda d: -mp.log(1 - (mp.exp(d) - 1)**2 / 2)
def G(e):
    a2 = 2 * e + f(e); a3 = 4 * e + 2 * f(e) + f(a2)
    return 4 * f(e) + 2 * f(a2) + f(a3)
G2 = lambda e: 2 * f(e) + f(2 * e + f(e))
for e in ("0.04", "0.055", "0.0554"):
    x = mp.mpf(e); print("G(%s)/%s^2 = %s" % (e, e, mp.nstr(G(x) / x**2, 8)))
x = mp.mpf(1) / 8; print("G2(1/8)/(1/8)^2 = %s" % mp.nstr(G2(x) / x**2, 8))
grid = [mp.mpf(k) / 2000 for k in range(1, 111)]
r = [G(e) / e**2 for e in grid]
print("G(e)/e^2 increasing on the grid k/2000, k = 1..110:", all(r[i] < r[i + 1] for i in range(len(r) - 1)))
def bisect(h, a, b):
    # h(a) < 0 < h(b); 90 halvings
    for _ in range(90):
        m = (a + b) / 2
        if h(m) < 0: a = m
        else: b = m
    return a
print("fixed point of G:  %s" % mp.nstr(bisect(lambda e: G(e) - e, mp.mpf("0.05"), mp.mpf("0.06")), 8))
print("fixed point of G2: %s" % mp.nstr(bisect(lambda e: G2(e) - e, mp.mpf("0.15"), mp.mpf("0.25")), 8))
