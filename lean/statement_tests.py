# NUMERICAL (floating point, seeded random instances; one author, not checked).  Python
# transcriptions of the Lean statements YM3.factB, top_ratio_le (file 1), free_end_defect_nonneg
# (file 3), rest_le_y, free_end_step (file 6), centre_item1_log, centre_item2_core (file 8),
# lemmaA (file 11), moment_chord_above, moment_three_point (file 12), defect_le_y (file 13),
# each tested on random data.  A violation would show that a statement, as transcribed here from
# the Lean text, is false.  No violation proves nothing; the proofs are the Lean files.
import math, random
random.seed(20261223)
log, exp, sqrt = math.log, math.exp, math.sqrt
TOL = 1e-11

def family(n):
    # non-negative family, member 0 the largest; random overall scale (no normalisation)
    top = 10 ** random.uniform(-2, 2)
    eps = 10 ** random.uniform(-3, 0)
    return [top] + [top * eps * random.random() for _ in range(n - 1)]

def weights(n):
    return [0.1 + random.random()] + [3 * random.random() * (random.random() < 0.8) for _ in range(n - 1)]

def ypur(d):
    e = exp(d) - 1
    return e / (1 + sqrt(max(1 - e * e, 0.0)))

S = lambda x, p=1: sum(v ** p for v in x)
W = lambda w, t, p=1: sum(a * b ** p for a, b in zip(w, t))
count = {}
def record(name, valid, bad):
    c = count.setdefault(name, [0, 0]); c[0] += valid; c[1] += bad

N = 40000
for _ in range(N):
    n = random.choice([2, 2, 3, 4, 6])
    x = family(n); S1, S2, S4 = S(x), S(x, 2), S(x, 4)
    d = 2 * log(S1) - log(S2); d2 = 2 * log(S2) - log(S4)
    record("factB", 1, (1 - exp(-d2)) > 0.5 * (exp(d) - 1) ** 2 + TOL)
    record("top_ratio_le", n - 1, sum(x[j] > x[0] * (exp(d) - 1) * (1 + 1e-9) + TOL * x[0] for j in range(1, n)))
    if exp(d) < 2:
        y = ypur(d)
        record("rest_le_y", 1, S1 - x[0] > x[0] * y * (1 + 1e-7) + TOL * x[0])
        record("defect_le_y", 1, d2 > 2 * log(1 + y * y) * (1 + 1e-7) + TOL)
    w = weights(n); t = x
    c = log(W(w, t)) + 0.5 * log(S(t, 2)) - log(W(w, t, 2))
    record("free_end_defect_nonneg", 1, c < -TOL)
    q = d2
    if exp(q) < 2:
        dl = ypur(q)
        if exp(c) * sqrt(dl) < 1:
            lhs = log(W(w, t, 2)) + 0.5 * log(S(t, 4)) - log(W(w, t, 4))
            rhs = log(1 + sqrt(dl) * (exp(c) - 1) / (1 - exp(c) * sqrt(dl))) + 0.5 * log(1 + dl * dl)
            record("free_end_step", 1, lhs > rhs * (1 + 1e-7) + TOL)
    # lemmaA: two families, naturals a, k
    mu = family(n); nu = family(random.choice([2, 3, 5])); a = random.randint(0, 5); k = random.randint(0, 5)
    lhs = a * (2 * log(S(mu, a + k)) - log(S(nu, a + k)))
    rhs = (a + k) * ((2 * log(S(mu, a)) - log(S(nu, a))) + (2 * log(S(nu, a)) - log(S(nu, a + a))))
    record("lemmaA", 1, lhs > rhs + 1e-9 * (1 + abs(rhs)))
    # chord rules for g(n) = log sum w mu^n
    g = lambda m: log(W(w, mu, m)); a0 = random.randint(0, 4); n1 = random.randint(0, 4); n2 = random.randint(0, 4)
    record("moment_chord_above", 1, (n1 + n2) * g(a0 + n1) > n2 * g(a0) + n1 * g(a0 + n1 + n2) + 1e-9)
    record("moment_three_point", 1, n2 * (g(a0 + n1) - g(a0)) > n1 * (g(a0 + n1 + n2) - g(a0 + n1)) + 1e-9)
    # centre-averaged lemma, items 1 and 2
    Y0, Y1 = 0.01 + 2 * random.random(), 0.01 + 2 * random.random()
    Y0p, Y1p = Y0 * Y0 * random.uniform(-0.2, 1), Y1 * Y1 * random.uniform(-0.2, 1)
    if Y0p + Y1p > 0:
        rho = (Y0 - Y1) / (Y0 + Y1)
        record("centre_item1_log", 1, -log(1 + rho * rho) > 2 * log((Y0 + Y1) / 2) - log((Y0p + Y1p) / 2) + TOL)
    Ap, Am = 4 * random.random(), 4 * random.random()
    P0, P1 = random.uniform(-1, 1), random.uniform(-1, 1)
    P0p, P1p = random.uniform(-1, 2), random.uniform(-1, 2)
    if P0 ** 2 * (1 - P0p) <= (1 - P0) ** 2 / 2 and P1 ** 2 * (1 - P1p) <= (1 - P1) ** 2 / 2:
        J = Ap * P0 + Am * P1
        record("centre_item2_core", 1, J * J - (Ap + Am - J) ** 2 > 2 * ((Ap * P0) ** 2 * P0p + (Am * P1) ** 2 * P1p) + 1e-9)

print("instances drawn:", N)
for name in sorted(count):
    print("%-24s tested %6d   violations %d" % (name, count[name][0], count[name][1]))
print("total violations:", sum(v[1] for v in count.values()))
