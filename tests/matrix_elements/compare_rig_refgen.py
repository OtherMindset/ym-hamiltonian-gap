"""H2's rigorous program rig.cpp: neighbour routine against the reference, exact rationals, random states."""
import subprocess, sys, random, numpy as np
from fractions import Fraction as Fr
import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path += [os.path.join(HERE, '..', '..', 'src', 'lib'), os.path.join(HERE, '..', '..', 'src', 'matrix_elements')]
import refgen
from snlib import Graph; from graphs import Cyl
rng = random.Random(4)
for name in sys.argv[1:]:
    kind, tw = name.split('_'); tw = int(tw)
    if kind[0] == 't': a, b = int(kind[1]), int(kind[2]); g = refgen.lattice(a, 1, b, 1); m = [{'H': 2 * (x * b + y), 'V': 2 * (x * b + y) + 1, 'K': 2 * a * b + x * b + y}[t] for t, x, y in g.names]; ne = 3 * a * b
    elif kind[:2] == 'ff': a, b = 2 ** int(kind[2]), 2 ** int(kind[3]); g = refgen.lattice(a, 0, b, 0); G = Graph(a, b); m = [G.virt[n[1:]] if n[0] == 'K' else G.link_edge[n] for n in g.names]; ne = G.ne
    else: a, b = 2 ** int(kind[2]), 2 ** int(kind[3]); g = refgen.lattice(a, 1, b, 0); G = Cyl(a, b); m = [G.idx[n] for n in g.names]; ne = G.ne
    assert g.sign_set() is not None; st = []
    for _ in range(200):                      # neutral states by random walks
        J = (0,) * g.ne
        for _ in range(rng.randrange(1, 4 * g.nf)):
            o = [K for K in g.apply(rng.randrange(g.nf), J) if max(K) <= 6]; J = rng.choice(sorted(o)) if o else J
        st.append(J)
    st = sorted(set(st)); L = []
    for J in st:
        v = [0] * ne; [v.__setitem__(i, j) for i, j in zip(m, J)]; L.append(v)
    out = subprocess.run([os.environ.get('NB_H2', './nb_h2'), os.environ.get('GRAPHS', os.path.join(HERE, '..', '..', 'certificates', 'graphs')) + '/' + name + '.txt'], input='%d\n' % len(L) + '\n'.join(' '.join(map(str, v)) for v in L), capture_output=True, text=True); assert out.returncode == 0, out.stderr
    got = {}
    for l in out.stdout.split('\n'):
        if l: t = list(map(int, l.split())); k = (t[0], tuple(t[4 + i] for i in m)); assert k not in got and g.energy8(k[1]) == t[-1]; got[k] = (t[1], Fr(t[2], t[3]))
    exp = {}
    for i, J in enumerate(st):
        for p in range(g.nf):
            for K, (s, q) in g.apply(p, J, corner_only=True).items(): exp[i, K] = (-s if tw and g.plaq[p] == (0, 0) else s, q)
    assert got == exp; print('H2 rig.cpp', name, ':', len(st), 'random states, largest label', max(map(max, st)), ',', len(exp), 'entries identical as signed rationals', flush=True)
