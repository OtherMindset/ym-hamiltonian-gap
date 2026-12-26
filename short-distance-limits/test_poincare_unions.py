# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Test of the Poincare lemma on unions of cells.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, itertools
# K3 round 15. Test of Lemma P: Y an arbitrary union of closed cells of side N; X = 0 on all coarse edges of Y.
def test(cells,N):
    sites=set(); links=set(); plaq=set()
    e=np.eye(3,dtype=int)
    for c in cells:
        o=np.array(c)*N
        for x in itertools.product(range(N+1),repeat=3):
            s=tuple(int(t) for t in o+x); sites.add(s)
            for m in range(3):
                if x[m]<N: links.add((s,m))
            for m,n in ((0,1),(0,2),(1,2)):
                if x[m]<N and x[n]<N: plaq.add((s,m,n))
    on=lambda s: sum(v%N==0 for v in s)>=2
    free=[l for l in links if sum(l[0][k]%N==0 for k in range(3) if k!=l[1])<2]
    idx={l:i for i,l in enumerate(sorted(free))}
    P=sorted(plaq); C=np.zeros((len(P),len(idx)))
    for r,(s,m,n) in enumerate(P):
        sm=tuple(int(t) for t in np.array(s)+e[m]); sn=tuple(int(t) for t in np.array(s)+e[n])
        for l,v in (((s,m),1),((sm,n),1),((sn,m),-1),((s,n),-1)):
            if l in idx: C[r,idx[l]]+=v
    w=np.linalg.eigvalsh(C.T@C); tol=1e-9
    ker=int((w<tol).sum()); gauge=sum(1 for s in sites if not on(s))
    return ker,gauge,w[w>=tol].min()*N*N
shapes={'one cell':[(0,0,0)],
 'annulus (8 cells)':[(i,j,0) for i in range(3) for j in range(3) if (i,j)!=(1,1)],
 'two cells, common edge':[(0,0,0),(1,1,0)],'two cells, common vertex':[(0,0,0),(1,1,1)],
 'staircase':[(0,0,0),(1,0,0),(0,1,0),(0,0,1)],
 'shell (3^3 minus centre)':[c for c in itertools.product(range(3),repeat=3) if c!=(1,1,1)]}
for name,cells in shapes.items():
    for N in ((2,3,4,5) if len(cells)<8 else (2,3,4) if len(cells)==8 else (2,3)):
        k,g,l=test(cells,N); print(f'{name:28s} N={N} dim ker={k} gauge={g}  N^2*lambda_min={l:.3f}',flush=True)
