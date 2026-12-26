# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Comb tree on small tori; inclusion-exclusion identity in exact arithmetic.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, itertools, math
from fractions import Fraction as Q
# T-T2 torus count: comb tree, dir-2 and dir-3 links with x>=1 each last in its own plaquette
def torus(n):
    n1,n2,n3=n; S=n1*n2*n3; tree=set(); free=[]
    for x,y,z in itertools.product(range(n1),range(n2),range(n3)):
        for m in range(3):
            t=(m==0 and x<n1-1) or (m==1 and x==0 and y<n2-1) or (m==2 and x==0 and y==0 and z<n3-1)
            (tree.add if t else free.append)(((x,y,z),m))
    assert len(tree)==S-1 and len(free)==2*S+1
    done=set(tree)|{f for f in free if not(f[1]>0 and f[0][0]>=1)}; used=set(); ok=True
    rest=sorted([f for f in free if f[1]>0 and f[0][0]>=1])
    for (p,m) in rest:
        x,y,z=p; q=(x-1,y,z); e=[0,0,0];e[m]=1; q2=tuple((q[j]+e[j])%n[j] for j in range(3))
        oth=[(q,0),(q2,0),(q,m)]; ok&=all(o in done for o in oth); used.add((q,m)); done.add((p,m))
    return ok and len(used)==len(rest), len(rest), 2*S-2*n2*n3
print('T2',[torus(n) for n in((2,2,2),(4,4,6),(6,4,8))])
# dim G: one-link integral scale
for name,d in(('U1',1),('SU2',3)):
    r=[]
    for g in(1e-2,1e-3):
        t=np.linspace(0,60*g,200001); w=np.exp(-t**2/(2*g*g))*(1/np.pi if d==1 else (2*np.sin(t/2))**2/(2*np.pi*4)*2); r.append(np.trapezoid(w,t))
    print(name,'exponent of g:',round(math.log(r[0]/r[1],10),4),'= dim G',d)
# D8 exact
r=5;M=3*r+3; rng=np.random.default_rng(0); g={}
def G(a,b):
    k=(min(a,r),min(b,r)); return g.setdefault(k,Q(int(rng.integers(-99,99)),7))
print('D8 one direction',sum(G(i,M-1-i) for i in range(M))-sum(G(i,M-2-i) for i in range(M-1))==G(r,r))
