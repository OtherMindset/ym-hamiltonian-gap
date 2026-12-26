# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. One limit function for real couplings in the quadratic theory.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, math
from fractions import Fraction as Fr
def f2_tests2():
    def F(lam,L1,L2,T):
        k1=2*np.sin(np.pi*np.arange(L1)/L1); k2=2*np.sin(np.pi*np.arange(L2)/L2)
        w=np.sqrt(2*lam*(k1[:,None]**2+k2[None]**2)).ravel(); w=w[w>1e-9]
        f=-(T*w/2+np.log1p(-np.exp(-T*w))).sum()
        m=np.arange(-80,81)
        return f+np.log(np.exp(-T*m**2*L1/L2/2).sum())+np.log(np.exp(-T*m**2*L2/L1/2).sum())+np.log(np.exp(-T*lam*(2*np.pi*m)**2/(L1*L2)).sum())
    # anchored: Phi = F(box) - vol*lam*F(L,L,1)/L^2, L nearest integer to sqrt(lam)
    def Phi(lam,l1,l2,T):
        s=math.sqrt(lam); L=round(s); L1=round(l1*s); L2=round(l2*s)
        return F(lam,L1,L2,T)-(L1*L2*T)*F(lam,L,L,1.0)/L**2
    print('one limit: rows = sqrt(lambda), columns = boxes')
    boxes=[(0.5,1.3,0.7),(2**.5,1/3,1.9),(1.7,1.7,0.31)]
    for s in (10.3,23.7,50.0,111.1,257.77,600.1,1200.9):
        print(s,[round(Phi(s*s,*b),5) for b in boxes])
    # exchange (diagnostic only, not claimed)
    # stability: lambda vs lambda(1+delta) at the same numbers of sites and T, two tori, common constant
    for s in (40,160):
        for de in (1e-1,1e-2,1e-3):
            l=s*s; A=[(s,s,1.0),(2*s,s//2,1.5),(s//2,s//2,2.0)]
            d=[F(l,*b)-F(l*(1+de),*b) for b in A]; v=[b[0]*b[1]*b[2] for b in A]
            print('s',s,'delta',de,'(differences after removing const*sites)/delta',[round((d[i]-d[0]*v[i]/v[0])/de,4) for i in (1,2)])
    # exponents of the first step with block r N_1 <= N_1^{1.01}, and of the stability lemma
    n1=Fr(1,20000); eps=n1/20; n=eps/20000; x=Fr(101,100)
    print('first step', float(2000*n1*x+Fr(1,5)),'<0.5;  eta_1',float(Fr(1,2)-702*n1*x),'>0.46; S(c) first step 4 n1 x=',float(4*n1*x),'<0.2')
    print('stability: n1-3eps-3n=',float(n1-3*eps-3*n),'> n1/2=',float(n1/2), '; g_0 term 1/2-3eps-3n>n1/2', Fr(1,2)-3*eps-3*n>n1/2)
f2_tests2()
