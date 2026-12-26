# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Quadratic U(1) theory on Wilson lattice, cubes of prime and other sizes.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np
n_=np.arange(-80,81)
th=lambda y:np.exp(-y*n_**2/2).sum()
def eig(N):
    return 4*np.sin(np.pi*np.arange(N)/N)**2
def logdet(a,b,c):
    A,B=np.meshgrid(eig(a),eig(b),indexing='ij'); s=(A+B)
    # product over time momenta: prod_k (s+4 sin^2) = (e^{cE}) (1-e^{-cE})^2, E=2 arsinh(sqrt(s)/2)
    E=2*np.arcsinh(np.sqrt(s)/2); m=s>1e-14
    return (c*E[m]+2*np.log1p(-np.exp(-c*E[m]))).sum()+2*np.log(c)
def logZ(a,b,c,bv):           # quadratic (Villain, zero charge) Wilson theory on a x b x c, all fluxes
    V=a*b*c
    f=sum(np.log(th(p)) for p in (a*b*c/(bv*a*a)*1.0,a*b*c/(bv*b*b),a*b*c/(bv*c*c)))
    return (V-1)/2*np.log(2*np.pi*bv)+.5*np.log(V)-.5*logdet(a,b,c)+f
# limit
S=9.033621692273604; k=2*np.pi*np.hypot(*np.meshgrid(np.arange(-30,31),np.arange(-30,31))).ravel(); k=k[k>0]
logO=S/(4*np.pi)-np.log1p(-np.exp(-k)).sum()
D=lambda x:7*logO+7*np.log(2*np.pi)+np.log(2)-7*np.log(x)+24*np.log(np.exp(-x*0)*1)*0
full=lambda x:.5*np.log(x/2/np.pi)+3*np.log(th(x))+logO
lim=lambda x:8*full(x)-full(2*x)
for x in (3.,7.9,25.):
    print("x",x,"limit",round(lim(x),6))
    for n in (3,4,5,7,8,11,13,16,17,23,29,31,32,37,64,97):
        d=8*logZ(n,n,n,n/x)-logZ(2*n,2*n,2*n,n/x)
        print("  n=%3d defect=%.6f  n^2*(diff)=%.4f"%(n,d,n*n*(d-lim(x))))
# box with unequal odd/prime sides: permutation-symmetric combination vs refined lattice (ratio 3:5:7)
def dd(a,b,c,bv): return 8*logZ(a,b,c,bv)-logZ(2*a,2*b,2*c,bv)
for s in (1,2,3,5,7,11): print("3:5:7 x",s,round(dd(3*s,5*s,7*s,s*1.0),6))
