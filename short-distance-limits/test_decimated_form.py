# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Lower constant of the decimated quadratic form.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, itertools
# Decimated (straight-line holonomy) quadratic forms: lower constant ~ 1/log m, and decay in coarse units.
def Hdec(theta,m):
    D=np.zeros((3,3),complex); d0=1-np.exp(1j*theta)
    rr=range(m)
    K=np.array(list(itertools.product(rr,rr,rr)))
    k=(theta+2*np.pi*K)/m
    d=1-np.exp(1j*k)                      # (n,3)
    lam=(np.abs(d)**2).sum(1)
    # line sums  T_i = sum_{s<m} e^{i s k_i} = d_i(theta)/d_i(k)
    T=np.where(np.abs(d)>1e-12,(1-np.exp(1j*theta))/np.where(np.abs(d)>1e-12,d,1),m)
    # Gaussian covariance of the line sums at coarse sites, gauge = Feynman : (1/m^3) sum_k T T^* /lam ; coupling scaled g'^2=m g^2 -> divide by m
    D=np.diag(((np.abs(T)**2)/lam[:,None]).sum(0)/m**3/m).astype(complex)
    # gauge covariance: T_i(k) d_i(k) = d_i(theta), so Feynman gauge differs by coarse gradients only
    Di=np.linalg.inv(D); s=d0.conj()@Di@d0
    return Di-np.outer(Di@d0,d0.conj()@Di)/s, (np.abs(d0)**2).sum()
rng=np.random.default_rng(0)
for m in (2,4,8,16,32):
    lo=1e9;hi=0
    for _ in range(12 if m==32 else 40):
        th=rng.uniform(-np.pi,np.pi,3)
        H,l=Hdec(th,m); ev=np.sort(np.linalg.eigvalsh((H+H.conj().T)/2))
        lo=min(lo,ev[1]/l); hi=max(hi,ev[2]/l)
    print(m,'H/lam in',round(lo,4),round(hi,4),' lo*log2(2m)=',round(lo*np.log2(2*m),3))
# decay in coarse units
n=16
for m in (2,4,8):
    ks=2*np.pi*np.arange(n)/n
    HH=np.zeros((n,n,n,3,3),complex)
    for i,j,l in itertools.product(range(n),repeat=3):
        if i==j==l==0: continue
        HH[i,j,l],_=Hdec(np.array([ks[i],ks[j],ks[l]])+1e-9,m)
    G=np.fft.ifftn(HH,axes=(0,1,2))
    ax=[np.abs(G[x,0,0]).max() for x in range(n//2+1)]
    print(m,'kernel along an axis',['%.1e'%v for v in ax])
