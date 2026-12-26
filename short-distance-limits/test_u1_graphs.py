# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. U(1): finite-size covariance and graph sums.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

def _f5_b():
    import numpy as np
    # C(p,s) = L^-2 sum_{k!=0} |k|/(2 sqrt2) cosh(w(S/2-|s|))/sinh(wS/2), w=sqrt2|khat|
    def C(L,S,ss):
        k=2*np.pi*np.fft.fftfreq(L); kx,ky=np.meshgrid(k,k); kh=np.sqrt(4*np.sin(kx/2)**2+4*np.sin(ky/2)**2); w=np.sqrt(2)*kh
        out=[]
        for s in ss:
            s=abs(s); w1=np.where(w>0,w,1)
            f=kh/(2*np.sqrt(2))*(np.exp(-w1*s)+np.exp(-w1*(S-s)))/(-np.expm1(-w1*S)); f[0,0]=0
            out.append(np.fft.ifft2(f).real)
        return np.array(out)
    ref=C(1024,1024.,[0,1,3.5]); 
    for L in (8,16,32,64,128):
        c=C(L,float(L),[0,1,3.5]); h=min(L//2,L)//2
        d=np.abs(c[:, :h,:h]-ref[:, :h,:h]).max()
        print(L,"L^3 sup|C_tor-C_inf| (half box)",L**3*d,"first-order coefficient V*(3/12)(C(0)^2 diff)",L**3*.25*(c[0,0,0]**2-ref[0,0,0]**2))
    # decay
    for r in (4,8,16,32,64): print("r^3 C(r,0)",r**3*ref[0,r,0], end="; ")
    print()
    # bridgeless graph  sum_y C^4 and (C^2): differences
    def G(L,q):
        # s-integral by graded grid
        x,wt=np.polynomial.legendre.leggauss(24); edges=[0,.25,.5,1,2]; 
        while edges[-1]<L/2: edges.append(min(2*edges[-1],L/2))
        t=0
        for a,b in zip(edges[:-1],edges[1:]):
            c=C(L,float(L),(a+b)/2+(b-a)/2*x); t+=2*((b-a)/2*wt*(c**q).sum((1,2))).sum()
        return t
    for q in (2,4):
        g={L:G(L,q) for L in (8,16,32,64,128,256)}
        print("q",q,[(L,round(L**3*(g[L]-g[256]),5)) for L in (8,16,32,64)])
_f5_b()
