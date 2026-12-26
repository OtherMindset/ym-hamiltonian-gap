# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. U(1): partition function of the cosine Hamiltonian on the 2x2 torus against the formula (about 5 minutes).
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

def _f5_e():
    import numpy as np, scipy.linalg as sl
    # L=2, dense: three heights, cut M; Tr over all flux sectors at beta T; compare to theta^2 * sum_m * prod 1/(2 sinh) 
    def Ztrue(lam,Ts,M):
        L=2; idx=lambda x,y:(x%L)+L*(y%L); P=np.zeros((4,8),int)
        for x in range(L):
            for y in range(L):
                p=idx(x,y); P[p,idx(x,y)]+=1; P[p,4+idx(x+1,y)]+=1; P[p,idx(x,y+1)]-=1; P[p,4+idx(x,y)]-=1
        w1=np.zeros(8,int); w1[[0,1]]=1; w2=np.zeros(8,int); w2[[4,6]]=1
        r=np.arange(-M,M+1); n=len(r); S=np.diag(np.ones(n-1),1); I=np.eye(n)
        k=lambda A,B,C:np.kron(np.kron(A,B),C); hop=k(S,I,I)+k(I,S,I)+k(I,I,S)+k(S,S,S); hop=hop+hop.T
        g=np.array(np.meshgrid(r,r,r,indexing='ij')).reshape(3,-1); out=np.zeros(len(Ts)); v=None
        A=5
        for a in range(0,A):
            for b in range(0,a+1):
                mult=(1 if a==0 else 2)*(1 if b==0 else 2)*(1 if a==b else 2)
                if .5*(a*a+b*b)*min(Ts)>16: continue
                E=(P[:3].T@g)+(a*w1+b*w2)[:,None]
                H=np.diag(.5*(E**2).sum(0)+8*lam)-lam*hop
                ev,U=sl.eigh(H)
                if a==b==0: E0=ev[0]; v=(2-(U[:,0]@hop@U[:,0])/4)
                out+=mult*np.array([np.exp(-T*(ev-E0)).sum() for T in Ts])
        return E0,out,v
    Ts=[1.,2.]
    for lam,M in ((1.,6),(4.,7),(9.,8)):
        E0,Z,v=Ztrue(lam,Ts,M); w=np.sqrt(8*lam); ws=[w,w,np.sqrt(2)*w]
        th=lambda T:sum(np.exp(-T*n*n/2) for n in range(-40,41))
        mag=lambda T:sum(np.exp(-lam*T*4*(2-2*np.cos(2*np.pi*m/4))) for m in (-1,0,1))
        free=[th(T)**2*mag(T)*np.prod([1/(1-np.exp(-T*x)) for x in ws]) for T in Ts]
        print("lam",lam,"<v>",round(v,5),"log Z(T)+T E0, true minus formula:",[round(float(np.log(a/b)),6) for a,b in zip(Z,free)], "log free",[round(float(np.log(b)),4) for b in free])
_f5_e()
