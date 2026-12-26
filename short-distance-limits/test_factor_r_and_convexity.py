# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Refinement by the factors 2, 3, 5; convexity in the sides.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, itertools, math
def f2_tests():
    rng=np.random.default_rng(7)
    # --- Test 1: G3 for factor r
    def curl(p): # centred: d_mu = 2i sin(k/2)
        return np.array([[0*p[0],-p[2],p[1]],[p[2],0*p[0],-p[0]],[-p[1],p[0],0*p[0]]])
    A0=rng.normal(size=(3,3)); M0=np.eye(3)+0.25*(A0+A0.T)/2
    A1=rng.normal(size=(3,3)); M1=0.08*(A1+A1.T)/2
    print('eig M0',np.linalg.eigvalsh(M0))
    def G(k):  # k shape (3,m)
        s=2*np.sin(k/2)
        m=k.shape[1]
        C=np.zeros((m,3,3)); C[:,0,1]=-s[2];C[:,0,2]=s[1];C[:,1,0]=s[2];C[:,1,2]=-s[0];C[:,2,0]=-s[1];C[:,2,1]=s[0]
        # even, periodic in centred convention: diagonal modulations only
        M=M0[None]+0*k[0][:,None,None]
        if CONST==0:
            M=np.eye(3)[None]*(1+0.2*np.cos(k[0])+0.1*np.cos(k[1]))[:,None,None]+np.diag([0.,0.3,0.6])[None]
        h=np.einsum('mji,mjk,mkl->mil',C,M,C)
        h=h+np.einsum('im,jm->mij',s,s)
        return np.linalg.inv(h)
    def D(th,n):
        r=np.arange(n)
        R=np.array(np.meshgrid(r,r,r,indexing='ij')).reshape(3,-1)
        # representatives centred
        R=((R+n//2)%n)-n//2
        k=(th[:,None]+2*np.pi*R)/n
        f=np.sin(th/2)[:,None]/np.sin(k/2)
        return np.einsum('im,jm,mij->ij',f,f,G(k))/n**4
    CONST=0
    M00=np.diag([1.3,1.6,1.9])
    def s_mu(r):
        out=[]
        for mu in range(3):
            o=[i for i in range(3) if i!=mu]; tot=0;K=2000
            for t in (np.arange(K)+.5)*2*np.pi/K:
                w=np.zeros(3); w[o[0]]=math.cos(t); w[o[1]]=math.sin(t)
                C=np.array([[0,-w[2],w[1]],[w[2],0,-w[0]],[-w[1],w[0],0]])
                tot+=np.linalg.inv(C.T@M00@C+np.outer(w,w))[mu,mu]*2*np.pi/K
            out.append(tot*math.log(r)/(4*np.pi**2))
        return np.array(out)
    for r in (2,3,5):
        s=s_mu(r); print('r',r,'s_mu',s)
        for th in ([.7,-1.1,2.],[np.pi,np.pi,np.pi],[1e-3,2e-3,-1e-3]):
            th=np.array(th); row=[]
            v=2*np.sin(th/2); v/=np.linalg.norm(v); P=np.eye(3)-np.outer(v,v)
            for n in (4,8,16):
                if r*n>80: continue
                E=P@(D(th,r*n)-D(th,n)-np.diag(s))@P
                row.append(n*np.abs(np.linalg.eigvalsh((E+E.T)/2)).max())
            print('  theta',np.round(th,3),'n*|rem|',np.round(row,4))
    # --- Test 2: convexity in the spatial side, exact, U(1), L2=1: rotor chain x flux sum
    for lam,T in ((0.5,0.7),(1.0,0.5),(0.1,2.0)):
        M=2; q=2*M+1; n=np.arange(-M,M+1); up=np.diag(np.ones(q-1),1)
        vals=[]
        for L in range(1,6):
            dim=q**L
            H=np.zeros((dim,dim))
            def op(o,x): return np.kron(np.kron(np.eye(q**x),o),np.eye(q**(L-1-x)))
            for x in range(L): H+=op(np.diag(n**2/2.),x)
            if L>1:
                for x in range(L):
                    y=(x+1)%L
                    X=op(up,x)@op(up.T,y); H+=lam*(2*np.eye(dim)-X-X.T)
            ev=np.linalg.eigvalsh(H)
            m=np.arange(-60,61); vals.append(np.log(np.exp(-T*ev).sum())+np.log(np.exp(-T*m**2*L/2).sum()))
        print('lam,T',lam,T,'logZ L=1..5',np.round(vals,6),'second differences',np.round(np.diff(vals,2),7))
    # --- Test 3: free theory, defect along all L (primes, odd), and generic real scaling
    def F(lam,L1,L2,T):
        k1=2*np.sin(np.pi*np.arange(L1)/L1); k2=2*np.sin(np.pi*np.arange(L2)/L2)
        w=np.sqrt(2*lam*(k1[:,None]**2+k2[None]**2)).ravel(); w=w[w>1e-9]
        f=-(T*w/2+np.log1p(-np.exp(-T*w))).sum()
        m=np.arange(-80,81)
        return f+np.log(np.exp(-T*m**2*L1/L2/2).sum())+np.log(np.exp(-T*m**2*L2/L1/2).sum())+np.log(np.exp(-T*lam*(2*np.pi*m)**2/(L1*L2)).sum())
    lx,ly,T=1.0,1.0,1.0
    ref=None
    for L in (8,9,16,18,27,32,37,64,81,97,127,128,243,256,509,512,1021,1024):
        lam=(L/lx)**2
        d=8*F(lam,L,L,T)-F(lam,2*L,2*L,2*T)
        print('L',L,'defect',round(d,7),'L^2*(d-d1024)'); 
f2_tests()
