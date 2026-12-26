# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. U(1): exact diagonalisation on the 2x2 torus.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

def _f5_c():
    import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, time
    # E = N_p-curl + harmonic windings. links: h(x,y) dir1, v(x,y) dir2; plaquette p=(x,y): h(x,y)+v(x+1,y)-h(x,y+1)-v(x,y)
    L=2; idx=lambda x,y:(x%L)+L*(y%L); P=np.zeros((4,8),int)
    for x in range(L):
        for y in range(L):
            p=idx(x,y); P[p,idx(x,y)]+=1; P[p,4+idx(x+1,y)]+=1; P[p,idx(x,y+1)]-=1; P[p,4+idx(x,y)]-=1
    # closed (div-free) integer fields = integer span of P rows (rank 3) and one loop in each direction
    w1=np.zeros(8,int); w1[idx(0,0)]=w1[idx(1,0)]=1; w2=np.zeros(8,int); w2[4+idx(0,0)]=w2[4+idx(0,1)]=1
    for lam in (4.,16.,):
        t0=time.time(); M=int(np.ceil(4.2*(2*lam)**.25))+1; r=np.arange(-M,M+1); n=len(r)
        res=[]
        for (a,b) in [(0,0),(1,0),(1,1),(2,0)]:
            # sectors (w1,w2)=(a,b) are conserved. heights phi_0..phi_2, phi_3=0
            g=np.array(np.meshgrid(r,r,r,indexing='ij')).reshape(3,-1)
            E=(P[:3].T@g)+(a*w1+b*w2)[:,None]; diag=.5*(E**2).sum(0)+2*lam*4
            S=sp.diags([np.ones(n-1)],[1],shape=(n,n)); I=sp.identity(n)
            k3=lambda A,B,Cc:sp.kron(sp.kron(A,B),Cc)
            hop=k3(S,I,I)+k3(I,S,I)+k3(I,I,S)+k3(S,S,S) # plaquette 3 = -(sum of the others)
            H=sp.diags(diag)-lam*(hop+hop.T)
            ev=np.sort(sla.eigsh(H.tocsr(),k=4,which='SA',return_eigenvectors=False,tol=1e-9)); res.append(ev)
        E0=res[0][0]; w=np.sqrt(8*lam); zp=.5*(2*w+np.sqrt(16*lam)); 
        F2=np.mean([0,w,w,np.sqrt(16*lam)])/(2*lam)   # <F_p^2> = L^-2 sum k^2/(2 w_k)= L^-2 sum w/(4 lam)
        F2=(2*w+np.sqrt(16*lam))/(4*lam)/4
        print("lam",lam,"M",M,"E0",E0,"harmonic",zp,"with first order",zp-lam*4*3*F2**2/12)
        print("  flux energies E(a,b)-E(0,0): (1,0),(1,1),(2,0):",[round(x[0]-E0,5) for x in res[1:]],"free formula .5,1,2;  first oscillator gap",res[0][1]-E0,"free",w, round(time.time()-t0,1),"s")
_f5_c()
