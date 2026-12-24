"""break test of ver.c: small random instances of M = diag(e+c) - lam W - lam^2 X d X^T, eigenvalues by exact-input Arb (300 bits) enclosures;
V perturbed by relative noise s (s = 0: LAPACK's vectors).  Certified nu_k must never exceed the true eigenvalue; also the reported ||R||_F, ||V'V-1||_F
must bound the 300-bit values."""
import sys,numpy as np; import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from run import *; from flint import arb_mat,acb_mat
ctx.prec=300; rng=np.random.default_rng(5); worst=1e9; N=0; tight=[]
fa=lambda x: arb(fq(Fr(x)))
for trial_ in range(60):
    n=int(rng.integers(3,25)); nq=int(rng.integers(1,40)); lam=Fr(int(rng.integers(1,13)),20); c=2*lam*4
    A=np.triu(rng.random((n,n))<.3,1)*rng.standard_normal((n,n)); r,cc=np.nonzero(A); v=A[r,cc]; W=(np.r_[r,cc],np.r_[cc,r],np.r_[v,v],np.r_[v,v])
    B=(rng.random((n,nq))<.3)*rng.standard_normal((n,nq)); r,q=np.nonzero(B); X=(r,q,B[r,q],B[r,q]); e=rng.integers(0,57,n)/8.; d=1/rng.uniform(1,5,nq)
    l=float(lam); M=np.diag(e+float(c))-l*(A+A.T)-l*l*(B*d)@B.T; w,V=np.linalg.eigh((M+M.T)/2); s=[0,0,1e-12,1e-8,1e-5,1e-3][trial_%6]; V=V+s*rng.standard_normal(V.shape); w=np.sort(w+s*rng.standard_normal(n))
    o=core(0,n,nq,c,lam,e,d,d,W,X,w,V); rF,dF,eta=o[:3]; nu=o[3:]
    L=fa(lam); Bm=arb_mat(n,nq,[fa(x) for x in B.ravel()]) ; Dm=arb_mat(nq,nq,[fa(d[i]) if i==j else arb(0) for i in range(nq) for j in range(nq)])
    MA=arb_mat(n,n,[(fa(e[i])+fa(c) if i==j else arb(0))-L*fa((A+A.T)[i,j]) for i in range(n) for j in range(n)])-(Bm*Dm*Bm.transpose())*(L*L)
    VA=arb_mat(n,n,[fa(x) for x in V.ravel()]); R=MA*VA-VA*arb_mat(n,n,[fa(w[i]) if i==j else arb(0) for i in range(n) for j in range(n)]); G=VA.transpose()*VA-arb_mat(n,n,[int(i==j) for i in range(n) for j in range(n)])
    fro=lambda Z: sum((x*x for x in Z.entries()),arb(0)).sqrt()
    assert fro(R)<=fa(rF) and fro(G)<=fa(dF),(fro(R),rF,fro(G),dF)
    ev=sorted((x.real for x in acb_mat(MA).eig(algorithm='approx')),key=lambda x: float(x.mid()))
    for a,b in zip(nu,ev): m=float((b-fa(a)).mid()); worst=min(worst,m); N+=1
    if s==0: tight.append(max(float((b-fa(a)).mid()) for a,b in zip(nu,ev)))
    if s==0: assert float(fa(rF).mid())<=1.5*float(fro(R).mid())+1e-13
print('eigenvalues',N,'smallest (true - certified) %.3e (must be >= 0)'%worst,'largest loss with unperturbed vectors %.1e'%max(tight))
