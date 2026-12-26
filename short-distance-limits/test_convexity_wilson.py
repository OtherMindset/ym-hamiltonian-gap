# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Convexity in an integer side: quadratic U(1) theory and a finite non-abelian group.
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
import numpy as np, itertools
# (1) quadratic U(1) theory, all fluxes: second differences in one side, odd sides included
mn=1e9
for x in (0.5,3.,8.,25.):
    for (b_,c_) in ((3,3),(5,4),(7,9),(16,16)):
        bv=max(b_,c_)/x
        f=[logZ(n,b_,c_,bv) for n in range(2,40)]
        mn=min(mn,np.diff(f,2).min())
print("quadratic U(1): smallest second difference",mn)
# (2) exact, non-gaussian: gauge group S3 with a class weight having positive character coefficients, torus n x 2 x 1-type slices
# use Z_N clock weights exp(b(2cos-2)) (N=6) and the group S3 (non-abelian) on slices 2 x 2 is 8 links: S3^8 too big; use 1 x 2 slice (4 links)
G=list(itertools.permutations(range(3))); idx={g:i for i,g in enumerate(G)}
mul=np.array([[idx[tuple(g[h[k]] for k in range(3))] for h in G] for g in G]); inv=np.array([idx[tuple(np.argsort(g))] for g in G])
tr2=np.array([sum(g[k]==k for k in range(3))-1 for g in G])     # character of the 2-dim irrep
def slice_T(b):
    L1,L2=1,2; sites=[(0,y) for y in range(2)]
    links=[('x',0),('x',1),('y',0),('y',1)]
    conf=np.array(list(itertools.product(range(6),repeat=4)))
    M=lambda a,b_:mul[a,b_]
    # plaquette at y: Ux(y) Uy(y) [x+1=x] Ux(y+1)^-1 Uy(y)^-1
    en=np.zeros(len(conf))
    for y in range(2):
        a=conf[:,y];u=conf[:,2+y];c=conf[:,(y+1)%2]
        h=M(M(M(a,u),inv[c]),inv[u]); en+=2-tr2[h]
    w=np.exp(-b*en/2)
    k=np.exp(-b*(2-tr2[mul[inv][:,:]]))     # k[g,h]=weight(g^-1 h)
    K=np.ones((len(conf),len(conf)))
    for l in range(4): K*=k[np.ix_(conf[:,l],conf[:,l])]
    # gauge projection: average over g(site)
    P=np.zeros_like(K); pw=6**np.arange(3,-1,-1)
    for g0 in range(6):
        for g1 in range(6):
            g=[g0,g1]; new=np.empty_like(conf)
            for y in range(2):
                new[:,y]=M(M(g[y],conf[:,y]),inv[g[y]])
                new[:,2+y]=M(M(g[y],conf[:,2+y]),inv[g[(y+1)%2]])
            P[np.arange(len(conf)),new@pw]+=1/36
    S=(w[:,None]*K*w[None,:])@P/6**4
    return S
for b in (0.3,1.,3.):
    ev=np.linalg.eigvals(slice_T(b)); 
    f=[np.log((ev**n).sum().real) for n in range(2,14)]
    print("S3 b",b,"min eigenvalue",ev.real.min(),"max |imag|",abs(ev.imag).max(),"min 2nd diff",np.diff(f,2).min())
