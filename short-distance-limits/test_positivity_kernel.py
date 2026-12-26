# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Positivity on all plaquette functions, evenness, colour average.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np, itertools
rng=np.random.default_rng(2)
# T-E4: a gauge-invariant quadratic form with an asymmetric kernel m; m_sym(u,v)=(m(u,v)+m(Iu,Iv))/2 has an even centred symbol; if q is inversion invariant the form is unchanged.
def curl_c(k):
    d=2j*np.sin(k/2); return np.array([[0,-d[2],d[1]],[d[2],0,-d[0]],[-d[1],d[0],0]])
def sym(co,k): return sum(c*np.exp(1j*np.dot(k,r)) for r,c in co)
# corner kernel coefficients m(r) real, symmetric: m(-r)=m(r)^T ; centred symbol multiplies entry (P,Q) by exp(i k.(cP-cQ)), cP = plaquette midpoint
mid=np.array([[0,.5,.5],[.5,0,.5],[.5,.5,0]])
R=[np.array(r) for r in itertools.product((-1,0,1),repeat=3)]
co={}
for r in R:
    if tuple(-r) in co: co[tuple(r)]=co[tuple(-r)].T
    else: co[tuple(r)]=rng.normal(size=(3,3))
co[(0,0,0)]=co[(0,0,0)]+co[(0,0,0)].T
def Mc(k):
    M=sum(co[tuple(r)]*np.exp(1j*k@r) for r in R); ph=np.exp(1j*(mid@k)); return ph[:,None].conj()*M*ph[None]
k=rng.uniform(-3,3,3)
Ms=lambda k:(Mc(k)+Mc(-k))/2
H=lambda M,k: curl_c(k).conj().T@M(k)@curl_c(k)
print('hermitian',np.abs(Mc(k)-Mc(k).conj().T).max(),'even part real symmetric:',np.abs(Ms(k).imag).max())
print('form of m_sym = inversion average of form of m:',np.abs(H(Ms,k)-(H(Mc,k)+H(Mc,-k))/2).max(),' generic asymmetry',np.abs(H(Mc,k)-H(Mc,-k)).max())
# is m_sym a finite range kernel with integer shifts?  coefficients of e^{-i mid} dressing: check 2pi (anti)periodicity
s=np.abs(Ms(k+np.array([2*np.pi,0,0]))-np.diag([1,-1,-1])@Ms(k)@np.diag([1,-1,-1])).max(); print('antiperiodic consistency',s)
# T-B3/B2: B2 with absolute constants: m0 = positive on curl fields, C' chosen by formula
def dl(k): return 1-np.exp(1j*k)
def worst(Cp):
    w=9
    for _ in range(4000):
        k=rng.uniform(-np.pi,np.pi,3)*10**rng.uniform(-3,0); d=np.conj(dl(k)); m0=np.eye(3)-1.5*0.2*np.outer(d,d.conj()) # negative on delta for large k
        w=min(w,np.linalg.eigvalsh(m0+Cp*np.outer(d,d.conj()))[0])
    return w
print('B2 toy: least eigenvalue C\'=0:',round(worst(0),3),' C\'=1:',round(worst(1),3))
# T-K(1): Psi(x)=x+g iota(P(x)): exact pushforward identity pi(Psi(x))=pi(x)+gP(x), and TV linear in g (1-dim Gaussian, quadratic P)
x=np.linspace(-9,9,2000001); f=np.exp(-x*x/2); f/=f.sum()
for g in(1e-2,1e-3,1e-4):
    y=x+g*np.tanh(x)**2*3; h,_=np.histogram(y,bins=4000,range=(-9,9),weights=f); h0,_=np.histogram(x,bins=4000,range=(-9,9),weights=f); print('K1 TV/g',round(np.abs(h-h0).sum()/2/g,3))
# T-K(3): linear term vanishes by colour average, SU(2): o(xi)=function of |xi1|^2, xi1.xi2 ; U(1): even
z=rng.normal(size=(400000,2,3)); o=np.tanh((z[:,0]**2).sum(1)-(z[:,0]*z[:,1]).sum(1)); h=rng.normal(size=(2,3)); h/=np.linalg.norm(h)
for t in(.4,.2,.1): 
    G=np.einsum('ijk,jk->i',z,h)*t; e=np.mean(o*(np.exp(G-t*t/2)-1-G)); print('K3 t',t,'shift/t^2',round(e/t**2,3),'(<= |o|_2 =',round(np.sqrt((o**2).mean()),3),')')
# I2 example and T_min
print('I2: E_n=n j: masses escape; transform at T:',[round(1/(1-np.exp(-j*1.0)),5) for j in(1,5,20)],'-> 1 (one eigenvalue left)')
