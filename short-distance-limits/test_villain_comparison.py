# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. U(1) flux sums on cubes against published values for the Villain action.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import numpy as np
from scipy.optimize import minimize_scalar
M=np.arange(-400,401)
X,Y=np.meshgrid(M,M); R=np.hypot(X,Y); R[400,400]=np.inf
S=(R**-3.).sum()
# tail outside the square |n|<=400: integral approx
from scipy.integrate import quad
N=400.5
tail=8*quad(lambda th: np.cos(th)/N,0,np.pi/4)[0]
S+=tail
k=2*np.pi*np.hypot(*np.meshgrid(np.arange(-30,31),np.arange(-30,31))).ravel(); k=k[k>0]
logO=S/(4*np.pi)-np.log1p(-np.exp(-k)).sum()
n=np.arange(-60,61)
th=lambda x:np.exp(-x*n**2/2).sum()
flux=lambda x:.5*np.log(x/2/np.pi)+3*np.log(th(x))
full=lambda x:flux(x)+logO
print("epstein",S,"logO",logO)
r=minimize_scalar(flux,bounds=(3,15),method='bounded'); print("min flux part",r.x,r.fun)
d=lambda x:8*full(x)-full(2*x)
r=minimize_scalar(d,bounds=(3,15),method='bounded'); print("min cube defect",r.x,r.fun)
print("flux(20)-flux(10)",flux(20)-flux(10), "min full",min(full(x) for x in np.linspace(3,15,2001)))
