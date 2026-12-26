# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Draws the two figures. The data of the second one are typed in from the output of test_two_lattices_free_energy.py.
# Floating point: an illustration or a sanity check, not part of a proof.
# Written by a Claude session. MIT licence.

import matplotlib
matplotlib.use("Agg")
import numpy as np
m=np.arange(-60,61)
def lth(y):  # log sum_m exp(-2 pi^2 m^2/y)
    y=np.asarray(y,float)[...,None]; return np.log(np.exp(-2*np.pi**2*m**2/y).sum(-1))
# oscillator factor of the unit cube: log O = -(1/2) E(-1/2) - sum' log(1-exp(-|k|)), l1=l2=l3=1
R=400
n=np.arange(-R,R+1); X,Y=np.meshgrid(n,n); r=np.hypot(X,Y); r[R,R]=np.inf
# Epstein sum |n|^-3 = 4 zeta(3/2) beta(3/2)
from mpmath import zeta,mp,mpf,pi,nsum,inf
beta32=(zeta(1.5,mpf(1)/4)-zeta(1.5,mpf(3)/4))/mpf(4)**1.5
S3=float(4*zeta(1.5)*beta32)
Em=-S3/(2*np.pi)
k=2*np.pi*r; osc=-(0.5)*Em-np.log1p(-np.exp(-k[np.isfinite(k)])).sum()
print('log O cube',osc)
DD=lambda x:7*osc+7*np.log(2*np.pi)+np.log(2)-7*np.log(x)+24*lth(x)-3*lth(2*np.asarray(x,float))
kap=7*osc-3.5*np.log(2*np.pi)-.5*np.log(2)
g=np.exp(np.arange(np.log(4),np.log(10.3),1e-4)); d=DD(g); i=d.argmin()
print('kappa',kap,'hand bound',7*osc-.5*np.log(2),'min',d[i],'at',g[i])
for x in(.5,1,4,20,100): print(x,DD(np.array([x]))[0],3.5*np.log(x)+kap)
# 2D table numbers: ratio of matched / equal noise
nn=np.array([4,8,16,32]); a=np.array([8.0,3.2,1.4,.64])*1e-4; b=np.array([8.3,7.5,6.7,6.0])*1e-3
print('n*matched',nn*a,'slope matched',np.polyfit(np.log(nn),np.log(a),1)[0],'slope equal',np.polyfit(np.log(nn),np.log(b),1)[0])
import matplotlib.pyplot as plt
plt.rcParams.update({"font.size":9,"axes.labelsize":9,"xtick.labelsize":7,"ytick.labelsize":7,"axes.spines.top":False,"axes.spines.right":False,"savefig.dpi":400,"savefig.bbox":"tight"})
B="#1F5A99"; O="#B4501E"
fig,ax=plt.subplots(figsize=(4.8,2.9),layout="constrained")
x=np.exp(np.linspace(np.log(.5),np.log(200),700))
ax.plot(x,DD(x),color=B,lw=1.8)
xa=x[x>3]; ax.plot(xa,3.5*np.log(xa)+kap,color="#6B6B6B",lw=1,ls="--")
ax.axhline(0.055,color=O,lw=1.3)
ax.set_xscale("log"); ax.set_xticks([.5,1,2,5,10,20,50,100,200]); ax.set_xticklabels(["0.5","1","2","5","10","20","50","100","200"]); ax.minorticks_off()
ax.set_ylim(-1.2,25); ax.set_xlim(.45,225); ax.set_yticks([0,5,10,15,20,25])
ax.plot([g[i]],[d[i]],"o",color=B,ms=4.5)
ax.annotate("minimum 6.448",(g[i],d[i]),xytext=(8.2,11.0),ha="center",fontsize=8,arrowprops=dict(arrowstyle="-",lw=.6,shrinkB=4))
ax.text(1.55,17.8,"limit defect, U(1)",color=B,fontsize=8)
ax.text(5.6,2.0,r"$\frac{7}{2}\log x+\kappa_1$",color="#555555",fontsize=8)
ax.text(.55,1.0,"sufficient for a gap: 0.055",color="#9A4014",fontsize=8)
ax.set_xlabel(r"side of the cube, $x=\mathsf{g}^2\ell$"); ax.set_ylabel(r"doubling defect")
# Shows: fig_u1_defect.png: U(1) limit defect of a cube against its side: line plot, log side across, defect up. The curve has its minimum 6.448 at side 7.90 and stays far above the gap criterion 0.055.
# Methods: fig_u1_defect.png
# 1. Evaluate the closed formula for the short-distance limit of the U(1) defect on cubes.
# 2. The oscillator factor uses the Epstein zeta value at -1/2 and a lattice sum over momenta.
# 3. Dashed line: the asymptotic form for large sides. Horizontal line: the published sufficient criterion for a gap.
# 4. The minimum is taken on a fine grid in the logarithm of the side.
fig.savefig("fig_u1_defect.png"); plt.close(fig)

fig,(a1,a2)=plt.subplots(1,2,figsize=(6.3,2.7),layout="constrained")
a1.loglog(nn,b,"s--",color=O,lw=1.2,ms=5,mfc="white"); a1.loglog(nn,a,"o-",color=B,lw=1.6,ms=5)
a1.set_xticks(nn); a1.set_xticklabels(nn); a1.minorticks_off(); a1.set_ylim(3e-5,2.2e-2); a1.set_xlim(3.4,38)
a1.set_yticks([1e-4,1e-3,1e-2])
a1.text(4,1.15e-2,"equal noise",color="#9A4014",fontsize=8); a1.text(9.5,4.2e-4,"matched noise",color=B,fontsize=8)
a1.set_xlabel("block side $n$ (lattice units)"); a1.set_ylabel("largest relative difference\nof the block actions")
e=np.array([4,8,16,32,48]); q=np.array([4.66e-2,7.71e-3,1.74e-3,4.25e-4,1.88e-4]); qq=np.array([6.81e-2,3.17e-2,1.56e-2,7.77e-3,5.18e-3])
a2.loglog(e,qq,"s--",color=O,lw=1.2,ms=5,mfc="white"); a2.loglog(e,q,"o-",color=B,lw=1.6,ms=5)
a2.set_xticks(e); a2.set_xticklabels(e); a2.minorticks_off(); a2.set_xlim(3.4,58); a2.set_ylim(1e-4,.2); a2.set_yticks([1e-4,1e-3,1e-2,1e-1])
a2.text(11,3.2e-2,"quartic term",color="#9A4014",fontsize=8); a2.text(4.2,1.1e-3,"quadratic part",color=B,fontsize=8)
a2.set_xlabel(r"inverse spacing $1/\epsilon$"); a2.set_ylabel("|H $-$ Wilson|, volume\nterm eliminated")
a1.text(-.3,1.02,"a",transform=a1.transAxes,fontweight="bold",fontsize=10); a2.text(-.3,1.02,"b",transform=a2.transAxes,fontweight="bold",fontsize=10)
print('slopes b',np.polyfit(np.log(e[1:]),np.log(q[1:]),1)[0],np.polyfit(np.log(e[1:]),np.log(qq[1:]),1)[0])
# Shows: fig_matching.png: Two log-log panels. a: difference of the block actions of Hamiltonian and Wilson against block side, matched and equal noise. b: difference of the U(1) free energies against inverse spacing, quadratic and quartic parts.
# Methods: fig_matching.png
# 1. Panel a: Gaussian theory; for each block side the largest difference of the two quadratic forms over 24 momenta, relative to the squared curvature.
# 2. Matched noise uses the direction-dependent variances of the proof; equal noise uses the same variance in both theories.
# 3. Panel b: U(1) boxes (1,1,3) and (2,2,2) at unit coupling; the volume term is eliminated between them.
# 4. The quadratic theory is exact with its flux sums; the quartic term is taken to first order. Absolute values are shown.
fig.savefig("fig_matching.png"); plt.close(fig)
