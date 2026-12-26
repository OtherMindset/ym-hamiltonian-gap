# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Table of exponents in exact arithmetic.
# Exact rational arithmetic.
# Written by a Claude session. MIT licence.

# EXPONENT TABLE of version 4, exact rationals. All sizes N^e; "pl" and constants are charged as N^(1/4) each time (allowed: a_0 last)
from fractions import Fraction as Q
pl=Q(1,4)
n1=Q(1,20000); eps=n1/20; n=eps/20000
h0=Q(6); al=Q(7); box=Q(25); B1=Q(100); sg=Q(100); fl=Q(17); pU2=Q(8); r=Q(16); H=Q(2000); eS=Q(700); eK=Q(600); eD3=Q(450); tmax=Q(10)
boxlinks=3+3*box+pl            # free links / plaquettes in a box of 3N^25 cells side
aV=2+box+Q(1,2)+pl             # |a_b| in the axial gauge of the box, V in D(3N^2)
xg=2+2+pl                      # |x(A^b)| <= 3N^2 * pl N^2
l=boxlinks/2+pl+B1+pl; xb=l+h0+pl
P=2*B1+2*pl; DP=P; iota=Q(4); gradq=B1+4+2*pl; dim=Q(4)
psi=P+iota+pl; dens=max(gradq+psi, dim+psi)+pl; supd=2*B1+3+pl
moves=60+200
T=[]
def c(name,lhs,rel,rhs): T.append((name,lhs,rel,rhs,(lhs<rhs) if rel=='<' else (lhs<=rhs)))
c('D1: 9N^5 kappa < N^6 (h_0)',5+2*pl,'<',h0)
c('D2: |a_b| < B_1',aV,'<',B1)
c('D2: v=0 on D(p): 3N^2 p < B_1',2+2*pl,'<',B1)
c('D3: remainder: #plaq*B_1^3*pl < N^450',boxlinks+3*B1+4*pl,'<',eD3)
c('D3: Jacobians #*B_1^2 g^2',boxlinks+2*B1+pl,'<',eD3)
c('D3: N^450 (g+eta) N^50 < N^2000(g+eta)',eD3+50,'<',H)
c('D4(i): |l||xb| < strength*B_1^2',l+xb,'<',sg+2*B1)
c('D4(i): entropy #links < strength*B_1^2',boxlinks,'<',sg+2*B1)
c('D4(i): #links*e^{-B1^2/8N^6}: 100 < 2*100-6',Q(100),'<',2*B1-h0-pl)
c('D4(iv): R^5 kappa alpha^2 < h_0/4: -14+pl< -6',-2*al+5*pl,'<',-h0)
c('D5: alpha*box side(links) beats floor',fl+pl,'<',box+1-al)
c('D5: minimiser x(A^b) < B_1/2',xg,'<',B1)
c('D5: box change of dA^b: 20 < box side/W',Q(20),'<',box-pl)
c('M1: truncation: 3N^2(pl N^2+p_*) < N^5 p_*',2+tmax+2*pl,'<',5+tmax)
c('M2: means under truncated data < B_1/2',h0+max(5+tmax,aV)+(3+pl)/2+2*pl,'<',B1)
c('M3: energy of X: links*(N^5 p_*)^2 < N^120',3+2*(5+tmax)+6*pl,'<',Q(120))
c('M: p_*(U2) within range',pU2,'<=',tmax)
c('M4: tail count r^2 pl < N^190',2*r+6*pl,'<',Q(190))
c('L(i): action with new |x|<=1: 3+2*5+pl < 14',3+10+3*pl,'<',Q(14))
c('L(i): upper bound of f_c: 3+2*3+pl, volume 3+pl < 10',3+6+3*pl,'<',Q(10))
c('L(i): 14 < p_*^2 rate',Q(14)+pl,'<',2*pU2-pl)
c('L(i): 14 < r/L_1',Q(14)+pl,'<',r-pl)
c('L(i): 14 < floor',Q(14)+pl,'<',fl)
c('L(i): A_c threshold above mean',2+2*pl,'<',Q(3))
c('L(i): complement e^{-N^5}: 5 < 6-pl',Q(5),'<',6-pl)
c('L: large box 3N^16+3 < box side',r+pl,'<',box)
c('L(ii): moves: links in box < N^60',3*(r+pl)+pl,'<',Q(60))
c('L(ii): |A_prime| <= N^20 : step N^20-200 = N^-180',2+r+2*pl,'<',Q(20))
c('L(ii): change of action per move < 1',4+B1+4*pl+Q(1,2)-180,'<',Q(0))
c('K1: density change < N^341',dens,'<',Q(341))
c('K1: TV*sup d < N^600',Q(341)+supd,'<',eK)
c('S(a): #positions*N^600 g eta < N^700 g',3+eK+2*pl,'<',eS)
c('S(a): N^450 g < N^700 g',eD3,'<',eS)
c('S(a): (sum omega)^2: N^(6+pl) eta^2 < N^700 eta^2',6+2*pl,'<',eS)
c('S(a): (N^450 g)^2 < N^700 g given N^2000 g<1',2*eD3-H,'<',eS)
c('S(b): N^450 g, N^80 eta < 1 by (H)',eD3,'<',H)
c('S(c): N^3 pl a^theta <1: 3n+ < eps/5',4*n,'<',eps/5)
c('J2 first step: H*n1 + 1/5 < 1/2',H*n1*Q(101,100)+Q(1,5),'<',Q(1,2))
eta1=Q(1,2)-Q(701)*n1*Q(101,100)
c('J2 eta_1 exponent > 0.46',Q(46,100),'<',eta1)
c('J2 noise step (powers of N_1): H*n1+1/5 < eta_1',H*n1*Q(101,100)+Q(1,5),'<',eta1)
c('J2 later: 2701 n + eps/5 < eps/2',Q(2701)*n+eps/5,'<',eps/2)
c('J2 later: 2001 n + eps/5 < 0.46-...',Q(2001)*n+eps/5,'<',Q(46,100))
c('torus: 3 boxes 26n < eps',26*n,'<',eps)
c('G4: n_1 < exponent of N_1^701 g_0',n1,'<',eta1)
c('H: 3eps+3n+pl < n1/2',3*eps+4*n,'<',n1/2)
bad=[t for t in T if not t[4]]
for t in T: print('OK ' if t[4] else 'BAD',t[0],'|',float(t[1]) if t[1].denominator<10**6 else t[1],t[2],float(t[3]) if t[3].denominator<10**6 else t[3])
print(len(T),'inequalities, failed:',len(bad)); print('k_max =',(1-eps-n1)/n)
