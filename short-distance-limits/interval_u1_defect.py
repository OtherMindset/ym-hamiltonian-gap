# Program behind a number in: A. R. Cohen, Short-distance limits of the Kogut-Susskind Hamiltonian in 2+1 dimensions,
# doi:10.5281/zenodo.25665337. Computer-assisted lower bound for the limit of the doubling defect, U(1), cubes.
# Interval arithmetic, with bounds for all tails.
# Written by a Claude session. MIT licence.

# RESULT: D_U(1)(x) > 6.446 for all x > 0 (Proposition 3.9(ii) of the paper states 6.44).
# Rigour: interval arithmetic of mpmath. Between grid points |D'(x)| <= 8.5/x is used (proved in the paper);
# for x <= 4 and x >= 10.3 the two bounds of the paper are evaluated.
import mpmath as mp
from mpmath import iv
iv.dps=30; mp.mp.dps=30
pi=iv.pi
# log O_cube = -E(-1/2)/2 - sum' log(1-exp(-2pi|m|)); E(-1/2)=-(1/2pi) sum'|n|^-3, computed by theta-split (Epstein) with rigorous tails
# sum'|n|^{-3}: Gamma(3/2) pi^{-3/2} S = -1/(3/2) - 1/(3/2-1)... use Riemann splitting with s=3/2 in d=2, theta(t)=sum exp(-pi t n^2), theta(1/t)=t theta(t)
# closed forms: int_1^inf t^{1/2}e^{-ct}dt and int_1^inf t^{-3/2}e^{-ct}dt via erfc -> enclose erfc by continued bounds
def erfc_iv(x):
    # x interval >1 : series erf with remainder (alternating after enough terms)
    s=iv.mpf(0); term=x
    N=160
    for n in range(N):
        s+= term/(2*n+1)
        term=-term*x*x/(n+1)
    # alternating decreasing tail bound
    b=mp.mpf(abs(term).b)
    return 1-2/iv.sqrt(pi)*(s+iv.mpf([-b,b]))
iv.dps=60
def I_half(c):   # int_1^inf t^{1/2} e^{-ct}
    return iv.exp(-c)/c + iv.sqrt(pi)/(2*c**iv.mpf(1.5))*erfc_iv(iv.sqrt(c))
def I_m32(c):    # int_1^inf t^{-3/2} e^{-ct}
    return 2*iv.exp(-c)-2*iv.sqrt(pi*c)*erfc_iv(iv.sqrt(c))
from collections import Counter
cnt=Counter(a*a+b*b for a in range(-3,4) for b in range(-3,4) if (a,b)!=(0,0) and a*a+b*b<=9)
tot=iv.mpf(0)
for q,m in cnt.items(): tot+=m*(I_half(pi*q)+I_m32(pi*q))
# tail |n|^2>=10: I_half+I_m32 <= 2 e^{-c}; sum over |n|^2>=10 of 2e^{-pi q} <= 2*sum_{q>=10} (4(q+1)) e^{-pi q}
tail=mp.mpf(0)
for q in range(10,200): tail+=8*(q+1)*mp.e**(-mp.pi*q)
tot+=iv.mpf([0,2*tail])
S=(tot - 1/iv.mpf(1.5) + 1/iv.mpf(0.5))/(iv.sqrt(pi)/2)*pi**iv.mpf(1.5)
E=-S/(2*pi)
th=iv.mpf(0)
for a in range(-8,9):
    for b in range(-8,9):
        if a or b: th-=iv.log(1-iv.exp(-2*pi*iv.sqrt(iv.mpf(a*a+b*b))))
th+=iv.mpf([0,mp.mpf(200)*mp.e**(-2*mp.pi*9)])
logO=-E/2+th
print("log O =",logO)
iv.dps=25
# tail of theta: c >= 2 pi^2/20.6 > 0.95, so 2*sum_{n>=8} exp(-c n^2) <= 4 exp(-64 c)
def theta(y):
    c=2*pi**2/y; v=1+2*sum(iv.exp(-c*n*n) for n in range(1,8)); return v+iv.mpf([0,1])*4*iv.exp(-c*64)
L=logO
def DD(x): return 7*L+7*iv.log(2*pi)+iv.log(2)-7*iv.log(x)+24*iv.log(theta(x))-3*iv.log(theta(2*x))
lo=min((mp.mpf(DD(iv.mpf(4)+iv.mpf(i)/1000).a),i) for i in range(0,6301))
print("grid min",lo[0],4+lo[1]/1000,"certified",lo[0]-mp.mpf(8.5)/4/2000)
assert lo[0]-mp.mpf(8.5)/4/2000 > 6.446
print("x<=4:",(7*L+7*iv.log(2*pi)-iv.log(2)/2-7*iv.log(4)).a," x>=10.3:",(iv.mpf(3.5)*iv.log(iv.mpf('10.3'))+7*L-iv.mpf(3.5)*iv.log(2*pi)-iv.log(2)/2).a)

