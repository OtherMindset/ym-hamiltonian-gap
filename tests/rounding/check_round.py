"""Exact check (Fractions) of the interval primitives of rig.cpp as printed by round_test. usage: check_round.py file"""
import sys
from fractions import Fraction as Fr
f=float.fromhex; X=lambda s: Fr(f(s))
bad={'W':0,'M':0,'A':0,'S':0,'C':0}; tot=dict(bad); tight={'W':0,'M':0,'A':0,'S':0}; accn=Fr(0); acch=Fr(0)
for l in open(sys.argv[1]):
    q=l.split(); k=q[0]
    if k=='G': print(l.strip()); continue
    tot[k]+=1
    if k=='W':
        sn=int(q[1]); v=Fr(int(q[2]),int(q[3])); n,h=X(q[4]),X(q[5]); lo,hi=-n,h          # interval [lo,hi] must contain sn*sqrt(v)
        if sn>0: ok= lo>=0 and lo*lo<=v<=hi*hi
        else:    ok= hi<=0 and hi*hi<=v<=lo*lo
        bad[k]+=not ok; tight[k]+= (hi-lo)>0
    elif k in 'MA':
        an,ah,bn,bh,rn,rh=[X(x) for x in q[1:7]]; a=(-an,ah); b=(-bn,bh)
        if k=='M': c=[x*y for x in a for y in b]; lo,hi=min(c),max(c)
        else: lo,hi=a[0]+b[0],a[1]+b[1]
        ok= -rn<=lo and hi<=rh; bad[k]+=not ok; tight[k]+= (-rn<lo) or (hi<rh)
    elif k=='S':
        n,h,r=[X(x) for x in q[1:4]]; m=max(n,h); ok= r>=m*m; bad[k]+=not ok; tight[k]+= r>m*m
    elif k=='C':
        wn,wh,n,h=[X(x) for x in q[1:5]]; accn+=wn; acch+=wh; ok= n>=accn and h>=acch; bad[k]+=not ok
print('cases',tot); print('enclosure violations',bad); print('cases where the result is strictly wider than exact (rounding was active)',tight)
print('VERDICT','ALL ENCLOSURES HOLD' if not any(bad.values()) else 'ENCLOSURE FAILURES: %d'%sum(bad.values()))
