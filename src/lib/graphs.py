"""Cylinder graphs: ring of m plaquettes in direction 1 (periodic, m>=2), n plaquettes in direction 2 (free). Same conventions as snlib/torus."""
import sys,numpy as np; import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from snlib import Graph,Basis
from torus import Torus
class Cyl:
    def __init__(s,m,n):
        s.m,s.n=m,n; idx={}
        for x in range(m):
            for y in range(n+1): idx['H',x,y]=len(idx)
            for y in range(n): idx['V',x,y]=len(idx)
        nl=len(idx)
        for x in range(m):
            for y in range(1,n): idx['K',x,y]=len(idx)
        s.idx=idx; H=lambda x,y: idx['H',x%m,y]; V=lambda x,y: idx['V',x%m,y]; K=lambda x,y: idx['K',x%m,y]
        s.nlinks=nl; s.ne=len(idx); s.w=np.array([1]*nl+[0]*(s.ne-nl)); s.nodes=[]; s.virt={}
        for x in range(m):
            for y in range(n+1):
                if y==0: s.nodes.append((H(x,0),V(x,0),H(x-1,0)))
                elif y==n: s.nodes.append((H(x,n),H(x-1,n),V(x,n-1)))
                else: s.nodes+= [(H(x,y),V(x,y),K(x,y)),(K(x,y),H(x-1,y),V(x,y-1))]
        s.faces=[]; s.plaq=[]
        for x in range(m):
            for y in range(n):
                b,r,t,l=H(x,y),V(x+1,y),H(x,y+1),V(x,y); fe=[b]; co=[]
                if y==0: co.append((H(x+1,0),b,r)); 
                else: k=K(x+1,y); co+= [(V(x+1,y-1),b,k),(H(x+1,y),k,r)]; fe.append(k)
                fe.append(r)
                co.append((H(x+1,n) if y+1==n else K(x+1,y+1),r,t)); fe.append(t)
                if y+1==n: co.append((H(x-1,n),t,l))
                else: k=K(x,y+1); co+= [(V(x,y+1),t,k),(H(x-1,y+1),k,l)]; fe.append(k)
                fe.append(l); co.append((H(x-1,0) if y==0 else K(x,y),l,b))
                assert len(set(fe))==len(fe); s.faces.append(dict(edges=fe,corners=co)); s.plaq.append((x,y))
        s.nf=m*n
    def flux(s,S):   # parity of the direction-1 links crossing the cut at x=0
        return sum(S[:,s.idx['H',0,y]].astype(int) for y in range(s.n+1))%2
