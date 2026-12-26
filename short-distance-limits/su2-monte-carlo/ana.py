"""Doubling defects of cubes from res.jsonl, by Gauss-Legendre integration in the coupling."""
import json,os,sys,numpy as np,collections
def load(f=os.path.join(os.path.dirname(os.path.abspath(__file__)),'res.jsonl')):
    A=collections.defaultdict(list)
    for l in open(f):
        r=json.loads(l); A[(r['kind'],r['rho'],r['n'],r['big'],r['i'])].append(r)
    R={}
    for k,v in A.items():
        s=np.array([x['sw'] for x in v],float); m=sum(s*[x['m'] for x in v])/s.sum(); e=np.sqrt(sum((s*[x['e'] for x in v])**2))/s.sum()
        R[k]=(m,e,v[0]['w'])
    out={}
    for (K,r,n) in sorted({k[:3] for k in R}):
        try:
            for ell,c in ((5,7),(4,10),(3,13)):
                d=sum(R[K,r,n,0,i][2]*(8*R[K,r,n,0,i][0]-R[K,r,n,1,i][0]) for i in range(c))
                e=sum((R[K,r,n,0,i][2])**2*(64*R[K,r,n,0,i][1]**2+R[K,r,n,1,i][1]**2) for i in range(c))**.5
                out[K,r,n,ell]=(d,e)
        except KeyError: pass
    return out
if __name__=='__main__':
    o=load()
    print('kind time_steps_per_spacing n ell defect +- error')
    for k,v in o.items(): print(*k,'%.4f +- %.4f'%v)
    print('Hamiltonian (2 steps) minus Wilson')
    for ell in (3,4,5):
        for n in (2,3,4):
            h,w=o['H',2,n,ell],o['W',1,n,ell]; print('ell',ell,'n',n,'%.4f +- %.4f'%(h[0]-w[0],(h[1]**2+w[1]**2)**.5))
