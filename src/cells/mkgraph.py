"""Writes the plain-text graph files read by rig.cpp and checks, in exact integer arithmetic, every combinatorial fact used by the symmetry reduction.
System names: t22 t42 t44 (tori, twist 0/1), ff10 ff11 ff20 ff21 (free 2^a x 2^b), pf10 pf11 pf20 pf21 pf12 (ring 2^a x width 2^b).
File: 'NE NF NG'; weights; per face 'k eta e_0..e_{k-1} l_0..l_{k-1}' (l_i = external leg at the corner e_i -> e_{i+1}); nodes; parity cuts; per group element 'perm' and sign string.
Matrix element of eta_f tr U_f between labels s -> s' = s +- 1 on the k face edges:
  eta * (-1)^{#corners (down,up)} * sqrt( prod_corners q / prod_edges n(n+1) ),  n = max(s_e,s'_e), q integer (see rig.cpp)."""
import sys,itertools,os; sys.path[:0]=[os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','lib')]
def cyc(F):
    """edges in cyclic order and the leg at the corner e_i -> e_{i+1}"""
    nxt={a:(b,l) for (l,a,b) in F['corners']}; assert len(nxt)==len(F['corners'])==len(F['edges'])
    e=[F['edges'][0]]; L=[]
    for _ in F['edges']: b,l=nxt[e[-1]]; L.append(l); e.append(b)
    assert e[-1]==e[0] and len(set(e))==len(F['edges']); assert not set(L)&set(e); return e[:-1],L
def reduce2(v,basis):
    for b in basis:
        if v^b<v: v^=b
    return v
def build(name,tw=0):
    a,b=2**int(name[-2]) if name[0]!='t' else int(name[1]),2**int(name[-1]) if name[0]!='t' else int(name[2])
    if name[0] in 'FP': a,b=int(name[2]),int(name[3]); name=name.lower()      # FFab, PFab: sizes a x b themselves
    if name[0]=='t':
        from torus import Torus; g=Torus(a,b); n=a*b
        H=lambda x,y:2*((x%a)*b+y%b); V=lambda x,y:H(x,y)+1; K=lambda x,y:2*n+H(x,y)//2
        cuts=[[H(0,y) for y in range(b)],[V(x,0) for x in range(a)]]; maps=[]
        for tr in ((0,1) if a==b else (0,)):
            for inv in (0,1):
                for dx in range(a):
                    for dy in range(b):
                        sg=-1 if inv else 1; hh=lambda x,y:H(sg*x-inv+dx,sg*y+dy); vv=lambda x,y:V(sg*x+dx,sg*y-inv+dy); kk=lambda x,y:K(sg*x+dx,sg*y+dy); p=[0]*g.ne
                        for x in range(a):
                            for y in range(b):
                                if tr: p[H(x,y)]=vv(y,x); p[V(x,y)]=hh(y,x); p[K(x,y)]=kk(y,x)
                                else: p[H(x,y)]=hh(x,y); p[V(x,y)]=vv(x,y); p[K(x,y)]=kk(x,y)
                        maps.append(p)
    elif name[:2]=='ff':
        from snlib import Graph; g=Graph(a,b); cuts=[]; maps=[]
        for tr in ((0,1) if a==b else (0,)):
            for inv in (0,1):
                p=[None]*g.ne; f=lambda x,y:((a-x,b-y) if inv else (x,y))
                def lk(t,x,y):
                    if tr: t='V' if t=='H' else 'H'; x,y=y,x
                    if inv: x,y=(a-1-x,b-y) if t=='H' else (a-x,b-1-y)
                    return g.link_edge[t,x,y]
                for (t,x,y),e in g.link_edge.items():
                    q=lk(t,x,y); assert p[e] in (None,q); p[e]=q
                for (x,y),k in g.virt.items(): p[k]=g.virt[f(*((y,x) if tr else (x,y)))]
                maps.append(p)
    else:
        from graphs import Cyl; g=Cyl(a,b); cuts=[[g.idx['H',0,y] for y in range(b+1)]]; maps=[]
        for inv in (0,1):
            for dx in range(a):
                p=[0]*g.ne
                for (t,x,y),e in g.idx.items():
                    if inv: X,Y=(-1-x,b-y) if t=='H' else ((-x,b-1-y) if t=='V' else (-x,b-y))
                    else: X,Y=x,y
                    p[e]=g.idx[t,(X+dx)%a,Y]
                maps.append(p)
    ne=g.ne; w=[int(x) for x in g.w]; faces=[cyc(F) for F in g.faces]; nf=len(faces); eta=[1]*nf
    if tw: eta[0]=-1
    nodes=[tuple(int(x) for x in t) for t in g.nodes]
    for t in nodes: assert len(set(t))==3
    maps=[p for i,p in enumerate(maps) if p not in maps[:i]]; NG=len(maps)
    # --- exact checks: permutations, weights, nodes, faces, group
    norm=lambda e,L:min([tuple((e[(i+j)%len(e)],L[(i+j)%len(e)]) for j in range(len(e))) for i in range(len(e))]+[tuple((e[(i-j)%len(e)],L[(i-j-1)%len(e)]) for j in range(len(e))) for i in range(len(e))])
    fid={norm(e,L):i for i,(e,L) in enumerate(faces)}; assert len(fid)==nf
    im=[]
    for p in maps:
        assert sorted(p)==list(range(ne)); assert all(w[p[e]]==w[e] for e in range(ne)); assert {frozenset(p[e] for e in t) for t in nodes}=={frozenset(t) for t in nodes}
        im.append([fid[norm([p[x] for x in e],[p[x] for x in L])] for (e,L) in faces])
    S={tuple(p):i for i,p in enumerate(maps)}; assert tuple(range(ne)) in S
    for p in maps:
        for q in maps: assert tuple(p[q[e]] for e in range(ne)) in S
    # sign strings A_g (set of links) with eta_{g f} = eta_f (-1)^{|A_g cap f|}
    red=[]
    def add(v):
        v=reduce2(v,red)
        if v: red.append(v); red.sort(reverse=True)
    for t in nodes: add(sum(1<<e for e in t))
    for c in cuts: add(sum(1<<e for e in c))
    # full reduction for a correct membership test
    piv={}
    for v in [sum(1<<e for e in t) for t in nodes]+[sum(1<<e for e in c) for c in cuts]:
        while v:
            h=v.bit_length()-1
            if h in piv: v^=piv[h]
            else: piv[h]=v; break
    def inspan(v):
        while v:
            h=v.bit_length()-1
            if h not in piv: return False
            v^=piv[h]
        return True
    A=[]
    for gi,p in enumerate(maps):
        if not tw: A.append([]); continue
        j=im[gi][0]; x,y=g.plaq[j]; st=[V(i,0) for i in range(1,x+1)]+[H(x,i) for i in range(1,y+1)]   # string from plaquette (0,0) to its image, in image labels
        inv=[0]*ne
        for e in range(ne): inv[p[e]]=e
        A.append(sorted(inv[e] for e in st))
    for gi,p in enumerate(maps):
        for f,(e,L) in enumerate(faces): assert eta[im[gi][f]]==eta[f]*(-1)**len(set(A[gi])&set(e)), 'string'
    if tw:
        for i,p in enumerate(maps):
            for j,q in enumerate(maps):
                k=S[tuple(p[q[e]] for e in range(ne))]; B=0          # U_p U_q = U_pq on admissible neutral labels
                for e in A[j]: B^=1<<e
                for e in range(ne):
                    if q[e] in A[i]: B^=1<<e
                for e in A[k]: B^=1<<e
                assert inspan(B),'not a representation'
    out=['%d %d %d'%(ne,nf,NG),' '.join(map(str,w))]
    for (e,L),s in zip(faces,eta): out.append(' '.join(map(str,[len(e),s]+list(map(int,e))+list(map(int,L)))))
    out.append(str(len(nodes))); out+=[' '.join(map(str,t)) for t in nodes]; out.append(str(len(cuts))); out+=[' '.join(map(str,[len(c)]+[int(x) for x in c])) for c in cuts]
    for p,a_ in zip(maps,A): out.append(' '.join(map(str,[int(x) for x in p]+[len(a_)]+[int(x) for x in a_])))
    return '\n'.join(out)+'\n',(ne,nf,NG)
if __name__=='__main__':
    D=os.environ.get('H2_WORK',os.path.dirname(os.path.abspath(__file__)))+'/graphs/'
    for s,t in [(s,t) for s in ('t22','t42','t44') for t in (0,1)]+[('t43',0),('t43',1)]+[(s,0) for s in ('ff10','ff11','ff20','ff21','ff22','pf22','FF32','FF33','FF43','PF43','PF23','pf10','pf11','pf20','pf21','pf12')]:
        x,i=build(s,t); open(D+'%s_%d.txt'%(s,t),'w').write(x); print(s,'twist',t,'edges faces group',i,'checks ok')
