import sys
h=open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'runner_head2.py')).read(); tables,cases=sys.argv[1],sys.argv[2]
tail='''ctx.prec=200; t0=time.time(); tab={}
for d in TABLES:
    cur=None
    for l in DATA[d].split('\\n'):
        p=l.split()
        if p and p[0]=='FILE': cur=tab.setdefault(tuple(p[1:]),[])
        elif p and p[0]=='TAIL': cur=None
        elif len(p)==2 and cur is not None and p[0][0].isdigit(): cur.append((p[0],int(p[1])))
bad=0
for c in CASES:
    r=[levels(*c[:4],e,d) for e,d in c[4]]; lo=np.maximum.reduce([x[0] for x in r]); n=[x[1] for x in r]; eta=max(x[2] for x in r); v=tab[c[0],c[1],str(c[2]),'%02d'%c[3]]; z=np.repeat([float(x) for x,_ in v],[m for _,m in v]); ok=len(z)==len(lo) and bool((z<=lo).all()); bad+=not ok
    print(*c[:4],'dim P',n,'levels',len(lo),'E0 >= %.7f'%lo[0],'E1 >= %.7f'%lo[1],'error < 1e-8:',eta<1e-8,'| table',v[0][0],v[1][0] if v[0][1]==1 else v[0][0],'all table entries certified:',ok)
print('failures',bad)
'''
open(sys.argv[3],'w').write(h.replace('%TABLES%',tables).replace('%CASES%',cases)+tail)
