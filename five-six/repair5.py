"""Re-solve the final cases that check5.py rejects with an exact rational simplex and rewrite their fact lists.
Not trusted: run check5.py on the result. usage: repair5.py certificate r3=13/12 ..."""
import os, sys, multiprocessing as mp
from fractions import Fraction as F
import check5 as K

class Tab:
    def __init__(s,M): s.M=M; s.N=M*M; s.nb=[('w',str(k)) for k in range(s.N)]; s.c=[F(int(k%M==0)) for k in range(s.N)]; s.z=F(0); s.rows=[]; s.b=[]; s.bas=[]
    def add(s,name,v):
        r=[F(0)]*s.N; b=F(v[-1])
        for k in range(s.N):
            if v[k]:
                n=('w',str(k))
                if n in s.nb: r[s.nb.index(n)]+=v[k]
                else: i=s.bas.index(n); b+=v[k]*s.b[i]; r=[x+v[k]*y for x,y in zip(r,s.rows[i])]
        s.rows.append(r); s.b.append(b); s.bas.append(name)
    def pivot(s,i,j):
        p=s.rows[i]; inv=1/p[j]; r=[-x*inv for x in p]; r[j]=inv; pb=-s.b[i]*inv
        for t in range(len(s.b)):
            if t!=i and s.rows[t][j]!=0:
                f=s.rows[t][j]; q=s.rows[t][:]; q[j]=F(0); s.b[t]+=f*pb; s.rows[t]=[x+f*y for x,y in zip(q,r)]
        f=s.c[j]; q=s.c[:]; q[j]=F(0); s.z+=f*pb; s.c=[x+f*y for x,y in zip(q,r)]
        s.rows[i]=r; s.b[i]=pb; s.bas[i],s.nb[j]=s.nb[j],s.bas[i]
    def primal(s):
        while True:
            j=next((k for k in range(s.N) if s.c[k]>0),None)
            if j is None: return
            i=min((t for t in range(len(s.b)) if s.rows[t][j]<0),key=lambda t:-s.b[t]/s.rows[t][j]); s.pivot(i,j)
    def dual(s):
        for it in range(600):
            neg=[t for t in range(len(s.b)) if s.b[t]<0]
            if not neg: return None
            i=min(neg,key=lambda t:s.b[t]) if it<150 else min(neg,key=lambda t:str(s.bas[t]))
            cand=[k for k in range(s.N) if s.rows[i][k]>0]
            if not cand: return i
            s.pivot(i,min(cand,key=lambda k:(-s.c[k]/s.rows[i][k],str(s.nb[k]))))
        raise RuntimeError('cycling')

def statics(H):
    M,C,T,r=H; out=[('S','2',str(i)) for i in range(1,M)]+[('S','3',str(i)) for i in range(1,M)]+[('S',k,str(i)) for k in '45' for i in range(1,M-1)]+[('K',str(i),str(j)) for i in range(M) for j in range(1,M)]
    out+=[('V',str(n)) for n in range(len(K.VT[M]))]
    for J in range(1,1<<M,2):
        n=bin(J).count('1')
        if 2<=n<M: out+=[('D',str(J),str(s)) for s in range(1<<M) if bin(s).count('1')==M-n+1]
    return out

def fix(job):
    lid,j=job; H,kind,extra,facts,conds=j; M,C,T,r=H; path=set(conds); box=K.boxes(H,conds)
    def en(L): return ('E',str((1<<M)-1))+tuple(str(int(x)) for x in L)+tuple(str(x) for i in range(M) for x in (K.rowmask(M,i),)+K.bounds(H,box,K.rowmask(M,i)))
    t=Tab(M); have=set(); pool=statics(H)+[c for c in conds if not (c[0]=='Z' and c[2]=='1')]
    for c in conds:
        if c[0]=='Z' and c[2]=='1':
            i,jj=divmod(int(c[1]),M); pool+=[('W',c[1],'0',str(q)) for q in range(M) if q!=jj]+[('W',c[1],'1',str(q)) for q in range(M) if q!=i]
    val={f:K.fact(f,H,path,box) for f in pool}
    def add(f):
        if f not in have and f[0]!='w': have.add(f); t.add(f,K.fact(f,H,path,box))
    for i in range(M): add(('U',str(i)))
    t.primal()
    for f in facts+([extra] if extra else []): add(tuple(f))
    c0,cx,ca,cs=K.VT[M][0]; a0=F(c0*C-cx*T-cs*(M-1)*C,ca+cs); add(en([T]+[round(F((M-1)*C+a0-T,M-1))]*(M-1)))
    try:
        for it in range(60):
            bad=t.dual()
            if bad is not None: return lid,'I',t.bas[bad],[n for n,x in zip(t.nb,t.rows[bad]) if x!=0 or n[0]=='w']
            if t.z<=T: return lid,'O',None,[n for n,x in zip(t.nb,t.c) if x!=0 or n[0]=='w']
            w=[t.b[t.bas.index(('w',str(k)))] if ('w',str(k)) in t.bas else F(0) for k in range(M*M)]
            viol=sorted((sum(x*y for x,y in zip(v,w))+v[-1],f) for f,v in val.items() if f not in have); viol=[f for x,f in viol if x<0][:5]
            for f in viol: add(f)
            e=en([round(sum(w[i*M+j] for i in range(M))) for j in range(M)])
            if e in have and not viol: break
            add(e)
    except RuntimeError: pass
    return lid,None,str(float((t.z-T)/T)),None

if __name__=='__main__':
    fn=sys.argv[1]; known={1:F(1),2:F(1)}
    for s in sys.argv[2:]: n,v=s[1:].split('='); known[int(n)]=F(v)
    H,kids,leaves=K.load(fn,known); allj=list(K.jobs(H,kids,leaves,True))
    with mp.Pool(int(os.environ.get('PROCS','8'))) as pool:
        res=pool.map(K.leaf,[j for _,j in allj],64); badj=[x for x,r in zip(allj,res) if r[0]!='ok']; out=pool.map(fix,badj,1)
    new={o[0]:'L %d %s | %s | '%(o[0],o[1],' '.join(o[2]) if o[2] else '-')+' | '.join(' '.join(f) for f in o[3]) for o in out if o[1]}
    lines=open(fn).read().split('\n')
    for i,l in enumerate(lines):
        if l.startswith('L ') and int(l.split()[1]) in new: lines[i]=new[int(l.split()[1])]
    open(fn,'w',newline='\n').write('\n'.join(lines)); print('rejected',len(badj),'repaired',len(new),'left',[(o[0],o[2]) for o in out if not o[1]][:10])
