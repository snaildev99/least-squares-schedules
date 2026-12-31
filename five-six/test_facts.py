"""Control: evaluate every fact type and every split of check5.py on real optimal pairs (x,y) of random integer instances."""
import sys, random, time
from fractions import Fraction as F
from concurrent.futures import ProcessPoolExecutor
import check5 as K
KN={1:F(1),2:F(1),3:F(13,12),4:F(10,9),5:F(9,8)}
EX={3:[9,6,6,4,4,4],4:[7,5,5,4,4,3,3,3],5:[19,14,14,12,12,10,10,8,8,8],6:[12,9,9,8,8,7,7,6,6,5,5,5]}
def allbest(p,M,cap=None):
    """all optimal assignments (up to machine order) for the sum of squares under a cap"""
    p=sorted(p,reverse=True); best=[10**18,[]]; l=[0]*M; a=[0]*len(p); suf=[0]*(len(p)+1)
    for i in range(len(p)-1,-1,-1): suf[i]=suf[i+1]+p[i]
    def lb(i):
        s=sorted(l); r=suf[i]; acc=s[0]; k=1
        while k<M and s[k]*k-acc<r: acc+=s[k]; k+=1
        return F((acc+r)**2,k)+sum(x*x for x in s[k:])
    def go(i):
        if lb(i)>best[0]: return
        if i==len(p):
            q=sum(x*x for x in l)
            if q<best[0]: best[0]=q; best[1]=[]
            if len(best[1])<200: best[1].append(a[:])
            return
        seen=set()
        for j in sorted(range(M),key=lambda j:l[j]):
            if l[j] in seen or (cap and l[j]+p[i]>cap): continue
            seen.add(l[j]); l[j]+=p[i]; a[i]=j; go(i+1); l[j]-=p[i]
    go(0); return p,best[0],best[1]
def makespan(p,M):
    lo=max(max(p),-(-sum(p)//M))
    p=sorted(p,reverse=True)
    def fit(c):
        l=[0]*M
        def go(i):
            if i==len(p): return True
            seen=set()
            for j in range(M):
                if l[j] in seen or l[j]+p[i]>c: continue
                seen.add(l[j]); l[j]+=p[i]
                if go(i+1): return True
                l[j]-=p[i]
            return False
        return go(0)
    while not fit(lo): lo+=1
    return lo
def one(args):
    M,seed,secs=args; rnd=random.Random(seed); t0=time.time(); st=dict(inst=0,pairs=0,over=0,facts=0,splits=0); mx=F(0); bad=[]; G=60
    while time.time()-t0<secs and not bad:
        if st['inst']==0: p=EX[M][:]
        elif rnd.random()<.75: p=[max(1,x*rnd.choice((1,1,2))+rnd.randint(-2,2)) if rnd.random()<.7 else x for x in EX[M]]; p=[x for x in p]; p+= [rnd.randint(1,4)] if rnd.random()<.3 else []
        else: p=[rnd.randint(1,20) for _ in range(rnd.randint(M+1,min(2*M+1,11)))]
        C=makespan(p,M); q,_,xs=allbest(p,M); _,_,ys=allbest(p,M,C); st['inst']+=1
        def peak(a): return max(sum(q[i] for i in range(len(q)) if a[i]==j) for j in range(M))
        x=max(xs,key=peak); X=peak(x); mx=max(mx,F(X,C))
        if X<=C and rnd.random()<.8: continue
        for y in rnd.sample(ys,min(2,len(ys))):
            W=[[0]*M for _ in range(M)]
            for i in range(len(q)): W[y[i]][x[i]]+=q[i]*G
            W.sort(key=sum); cols=sorted(range(M),key=lambda j:-sum(r[j] for r in W)); W=[[r[j] for j in cols] for r in W]
            W[1:]=sorted(W[1:],key=lambda r:-r[0]); cols=[0]+sorted(range(1,M),key=lambda j:-W[1][j]); W=[[r[j] for j in cols] for r in W]
            for k in range(1,M):            # refine ties exactly as in RESULT.md: rows by column k, then columns by row k+1
                z=[i for i in range(k+1,M) if not any(W[i][:k])]; rs=sorted((W[i] for i in z),key=lambda r:-r[k])
                for i,rr in zip(z,rs): W[i]=rr
                if k+1<M:
                    z=[j for j in range(k+1,M) if not any(W[h][j] for h in range(1,k+1))]; cs=sorted(z,key=lambda j:-W[k+1][j]); o=list(range(M))
                    for j,c in zip(z,cs): o[j]=c
                    W=[[r[j] for j in o] for r in W]
            w=[c for r in W for c in r]; T=X*G-1; H=(M,C*G,T,KN); st['pairs']+=1; st['over']+=X>C
            def ev(f,path=(),box={}): return sum(a*b for a,b in zip(K.fact(f,H,set(path),box),w+[1]))
            def chk(f,path=(),box={}):
                st['facts']+=1
                if ev(f,path,box)<0: bad.append((p,W,f))
            s=str
            for i in range(M): chk(('U',s(i)))
            for i in range(1,M): chk(('S','2',s(i))); chk(('S','3',s(i)))
            for i in range(1,M-1): chk(('S','4',s(i))); chk(('S','5',s(i)))
            [chk(('V',s(n))) for n in range(len(K.VT[M]))]
            if X>C:
                for i in range(M):
                    for j in range(1,M): chk(('K',s(i),s(j)))
                for J in range(1,(1<<M)-1,2):
                    n=bin(J).count('1')
                    if n>=2 and KN[n]*C*G<=T:
                        for z in range(1<<M):
                            if bin(z).count('1')==M-n+1: chk(('D',s(J),s(z)))
            for c in range(M*M):
                if w[c]:
                    i,j=divmod(c,M); pa=(('Z',s(c),'1'),)
                    for u in range(M):
                        if u!=j: chk(('W',s(c),'0',s(u)),pa)
                        if u!=i: chk(('W',s(c),'1',s(u)),pa)
            for sq,i,k in K.order(M):       # tie-breaking orders, licensed by the true zeros
                pa=[('Z',s(c),'0') for c in range(M*M) if not w[c]]; z=K.zeros(M,pa)
                if any(w[c] for c in z): bad.append((p,W,'zeros'))
                if k>sq and K.lic(M,z,sq,i,k): chk(('T',s(sq),s(i),s(k)),pa); st['ties']=st.get('ties',0)+1
            for _ in range(300):    # splits: some alternative must hold
                a,b=rnd.sample(range(M),2); c=(rnd.choice('CR'),s(a),s(b),s(rnd.randrange(1<<M)),s(rnd.randrange(1<<M)),'0'); st['splits']+=1
                if all(ev(f,(f,))<0 for f in K.children(H,c)): bad.append((p,W,c))
            for _ in range(60):
                J=rnd.randrange(1,1<<M); n=bin(J).count('1'); Z=[0]*n
                for c in range(M*M):
                    if J>>(c%M)&1: Z[rnd.randrange(n)]|=1<<c
                if rnd.random()<.3 and J==(1<<M)-1: Z=[K.rowmask(M,i) for i in range(M)]
                box=[]; path=[]
                for z in Z:
                    v=sum(w[c] for c in range(M*M) if z>>c&1); lo=max(0,v-rnd.randint(0,300)); hi=v+rnd.randint(0,300); path+=[('B',s(z),'1',s(lo)),('B',s(z),'0',s(hi))]; box.append((z,lo,hi))
                L=[sum(w[i*M+j] for i in range(M))+rnd.randint(-200,200) for j in range(M) if J>>j&1]; bx=K.boxes(H,path)
                chk(('E',s(J))+tuple(map(s,L))+tuple(s(v) for z in box for v in (z[0],min(z[1],K.bounds(H,bx,z[0])[0]),max(z[2],K.bounds(H,bx,z[0])[1]))),path,bx)
                if n==M or (J&1 and n<M and KN[n]*C*G<=T):
                    st['splits']+=1; c=('P',s(J))+tuple(map(s,Z))+('0',)
                    if all(ev(f,(f,))<0 for f in K.children(H,c)): bad.append((p,W,c))
    return M,st,mx,bad[:2]
if __name__=='__main__':
    secs=float(sys.argv[1]); procs=int(sys.argv[2]); js=[(M,s,secs) for s in range(1,int(sys.argv[3])+1) for M in (3,4,5,6)]
    with ProcessPoolExecutor(procs) as ex:
        tot={}
        for M,st,mx,bad in ex.map(one,js):
            t=tot.setdefault(M,[{},F(0),[]]); t[1]=max(t[1],mx); t[2]+=bad
            for k,v in st.items(): t[0][k]=t[0].get(k,0)+v
        for M,(st,mx,bad) in sorted(tot.items()): print(M,'machines',st,'largest ratio seen',mx,'FALSE FACTS '+str(bad) if bad else 'no false fact')
