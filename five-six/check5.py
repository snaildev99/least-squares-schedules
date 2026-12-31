"""Exact checker for the case trees written by bb5.cpp. No floating point is used in any decision.

usage: check5.py MACHINES NUM/DEN certificate [r3=13/12 r4=10/9 ...]     (r_n: proved bounds for fewer machines; r1=r2=1)

Setting. Best makespan C, target T. y: least sum of squares among schedules with makespan <= C (rows).  x: global minimiser
of the sum of squares (columns), column 0 = its largest load X.  W[i][j] >= 0 = total size of the jobs on machine i of y and
machine j of x.  R_i row sums, L_j column sums. The tree refutes X > T; every fact below holds for x,y under that assumption.
All sizes are integers after multiplying by the grid G. A set of cells is a bit mask, cell (i,j) = bit i*M+j.

Facts valid everywhere
  w c          W_c >= 0
  U i          C - R_i >= 0
  S 2 i        R_i - R_0 >= 0        (i>=1) machine 0 of y has least load
  S 3 j        L_0 - L_j >= 0        (j>=1) column 0 is the peak
  S 4 i        W[i][0] - W[i+1][0] >= 0   (1<=i<=M-2) the other rows are numbered by their peak cell
  S 5 j        W[1][j] - W[1][j+1] >= 0   (1<=j<=M-2) then the other columns are numbered by their cell in row 1
  K i j        L_j - W[i][0] >= 0    (j>=1) else moving the rest of the peak column (positive, as X>C>=R_i) to column j helps
  V n          c0 C - cx X - ca R_0 - cs sum(R) >= 0 with (c0,cx,ca,cs) = VT[M][n]   (proof in RESULT.md, constants re-proved by vtable())
  D J s        n*..: r_n * (cells in rows s, columns J) - X >= 0 ; J contains column 0, n=|J|<M, |s|=M-n+1, r_n*C <= T.
               x restricted to columns J is optimal for those jobs on n machines; merging rows s gives an n-machine schedule
  E J t.. (mask lo hi)..   sum((lo+hi)Z_k - lo hi) - sum_{j in J}(2 t_j L_j - t_j^2) >= 0, masks = a partition of the cells of
               columns J into |J| groups (another assignment), valid when lo<=Z_k<=hi on this branch
Facts valid on a branch (must come from the path)
  C p q s t 0/1  d = W(rows s, column p) - W(rows t, column q):  0: -d >= 0   1: d - (L_p - L_q) >= 0
  R p q s t 0/1  the same with rows and columns exchanged (y)
  B mask 0/1 v   v - Z(mask) >= 0  /  Z(mask) - v >= 0
  Z c 0          -W_c >= 0           Z c 1 (meaning W_c > 0) gives no inequality itself but licenses
  W c 0 q        W_c - (L_j - L_q) >= 0    and    W c 1 q     W_c - (R_i - R_q) >= 0      for c=(i,j)
  T 0 i k        W[i][k] - W[i+1][k] >= 0   (k>=1, i>k)   if cells (i,h),(i+1,h), 0<=h<k, are known to be zero
  T 1 j k        W[k][j] - W[k][j+1] >= 0   (k>=2, j>=k)  if cells (h,j),(h,j+1), 1<=h<k, are known to be zero
                 known zero: Z c 0 on the path, or below/right of a known zero in one of the S 4, S 5, T orders (justified in RESULT.md)
  P J g1..gn k   r_n * Z(g_k) - X >= 0 ; g = partition of the cells of columns J into n=|J| groups; one child for each k.
                 For n=M the inequality is Z(g_k) - C >= 0 instead: no schedule of all jobs has makespan below C
A final case closes if nonnegative multipliers turn its facts into T - X >= 0 (kind O) or a contradiction (kind I)."""
import os, sys, multiprocessing as mp
from fractions import Fraction as F

class Bad(Exception): pass
def need(c,msg):
    if not c: raise Bad(msg)
def cells(M,m):
    need(0<=m<1<<(M*M),'mask out of range'); return [c for c in range(M*M) if m>>c&1]
def rowmask(M,i): return ((1<<M)-1)<<(M*i)
def colcells(M,J): return sum(1<<(i*M+j) for i in range(M) for j in range(M) if J>>j&1)
def addR(v,M,i,f):
    for j in range(M): v[i*M+j]+=f
def addL(v,M,j,f):
    for i in range(M): v[i*M+j]+=f
def addZ(v,M,m,f):
    for c in cells(M,m): v[c]+=f
def ratio(H,n):
    M,C,T,r=H; need(1<=n<M and n in r,'no bound known for that many machines'); need(r[n]*C<=T,'r_n*C > T'); return r[n]
def partition(M,J,Z):
    need(0<J<1<<M and len(Z)==bin(J).count('1'),'bad group count'); u=0
    for z in Z:
        need(0<=z<1<<(M*M) and u&z==0,'groups overlap'); u|=z
    need(u==colcells(M,J),'groups do not cover the columns')

VT={3:[(4,3,1,0),(6,3,0,1)],4:[(3,2,1,0),(12,4,0,2),(1101,1000,633,-133)],
    5:[(8,5,3,0),(20,5,0,3),(76,50,31,-1),(49,50,49,-10),(31,50,76,-19)],
    6:[(35,18,11,1),(30,6,0,4),(13094,10000,9268,-1029),(9261,10000,13103,-2307),(6125,10000,19375,-3875)]}
def vtable(M,c0,cx,ca,cs,seen=set()):
    """exact proof that c0 U - cx X - ca a - cs sum(R) >= 0 for a=min R, U=max R and X the peak of a schedule with no larger sum of
    squares. X <= f(R) = mean + sqrt((M-1)/M) |R-mean| (Cauchy-Schwarz), f is convex, commutes with translation and scaling, and the
    left side vanishes on equal loads, so it is enough to look at R in {0,1}^M with k ones, 0<k<M (a=0, U=1)."""
    if (M,c0,cx,ca,cs) in seen: return
    need(cx>0 and c0>0 and c0==cx+ca+cs*M,'V: not translation invariant')
    for k in range(1,M):
        d=F(c0-cs*k,cx)-F(k,M); need(d>=0 and d*d*M/(M-1)>=k-F(k*k,M),'V: vertex test fails')
    seen.add((M,c0,cx,ca,cs))

def boxes(H,path):
    M,C,T,r=H; box={}
    for c in path:
        if c[0]=='B':
            m,s,x=int(c[1]),int(c[2]),int(c[3]); lo,hi=box.get(m,(0,M*C)); box[m]=(max(lo,x),hi) if s else (lo,min(hi,x))
    return box
def bounds(H,box,m):
    M,C,T,r=H; lo,hi=box.get(m,(0,M*C))
    if any(m==rowmask(M,i) for i in range(M)):
        hi=min(hi,C); lo=max(lo,box.get(rowmask(M,0),(0,0))[0])          # R_i <= C and R_i >= R_0
    return lo,hi

def lic(M,z,sq,i,k): return all(((h*M+i+d) if sq else ((i+d)*M+h)) in z for h in range(sq,k) for d in (0,1))
def pair(M,sq,i,k): return (k*M+i,k*M+i+1) if sq else (i*M+k,(i+1)*M+k)
def order(M): return [(sq,i,k) for sq in (0,1) for k in range(sq,M) for i in range(max(1,k if sq else k+1),M-1)]
def zeros(M,path):
    z={int(c[1]) for c in path if c[0]=='Z' and c[2]=='0'}; go=True
    while go:
        go=False
        for sq,i,k in order(M):
            a,b=pair(M,sq,i,k)
            if a in z and b not in z and lic(M,z,sq,i,k): z.add(b); go=True
    return z

def fact(tok,H,path,box):
    """coefficients (cells..., constant) of a fact, or raise"""
    M,C,T,r=H; N=M*M; v=[0]*(N+1); k=tok[0]; a=[int(x) for x in tok[1:]]
    size={'w':1,'U':1,'S':2,'K':2,'V':1,'D':2,'C':5,'R':5,'B':3,'Z':2,'W':3,'T':3}
    if k in size: need(len(a)==size[k],'malformed fact')
    if k in 'CRBP' or k=='Z': need(tuple(tok) in path,'fact not on path')
    if k=='w': need(0<=a[0]<N,'index'); v[a[0]]=1
    elif k=='U': need(0<=a[0]<M,'index'); addR(v,M,a[0],-1); v[N]=C
    elif k=='S':
        t,i=a
        if t==2: need(1<=i<M,'index'); addR(v,M,i,1); addR(v,M,0,-1)
        elif t==3: need(1<=i<M,'index'); addL(v,M,0,1); addL(v,M,i,-1)
        elif t==4: need(1<=i<=M-2,'index'); v[i*M]=1; v[(i+1)*M]=-1
        elif t==5: need(1<=i<=M-2,'index'); v[M+i]=1; v[M+i+1]=-1
        else: raise Bad('unknown S')
    elif k=='K': i,j=a; need(0<=i<M and 1<=j<M,'index'); addL(v,M,j,1); v[i*M]-=1
    elif k=='V':
        need(M in VT and 0<=a[0]<len(VT[M]),'no such V'); c0,cx,ca,cs=VT[M][a[0]]; vtable(M,c0,cx,ca,cs)
        addL(v,M,0,-cx); addR(v,M,0,-ca); v[N]=c0*C
        for i in range(M): addR(v,M,i,-cs)
    elif k=='D':
        J,s=a; need(0<J<1<<M and J&1 and 0<s<1<<M,'mask'); n=bin(J).count('1'); q=ratio(H,n); need(bin(s).count('1')==M-n+1,'wrong merge')
        for i in range(M):
            for j in range(M):
                if s>>i&1 and J>>j&1: v[i*M+j]+=q
        addL(v,M,0,-1)
    elif k=='E':
        need(a and 0<a[0]<1<<M,'mask'); J=a[0]; cols=[j for j in range(M) if J>>j&1]; n=len(cols); need(len(a)==1+4*n,'malformed E')
        t=a[1:1+n]; g=[a[1+n+3*h:4+n+3*h] for h in range(n)]; partition(M,J,[z[0] for z in g])
        for j,x in zip(cols,t): addL(v,M,j,-2*x); v[N]+=x*x
        for m,lo,hi in g:
            l,h=bounds(H,box,m); need(lo<=l and h<=hi,'box not implied'); addZ(v,M,m,lo+hi); v[N]-=lo*hi
    elif k in ('C','R'):
        p,q,s,t,side=a; need(0<=p<M and 0<=q<M and p!=q and 0<=s<1<<M and 0<=t<1<<M and side in (0,1),'bad pair'); sg=1 if side else -1
        for b in range(M):
            if s>>b&1: v[b*M+p if k=='C' else p*M+b]+=sg
            if t>>b&1: v[b*M+q if k=='C' else q*M+b]-=sg
        if side: ad=addL if k=='C' else addR; ad(v,M,p,-1); ad(v,M,q,1)
    elif k=='B': m,side,x=a; need(side in (0,1),'side'); addZ(v,M,m,1 if side else -1); v[N]=-x if side else x
    elif k=='Z': need(0<=a[0]<N and a[1]==0,'Z 1 is not an inequality'); v[a[0]]=-1
    elif k=='W':
        c,side,q=a; need(0<=c<N and side in (0,1) and 0<=q<M,'index'); need(('Z',str(c),'1') in path,'cell not known positive'); i,j=divmod(c,M)
        need(q!=(i if side else j),'same machine'); v[c]+=1; ad=addR if side else addL; ad(v,M,i if side else j,-1); ad(v,M,q,1)
    elif k=='T':
        sq,i,kk=a; need((sq,i,kk) in order(M) and kk>sq,'index'); need(lic(M,zeros(M,path),sq,i,kk),'tie not known'); x,y=pair(M,sq,i,kk); v[x]=1; v[y]=-1
    elif k=='P':
        need(len(a)>=3,'malformed P'); J,Z,h=a[0],a[1:-1],a[-1]; need(J&1,'P needs the peak'); partition(M,J,Z); need(0<=h<len(Z),'index')
        if len(Z)==M: addZ(v,M,Z[h],1); v[N]=-C
        else: addZ(v,M,Z[h],ratio(H,len(Z))); addL(v,M,0,-1)
    else: raise Bad('unknown fact')
    return v

def children(H,c):
    """the exhaustive list of alternatives whose first member is c"""
    M=H[0]; k=c[0]; a=[int(x) for x in c[1:]]
    if k in ('C','R'): need(len(a)==5 and a[4]==0,'bad split'); out=[c,c[:5]+('1',)]
    elif k=='B': need(len(a)==3 and a[1]==0,'bad split'); cells(M,a[0]); out=[c,(c[0],c[1],'1',c[3])]
    elif k=='Z': need(len(a)==2 and a[1]==0 and 0<=a[0]<M*M,'bad split'); return [c,(c[0],c[1],'1')]
    elif k=='P': need(len(a)>=3 and a[-1]==0,'bad split'); out=[c[:-1]+(str(h),) for h in range(len(a)-2)]
    else: raise Bad('unknown split')
    for f in out: fact(f,H,{f},{})                       # validates every index, mask and partition
    return out

def solve(rows,rhs):
    n=len(rows[0]) if rows else 0; A=[[F(x) for x in r]+[F(b)] for r,b in zip(rows,rhs)]; piv=[]; r=0; free=list(range(len(A)))
    for c in range(n):
        p=min((i for i in range(r,len(A)) if A[i][c]!=0),key=lambda i:sum(x!=0 for x in A[i]),default=None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; inv=1/A[r][c]; A[r]=[x*inv if x else x for x in A[r]]; pr=A[r]; nz=[j for j,x in enumerate(pr) if x]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0:
                f=A[i][c]; Ai=A[i]
                for j in nz: Ai[j]-=f*pr[j]
        piv.append(c); r+=1
    if any(A[i][n]!=0 for i in range(r,len(A))): return None
    x=[F(0)]*n
    for i,c in enumerate(piv): x[c]=A[i][n]
    return x

def leaf(job):
    H,kind,extra,facts,conds=job; M,C,T,r=H; N=M*M
    try:
        path=set(conds); box=boxes(H,conds); need(kind in ('O','I') and (kind=='I')==(extra is not None),'leaf kind')
        free=set()
        for f in facts:
            if f[0]=='w': fact(f,H,path,box); free.add(int(f[1]))
        V=[fact(f,H,path,box) for f in facts if f[0]!='w']; base=[0]*(N+1)
        if kind=='O': addL(base,M,0,-1); base[N]=T
        else: base=[-x for x in fact(extra,H,path,box)]
        eq=[k for k in range(N) if k not in free]; lam=solve([[v[k] for v in V] for k in eq],[base[k] for k in eq]) if V else []
        if lam is None: return 'inconsistent',None
        if any(l<0 for l in lam): return 'negative multiplier',None
        # base - sum lam*V must have coefficients >= 0 on every cell and a constant >= 0 (O) or > 0 (I); recomputed from scratch
        P=[F(b)-sum(l*v[k] for l,v in zip(lam,V)) for k,b in enumerate(base)]
        if any(x<0 for x in P[:N]): return 'negative coefficient',None
        if kind=='O': return ('ok',P[N]) if P[N]>=0 else ('bound exceeds target',P[N])
        return ('ok',None) if P[N]>0 else ('no contradiction',P[N])
    except (Bad,ValueError,IndexError) as ex: return 'error: '+str(ex),None

def load(fn,known):
    kids={}; leaves={}; H=None; assume=[]
    for line in open(fn):
        p=line.rstrip('\n').split(' | '); h=p[0].split()
        if h[0]=='H':
            need(H is None and len(h)==6 and h[5]=='1','header'); M,G,C,T=map(int,h[1:5]); need(M>=3 and 0<C<=T,'header'); H=(M,C,T,known)
        elif h[0]=='A': need(H is not None and not kids and not leaves and len(h)==4 and h[1]=='Z' and h[3] in '01' and 0<=int(h[2])<M*M,'bad assumption'); assume.append(tuple(h[1:]))   # this file treats one region
        elif h[0]=='N': need(int(h[1]) not in kids,'duplicate node'); kids[int(h[1])]=(int(h[2]),tuple(h[3:]))
        elif h[0]=='L': need(int(h[1]) not in leaves and len(h)==3 and len(p)>=2,'duplicate or malformed leaf'); leaves[int(h[1])]=(h[2],None if p[1].strip()=='-' else tuple(p[1].split()),[tuple(x.split()) for x in p[2:]])
        else: raise Bad('unknown record')
    need(H is not None,'no header'); kids['A']=tuple(assume); return H,kids,leaves

def jobs(H,kids,leaves,ids=False):
    st=[(0,kids.pop('A'))]; done=set()
    while st:
        n,conds=st.pop(); need(n not in done,'not a tree'); done.add(n)
        if n in leaves: need(n not in kids,'node is both'); yield (n,(H,)+leaves[n]+(conds,)) if ids else (H,)+leaves[n]+(conds,); continue
        need(n in kids,f'case {n} is missing: tree not exhaustive'); a,c=kids[n]
        for i,f in enumerate(children(H,c)): st.append((a+i,conds+(f,)))
    need(len(done)==len(kids)+len(leaves),'unreachable records')

def verify(M,num,den,fn,known,procs):
    H,kids,leaves=load(fn,known); need(H[0]==M and F(H[2],H[1])==F(num,den),'header proves a different statement')
    reg=kids['A']; todo=list(jobs(H,kids,leaves)); res={}; tight=0
    with mp.Pool(procs) as pool:
        for msg,b in pool.imap_unordered(leaf,todo,64): res[msg]=res.get(msg,0)+1; tight+=(msg=='ok' and b==0)
    ok=set(res)=={'ok'}
    print(fn,'splits',len(kids),'final cases',len(leaves),'exactly tight',tight,res)
    print(('VERIFIED' if ok else 'NOT VERIFIED')+f': {M} machines, ratio <= {num}/{den}, assuming',', '.join(f'R_{n}<={v}' for n,v in sorted(known.items()) if n>2) or 'nothing',*(['ONLY FOR THE REGION',' '.join('cell %s %s'%(c[1],'positive' if c[2]=='1' else 'zero') for c in reg)] if reg else [])); return ok

if __name__=='__main__':
    if len(sys.argv)<4: raise SystemExit(__doc__)
    known={1:F(1),2:F(1)}
    procs=int(os.environ.get('PROCS','8'))
    for s in sys.argv[4:]: n,v=s[1:].split('='); known[int(n)]=F(v)
    n,d=sys.argv[2].split('/')
    try: ok=verify(int(sys.argv[1]),int(n),int(d),sys.argv[3],known,procs)
    except Bad as ex: print('NOT VERIFIED:',ex); ok=False
    sys.exit(0 if ok else 1)
