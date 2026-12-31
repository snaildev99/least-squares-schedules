"""Independent exact checker for the case trees written by bb.cpp. No floating point is used in any decision.

Units: every size is multiplied by the grid G, so all data are integers. W[i][j] >= 0 is the bundle on row i
(best-makespan schedule) and column j (squared-load minimiser). Facts a leaf may use:
  U i    C - R_i >= 0            SR i  R_{i+1} - R_i >= 0      TOP  R_{M-1} - C >= 0
  ALO    R_0 - AL >= 0           AHI   AHI - R_0 >= 0          SC j L_j - L_{j+1} >= 0
  C p q s t 0/1  (p<q, so L_p>=L_q)  d = W(s in col p) - W(t in col q):  0: -d >= 0    1: d - (L_p - L_q) >= 0
  R p q s t 0/1  (p>q, so R_p>=R_q)  the same for rows
  B i 0 v  v - R_i >= 0          B i 1 v  R_i - v >= 0
  Q t.. (lo hi)..   sum((lo+hi) R_i - lo hi) - sum(2 t_j L_j - t_j^2) >= 0, valid when lo<=R_i<=hi on this branch
C, R and B facts must come from the leaf's own path. A leaf closes if nonnegative multipliers turn its facts into
T - L_0 >= 0 (kind O) or into a contradiction (kind I)."""
import sys, multiprocessing as mp
from fractions import Fraction as F

def lin(M): return [0]*(M*M+1)
def addR(v,M,i,f):
    for j in range(M): v[i*M+j]+=f
def addL(v,M,j,f):
    for i in range(M): v[i*M+j]+=f

def fact(tok, H, path, box):
    M,C,T,AL,AH=H; v=lin(M); k=tok[0]; a=[int(x) for x in tok[1:]]
    # argument count and index range of every fact (a negative index would silently wrap round)
    size={'w':1,'U':1,'SR':1,'SC':1,'TOP':0,'ALO':0,'AHI':0,'C':5,'R':5,'B':3,'Q':3*M}
    if k not in size or len(a)!=size[k]: raise ValueError('malformed fact')
    top={'w':M*M,'U':M,'SR':M-1,'SC':M-1,'B':M}.get(k)
    if top is not None and not 0<=a[0]<top: raise ValueError('index out of range')
    if k in ('C','R') and not (0<=a[2]<1<<M and 0<=a[3]<1<<M): raise ValueError('mask out of range')
    if k=='B' and a[1] not in (0,1): raise ValueError('bad side')
    if k=='w': v[a[0]]=1
    elif k=='U': addR(v,M,a[0],-1); v[-1]=C
    elif k=='SR': addR(v,M,a[0]+1,1); addR(v,M,a[0],-1)
    elif k=='TOP': addR(v,M,M-1,1); v[-1]=-C
    elif k=='ALO': addR(v,M,0,1); v[-1]=-AL
    elif k=='AHI': addR(v,M,0,-1); v[-1]=AH
    elif k=='SC': addL(v,M,a[0],1); addL(v,M,a[0]+1,-1)
    elif k in ('C','R'):
        if tuple(tok) not in path: raise ValueError('fact not on path')
        p,q,s,t,side=a
        if not (0<=p<M and 0<=q<M and (p<q if k=='C' else p>q) and side in (0,1)): raise ValueError('bad pair')
        sg=1 if side else -1
        for b in range(M):
            if s>>b&1: v[b*M+p if k=='C' else p*M+b]+=sg
            if t>>b&1: v[b*M+q if k=='C' else q*M+b]-=sg
        if side: (addL if k=='C' else addR)(v,M,p,-1); (addL if k=='C' else addR)(v,M,q,1)
    elif k=='B':
        if tuple(tok) not in path: raise ValueError('fact not on path')
        i,side,x=a; addR(v,M,i,1 if side else -1); v[-1]=-x if side else x
    elif k=='Q':
        t,lh=a[:M],a[M:]
        if len(lh)!=2*M: raise ValueError('bad Q')
        for j in range(M): addL(v,M,j,-2*t[j]); v[-1]+=t[j]**2
        for i in range(M):
            lo,hi=lh[2*i],lh[2*i+1]
            if not (lo<=box[i][0] and box[i][1]<=hi): raise ValueError('box not implied')
            addR(v,M,i,lo+hi); v[-1]-=lo*hi
    else: raise ValueError('unknown fact')
    return v

def solve(rows, rhs):
    """one exact solution of rows*x=rhs (free unknowns 0), or None"""
    n=len(rows[0]) if rows else 0; A=[[F(x) for x in r]+[F(b)] for r,b in zip(rows,rhs)]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(A)) if A[i][c]!=0),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; inv=1/A[r][c]; A[r]=[x*inv for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0:
                f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[r])]
        piv.append(c); r+=1
    if any(A[i][n]!=0 for i in range(r,len(A))): return None
    x=[F(0)]*n
    for i,c in enumerate(piv): x[c]=A[i][n]
    return x

def leaf(job):
    H,kind,extra,facts,conds=job; M,C,T,AL,AH=H; N=M*M
    try:
        path=set(conds); box=[[AL,C] for _ in range(M)]; box[M-1]=[C,C]; box[0][1]=min(C,AH)
        for c in conds:
            if c[0]=='B':
                i,s,x=int(c[1]),int(c[2]),int(c[3])
                if s: box[i][0]=max(box[i][0],x)
                else: box[i][1]=min(box[i][1],x)
        free={int(f[1]) for f in facts if f[0]=='w'}; use=[f for f in facts if f[0]!='w']
        V=[fact(f,H,path,box) for f in use]
        goal=lin(M)                                   # goal - sum(lam*V) must have nonnegative coefficients
        if kind=='O': addL(goal,M,0,-1); goal[-1]=T; base=goal
        else:
            e=fact(extra,H,path,box); base=[-x for x in e]   # sum(lam V)+e  <= negative constant
        eq=[k for k in range(N) if k not in free]
        lam=solve([[v[k] for v in V] for k in eq],[base[k] for k in eq])
        if lam is None: return 'inconsistent',None
        if any(l<0 for l in lam): return 'negative multiplier',None
        P=[F(b)-sum(l*v[k] for l,v in zip(lam,V)) for k,b in enumerate(base)]
        if any(x<0 for x in P[:N]): return 'negative coefficient',None
        if kind=='O': return ('ok',P[-1]) if P[-1]>=0 else ('bound exceeds target',P[-1])
        return ('ok',None) if P[-1]>0 else ('no contradiction',P[-1])
    except Exception as ex: return 'error: '+str(ex),None

def load(fn):
    kids={}; leaves={}; H=None
    for line in open(fn):
        p=line.rstrip('\n').split(' | '); h=p[0].split()
        if h[0]=='H':
            if H is not None: raise SystemExit('second header')
            M,G=int(h[1]),int(h[2]); vals=[F(x)*G for x in h[3:7]]
            if any(x.denominator!=1 for x in vals): raise SystemExit('header not on grid')
            H=(M,)+tuple(int(x) for x in vals)
        elif h[0]=='N':
            if int(h[1]) in kids: raise SystemExit('duplicate node')
            kids[int(h[1])]=(int(h[2]),tuple(h[3:]))
        elif h[0]=='L':
            if int(h[1]) in leaves: raise SystemExit('duplicate leaf')
            if h[2] not in ('O','I'): raise SystemExit('unknown leaf kind')
            leaves[int(h[1])]=(h[2],None if p[1].strip()=='-' else p[1].split(),[x.split() for x in p[2:]])
        else: raise SystemExit('unknown record')
    if H is None: raise SystemExit('no header')
    return H,kids,leaves

def jobs(H,kids,leaves):
    seen=0; st=[(0,())]; done=set()
    while st:
        n,conds=st.pop(); seen+=1
        if n in done: raise SystemExit('not a tree')
        done.add(n)
        if n in leaves:
            if n in kids: raise SystemExit('node is both')
            yield (H,)+leaves[n]+(conds,); continue
        if n not in kids: raise SystemExit(f'case {n} is missing: tree not exhaustive')
        a,c=kids[n]
        if c[0]=='B':
            if not (len(c)==4 and c[2]=='0' and 0<=int(c[1])<H[0]): raise SystemExit('bad split')
            other=('B',c[1],'1',c[3])
        else:
            if not (c[0] in ('C','R') and len(c)==6 and c[5]=='0'): raise SystemExit('bad split')
            other=c[:5]+('1',)
        st+= [(a,conds+(c,)),(a+1,conds+(other,))]
    if seen!=len(kids)+len(leaves): raise SystemExit('unreachable records')

def run(fn,procs=8):
    H,kids,leaves=load(fn); res={}; tight=0; todo=list(jobs(H,kids,leaves))   # exhaustiveness is checked first
    with mp.Pool(procs) as pool:
        for msg,b in pool.imap_unordered(leaf,todo,64):
            res[msg]=res.get(msg,0)+1; tight+= (msg=='ok' and b==0)
    good=set(res)=={'ok'}
    print('ok ' if good else 'BAD',fn,'(M,C,T,AL,AH)=',H,'splits',len(kids),'final cases',len(leaves),'exactly tight',tight,res,flush=True)
    return good,H

def theorem(M,num,den,files):
    """T/C = num/den for M machines, with the files together covering 0 <= R_0 <= C"""
    ok=True; reach=F(0); parts=[]
    for f in files:
        g,H=run(f); ok&=g; m,C,T,AL,AH=H
        if m!=M or C<=0 or F(T,C)!=F(num,den): print('wrong theorem in header of',f); ok=False
        parts.append((F(AL,C),F(AH,C)))
    for lo,hi in sorted(parts):
        if lo>reach: ok=False; print('gap in R_0 after',reach)
        reach=max(reach,hi)
    if reach<1 or not parts: ok=False; print('R_0 range not covered')
    print(f"{'VERIFIED' if ok else 'NOT VERIFIED'}: {M} machines, ratio <= {num}/{den}")
    return ok

if __name__=='__main__':
    if len(sys.argv)<4: raise SystemExit('usage: check.py MACHINES NUM/DEN certificate...')
    n,d=sys.argv[2].split('/'); sys.exit(0 if theorem(int(sys.argv[1]),int(n),int(d),sys.argv[3:]) else 1)
