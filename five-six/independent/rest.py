# exact rational LP for leftover cases (own second implementation of the facts, M=6). Listed facts + all W_c>=0
import sys,re
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
M=6;N=36;C=983040;T=1114112
r={1:(1,1),2:(1,1),3:(13,12),4:(10,9),5:(9,8)}
VT=[(35,18,11,1),(30,6,0,4),(13094,10000,9268,-1029),(9261,10000,13103,-2307),(6125,10000,19375,-3875)]
cells=lambda rows,cols:[i*M+j for i in range(M) if rows>>i&1 for j in range(M) if cols>>j&1]
def zeroset(path):
    z={int(p.split()[1]) for p in path if p[0]=='Z' and p.split()[2]=='0'}
    I=lambda i,j:i*M+j
    ch=True
    while ch:
        n=len(z)
        for i in range(1,M-1):
            for k in range(0,i):
                if all(I(i,h) in z and I(i+1,h) in z for h in range(k)) and I(i,k) in z: z.add(I(i+1,k))
        for k in range(1,M):
            for j in range(k,M-1):
                if all(I(h,j) in z and I(h,j+1) in z for h in range(1,k)) and I(k,j) in z: z.add(I(k,j+1))
        ch=len(z)!=n
    return z
def fact(s,path,z):
    v=s.split();ty=v[0];v=list(map(int,v[1:]));a=[Fr(0)]*N;c=Fr(0)
    def add(cs,k):
        for x in cs:a[x]+=k
    row=lambda i:cells(1<<i,63); col=lambda j:cells(63,1<<j)
    if ty=='w':add([v[0]],1)
    elif ty=='U':add(row(v[0]),-1);c=Fr(C)
    elif ty=='S':
        k,i=v
        if k==2:assert 1<=i<=5;add(row(i),1);add(row(0),-1)
        elif k==3:assert 1<=i<=5;add(col(0),1);add(col(i),-1)
        elif k==4:assert 1<=i<=4;add([i*M],1);add([i*M+M],-1)
        else:assert k==5 and 1<=i<=4;add([M+i],1);add([M+i+1],-1)
    elif ty=='K':assert v[1]>=1;add(col(v[1]),1);add([v[0]*M],-1)
    elif ty=='V':
        q=VT[v[0]];c=Fr(q[0]*C);add(col(0),-q[1]);add(row(0),-q[2]);add(range(N),-q[3])
    elif ty=='D':
        n=bin(v[0]).count('1');assert v[0]&1 and n<M and bin(v[1]).count('1')==M-n+1;add(cells(v[1],v[0]),r[n][0]);add(col(0),-r[n][1])
    elif ty in'CR':
        assert s in path,s
        p,q,x,y,sd=v;g=(lambda rs,p:cells(rs,1<<p)) if ty=='C' else (lambda cs,p:cells(1<<p,cs)); L=col if ty=='C' else row
        sg=1 if sd else -1;add(g(x,p),sg);add(g(y,q),-sg)
        if sd:add(L(p),-1);add(L(q),1)
    elif ty=='B':assert s in path,s;sg=1 if v[1] else -1;add([i for i in range(N) if v[0]>>i&1],sg);c=Fr(-sg*v[2])
    elif ty=='Z':assert v[1]==0 and v[0] in z,s;add([v[0]],-1)
    elif ty=='W':
        assert "Z %d 1"%v[0] in path,s;i,j=divmod(v[0],M);add([v[0]],1);L=row if v[1] else col;add(L(i if v[1] else j),-1);add(L(v[2]),1)
    elif ty=='T':
        k0,i,k=v
        if k0==0:assert 1<=k<i<=M-2 and all(i*M+h in z and i*M+M+h in z for h in range(k)),s;add([i*M+k],1);add([i*M+M+k],-1)
        else:assert 2<=k<=i<=M-2 and all(h*M+i in z and h*M+i+1 in z for h in range(1,k)),s;add([k*M+i],1);add([k*M+i+1],-1)
    elif ty=='P':
        assert s in path,s;n=bin(v[0]).count('1');g=[i for i in range(N) if v[1+v[-1]]>>i&1]
        if n==M:add(g,1);c=Fr(-C)
        else:add(g,r[n][0]);add(col(0),-r[n][1])
    elif ty=='E':
        J=[j for j in range(M) if v[0]>>j&1];n=len(J);t=v[1:1+n];g=v[1+n:];assert len(g)==3*n;u=0
        for j,x in zip(J,t):add(col(j),-2*x);c+=x*x
        lowR0=max([0]+[int(p.split()[3]) for p in path if p.startswith("B 63 1 ")])
        for k in range(n):
            m,lo,hi=g[3*k:3*k+3];assert u&m==0;u|=m;add([i for i in range(N) if m>>i&1],lo+hi);c-=lo*hi
            iswhole=[i for i in range(M) if m==63<<(6*i)]
            lb=[lowR0 if iswhole else 0]+[int(p.split()[3]) for p in path if p.startswith("B %d 1 "%m)]
            ub=([C] if any(m&~(63<<(6*i))==0 for i in range(M)) else [])+[int(p.split()[3]) for p in path if p.startswith("B %d 0 "%m)]
            assert lo<=max(lb) and ub and hi>=min(ub),("Ebound",s)
        assert u==sum(1<<x for x in cells(63,v[0]))
    else:raise Exception(s)
    return a,c
def solve(facts,kind,extra,path,farkas=False):
    z=zeroset(path);F=[fact(f,path,z) for f in facts if f[0]!='w'];
    if kind=='O':t=[Fr(1 if i%M==0 else 0) for i in range(N)];t0=Fr(-T)
    else:t,t0=fact(extra,path,z)
    if farkas:t=[Fr(0)]*N;t0=Fr(0)
    NR=N+farkas
    n=len(F);sc=[max(abs(x) for x in f[0]) for f in F]
    A=np.array([[float(F[k][0][i]/sc[k]) for k in range(n)]+[1.0 if q==i else 0. for q in range(N)] for i in range(N)]);b=np.array([float(-x) for x in t])
    if farkas:A=np.vstack([A,np.ones(n+N)]);b=np.append(b,1.0)
    c=np.array([float(f[1]/s/C) for f,s in zip(F,sc)]+[0.]*N)
    R=linprog(c,A_eq=A,b_eq=b,bounds=(0,None),method='highs-ds',options=dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10))
    if R.status==3 and not farkas:return solve(facts,kind,extra,path,True)
    if R.status!=0:return None,"lp status %d"%R.status
    # exact basis: take support, complete by exact elimination in order of size
    order=sorted(range(n+N),key=lambda k:-float(R.x[k]))
    col=lambda k:[F[k][0][i]/sc[k] for i in range(N)] if k<n else [Fr(int(i==k-n)) for i in range(N)]
    # Gauss-Jordan
    cs=[col(k) for k in order];aug=[[c1[i] for c1 in cs]+[-t[i]] for i in range(N)]+([[Fr(1)]*(n+N)+[Fr(1)]] if farkas else []);piv=[];rr=0
    for j in range(len(order)):
        p=next((q for q in range(rr,NR) if aug[q][j]!=0),None)
        if p is None:continue
        aug[rr],aug[p]=aug[p],aug[rr];iv=1/aug[rr][j];aug[rr]=[x*iv if x else x for x in aug[rr]]
        for q in range(NR):
            if q!=rr and aug[q][j]!=0:
                f=aug[q][j];aug[q]=[x-f*y if y else x for x,y in zip(aug[q],aug[rr])]
        piv.append(j);rr+=1
        if rr==NR:break
    x=[Fr(0)]*(n+N)
    for q,j in enumerate(piv):x[order[j]]=aug[q][-1]
    if min(x)<0:return None,"exact basic solution negative %g"%float(min(x))
    lam=[x[k]/sc[k] for k in range(n)]
    for i in range(N):assert sum(lam[k]*F[k][0][i] for k in range(n))+x[n+i]==-t[i]
    delta=-t0-sum(lam[k]*F[k][1] for k in range(n))
    return delta,(delta>=0 if kind=='O' and not farkas else delta>0)
if __name__=="__main__":
    tot=ok=tight=0
    for fn in sys.argv[1:]:
        for l in open(fn):
            tag,wh,why,raw,path=l.rstrip("\n").split("\t");path=[p for p in path.split(";") if p];p=[x.strip() for x in raw.split("|")];tot+=1
            try:d,g=solve([x for x in p[2:] if x],p[0],p[1],path)
            except AssertionError as e:d,g=None,"ASSERT %s"%e
            if d is not None and g is True:ok+=1;tight+=d==0
            print(fn,wh,p[0],"OK" if (d is not None and g is True) else "OPEN","delta/C=%s"%(None if d is None else "%.3g"%float(d/C)),"" if g is True else g)
    print("leftover",tot,"closed",ok,"tight",tight)
