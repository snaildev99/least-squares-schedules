"""Clean-room verifier. Integer-only: Bareiss elimination proposes multipliers, integer substitution certifies them."""
import sys
def fail(m): raise ValueError(m)
class Cert:
    def __init__(s,text):
        s.N={};s.L={}
        for ln,line in enumerate(text.splitlines(),1):
            if not line.strip(): continue
            k=line.split()[0]
            if k=='H':
                if ln!=1: fail('late header')
                s.M,s.G,C,T,AL,AH=map(int,line.split()[1:])
                s.C,s.T,s.AL,s.AH=[z*s.G for z in (C,T,AL,AH)]
                if s.M!=4 or s.G<=0: fail('header')
            elif k=='N':
                t=line.split(); i,a=int(t[1]),int(t[2])
                if i in s.N or i in s.L: fail(f'dup id {i}')
                s.N[i]=(a,s.pcond(t[3:]))
            elif k=='L':
                p=[q.strip() for q in line.split('|')]; h=p[0].split()
                i=int(h[1])
                if len(h)!=3 or h[2] not in 'OI': fail('leaf head')
                if i in s.N or i in s.L: fail(f'dup id {i}')
                s.L[i]=(h[2],p[1],p[2:])
            else: fail('unknown record '+k)
        s.tree()
    def pcond(s,t):
        k=t[0]; v=tuple(map(int,t[1:]))
        if k in 'CR':
            p,q,a,b,side=v
            if not(0<=p<4 and 0<=q<4 and 0<=a<16 and 0<=b<16 and side in(0,1)): fail('cond range')
            if k=='C' and not p<q or k=='R' and not p>q: fail('cond order')
        elif k=='B':
            i,side,x=v
            if not(0<=i<4 and side in(0,1)): fail('B range')
        else: fail('cond kind')
        return (k,)+v
    @staticmethod
    def neg(c):
        c=list(c); j=5 if c[0] in 'CR' else 2
        c[j]=1-c[j]; return tuple(c)
    def tree(s):
        s.par={0:None}; st=[0]; s.order=[]; s.depth={0:0}
        while st:
            i=st.pop()
            if i in s.L: s.order.append(i); continue
            if i not in s.N: fail(f'open case {i}: tree not exhaustive')
            a,c=s.N[i]
            for ch,cc in((a,c),(a+1,s.neg(c))):
                if ch in s.par: fail(f'node {ch} has two parents/cycle')
                s.par[ch]=(i,cc); s.depth[ch]=s.depth[i]+1; st.append(ch)
        if len(s.par)!=len(s.N)+len(s.L): fail('unreachable records')
    def path(s,i):
        r=[]
        while s.par[i]: i,c=s.par[i]; r.append(c)
        return r
    # vectors: 16 coefs W[i][j] at 4i+j, then constant; fact means vec.(W,1)>=0
    def condvec(s,c):
        v=[0]*17
        if c[0]=='B':
            _,i,side,x=c; g=1 if side else -1
            for j in range(4): v[4*i+j]=g
            v[16]=-g*x; return v
        k,p,q,a,b,side=c
        ix=(lambda line,o:4*o+line) if k=='C' else (lambda line,o:4*line+o)
        for o in range(4):
            if a>>o&1: v[ix(p,o)]+=1
            if b>>o&1: v[ix(q,o)]-=1
        if side==0: return [-z for z in v]
        for o in range(4): v[ix(p,o)]-=1; v[ix(q,o)]+=1
        return v
    def bounds(s,path):
        lo=[s.AL]*3+[s.C]; hi=[s.AH]+[s.C]*3
        for c in path:
            if c[0]=='B':
                if c[2]: lo[c[1]]=max(lo[c[1]],c[3])
                else: hi[c[1]]=min(hi[c[1]],c[3])
        for i in 1,2,3: lo[i]=max(lo[i],lo[i-1])
        for i in 2,1,0: hi[i]=min(hi[i],hi[i+1])
        return lo,hi
    def factvec(s,f,pset,bd):
        t=f.split(); k=t[0]
        if k in('C','R','B'):
            c=s.pcond(t)
            if c not in pset: fail('fact not on path: '+f)
            return s.condvec(c)
        a=list(map(int,t[1:])); v=[0]*17
        def R(i,g):
            if not 0<=i<4: fail('idx')
            for j in range(4): v[4*i+j]+=g
        def L(j,g):
            if not 0<=j<4: fail('idx')
            for i in range(4): v[4*i+j]+=g
        n={'w':1,'U':1,'SR':1,'SC':1,'TOP':0,'ALO':0,'AHI':0,'Q':12}.get(k)
        if n is None or n!=len(a): fail('bad fact '+f)
        if k=='w':
            if not 0<=a[0]<16: fail('idx')
            v[a[0]]=1
        elif k=='U': R(a[0],-1); v[16]=s.C
        elif k=='SR': R(a[0]+1,1); R(a[0],-1)
        elif k=='SC': L(a[0],1); L(a[0]+1,-1)
        elif k=='TOP': R(3,1); v[16]=-s.C
        elif k=='ALO': R(0,1); v[16]=-s.AL
        elif k=='AHI': R(0,-1); v[16]=s.AH
        else:
            for i in range(4):
                l,h=a[4+2*i],a[5+2*i]
                if l>bd[0][i] or h<bd[1][i]: fail(f'Q bound row {i} not implied')
                R(i,l+h); L(i,-2*a[i]); v[16]+=a[i]**2-l*h
        return v
    def leaf(s,i):
        kind,ex,fs=s.L[i]; pa=s.path(i); ps=set(pa); bd=s.bounds(pa)
        V=[s.factvec(f,ps,bd) for f in fs]
        if kind=='O':
            if ex!='-': fail('O leaf with extra')
            tgt=[0]*16
            for r in range(4): tgt[4*r]=-1      # -L_0
            c0=0; 
        else:
            if ex=='-': fail('I leaf without extra')
            e=s.factvec(ex,ps,bd); tgt=[-z for z in e[:16]]; c0=e[16]
        y,den,free=bareiss(V,tgt)
        # certificate check by substitution, independent of elimination
        if den<=0 or any(z<0 for z in y): fail('negative multiplier' if not free else 'negative multiplier (dependent facts)')
        for r in range(16):
            if sum(a*b[r] for a,b in zip(y,V))!=den*tgt[r]: fail('combination mismatch')
        cst=sum(a*b[16] for a,b in zip(y,V))
        if kind=='O':
            if cst>s.T*den: fail('bound exceeds T')
            slack=s.T*den-cst
        else:
            cst+=c0*den
            if cst>=0: fail('no contradiction')
            slack=-cst
        return kind,slack,den,free
def bareiss(V,t):
    n=len(V); A=[[v[r] for v in V]+[t[r]] for r in range(16)]
    prev=1; row=0; piv=[]
    for c in range(n):
        p=next((r for r in range(row,16) if A[r][c]),None)
        if p is None: continue
        A[row],A[p]=A[p],A[row]; P=A[row]; d=P[c]
        for r in range(16):
            if r==row: continue
            q=A[r]; g=q[c]
            A[r]=[(d*x-g*y)//prev for x,y in zip(q,P)]
        prev=d; piv.append(c); row+=1
        if row==16: break
    if any(A[r][n] for r in range(row,16)): fail('no combination exists (inconsistent)')
    y=[0]*n
    for r,c in enumerate(piv):
        if A[r][c]!=prev: fail('internal')
        y[c]=A[r][n]
    if prev<0: prev=-prev; y=[-z for z in y]
    return y,prev,n-len(piv)
if __name__=='__main__':
    from collections import Counter
    c=Cert(open(sys.argv[1]).read()); p,n=int(sys.argv[2]),int(sys.argv[3])
    cnt=Counter(); bad=[]; tight=0; fr=0; mind=None
    for i in c.order[p::n]:
        try:
            k,sl,den,free=c.leaf(i); cnt[k]+=1; tight+=(k=='O' and sl==0); fr+=free>0
            if k=='I': mind=min(mind,sl/den) if mind is not None else sl/den
        except Exception as e: bad.append((i,str(e)))
    print(sys.argv[1][-12:],'part',p,'splits',len(c.N),'leaves',len(c.L),'depth',max(c.depth.values()),'verified',dict(cnt),'tightO',tight,'dependent',fr,'min contradiction',mind,'FAILED',len(bad),bad[:5],Counter(b[1][:40] for b in bad))
