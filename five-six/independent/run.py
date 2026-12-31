"""Run the independent verifier on everything. usage: python run.py SCRATCHDIR [threads]    (needs g++, xz, numpy, scipy)
verifier.cpp and rest.py were written from SPEC.md and the certificate files alone, by an AI agent that had not seen the other programs."""
import sys, os, re, subprocess, lzma, itertools
here=os.path.dirname(os.path.abspath(__file__)); certs=os.path.join(here,'..','certs'); D=os.path.abspath(sys.argv[1]); th=sys.argv[2] if len(sys.argv)>2 else '4'
os.makedirs(D,exist_ok=True); exe=os.path.join(D,'verifier.exe')
subprocess.run(['g++','-O2','-static','-std=c++20',os.path.join(here,'verifier.cpp'),'-o',exe],check=True)
RATIO={3:(13,12),4:(10,9),5:(9,8),6:(17,15)}; REG=['A','B','C','D','E0','E1','E2']; bad=0; total=0; pats=[]
def one(name,fn,patch,M):
    global bad,total
    with (lzma.open if fn.endswith('.xz') else open)(fn,'rt') as f:
        h=f.readline().split(); reg={}
        for l in f:
            if l[0]!='A': break
            reg[int(l.split()[2])]=int(l.split()[3])
    ok=int(h[1])==M and int(h[4])*RATIO[M][1]==int(h[3])*RATIO[M][0]
    if M<6: ok&=not reg
    p=subprocess.run([exe,fn,patch or '-',os.path.join(D,name),th],capture_output=True,text=True); o=p.stdout
    m=re.search(r'final cases checked=(\d+) .*verified=(\d+) unverified=(\d+) \[badfact=(\d+)[^\]]*\] tight=(\d+)',o); t=re.search(r'undefined=(\d+) unreachable=(\d+) dupL=(\d+) nopath=(\d+) structErr=(\d+)',o)
    a=re.search(r'patch: (\d+) replaced, (\d+) subtrees, dup 0 both 0',o); b=re.search(r'patch used: (\d+) replaced, (\d+) subtrees \(\d+ splits, err 0\)',o); ok&=(not patch) or (bool(a and b) and a.groups()==b.groups())
    ok&=bool(m and t) and all(x=='0' for x in t.groups()) and m[4]=='0'
    if ok:
        n,v,u=int(m[1]),int(m[2]),int(m[3]); ok=n==v+u; total+=n
        if ok and u==0: ok=p.returncode==0 and 'ALL VERIFIED' in o
        elif ok:
            r=subprocess.run([sys.executable,os.path.join(here,'rest.py'),os.path.join(D,name+'.open')],capture_output=True,text=True).stdout
            q=re.search(r'leftover (\d+) closed (\d+)',r); ok=M==6 and bool(q) and int(q[1])==int(q[2])==u
        print('%-3s final cases %9d  integer or modular check %9d  rational LP %3d  exactly tight %7s  %s'%(name,n,v,u,m[5],'VERIFIED' if ok else 'NOT VERIFIED'),flush=True)
    else: print(name,'NOT VERIFIED\n'+o)
    bad+=not ok; return reg
for M in (3,4,5): one('m%d'%M,os.path.join(certs,'m%d.txt'%M),None,M)
for r in REG: pats.append(one(r,os.path.join(certs,'m6',r+'.xz'),os.path.join(certs,'m6',r+'.patch'),6))
cs=sorted({c for p in pats for c in p}); cov=all(any(all(dict(zip(cs,v))[c]==x for c,x in p.items()) for p in pats) for v in itertools.product((0,1),repeat=len(cs)))
print('regions cover everything' if cov else 'REGIONS DO NOT COVER EVERYTHING'); bad+=not cov
print('final cases in all files',total,'- ALL VERIFIED' if not bad else '- NOT VERIFIED'); sys.exit(bool(bad))
