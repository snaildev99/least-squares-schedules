"""Control: damaged certificates must be rejected by check5.py and by check5fast. usage: tamper.py certificate M NUM/DEN check5fast.exe scratchdir r3=.. """
import sys, random, subprocess, os
import check5 as K
fn,M,rat,exe,sd=sys.argv[1:6]; r=sys.argv[6:]; M=int(M); L=open(fn).read().rstrip('\n').split('\n'); rnd=random.Random(7)
def pick(p): return rnd.choice([i for i,l in enumerate(L) if p(l)])
def leafhas(k): return lambda l: l[0]=='L' and (' | '+k+' ') in l
def mut(name):
    A=L[:]
    if name=='header target': A[0]=' '.join(A[0].split()[:4]+[str(int(A[0].split()[4])-1)]+A[0].split()[5:])
    elif name=='drop leaf': del A[pick(lambda l:l[0]=='L')]
    elif name=='drop split': del A[pick(lambda l:l[0]=='N')]
    elif name=='duplicate leaf': A.append(A[pick(lambda l:l[0]=='L')])
    elif name=='orphan leaf': A.append('L 99999999 O | - | V 0')
    elif name=='split sign': i=pick(lambda l:l[0]=='N' and l.split()[3] in 'CR'); A[i]=A[i][:-1]+'1'
    elif name=='P group lost': i=pick(lambda l:l[0]=='N' and l.split()[3]=='P'); p=A[i].split(); p[5]='0'; A[i]=' '.join(p)
    elif name=='wrong sibling fact': i=pick(leafhas('C')); f=A[i].split(' | '); j=next(k for k,x in enumerate(f) if x.startswith('C ')); f[j]=f[j][:-1]+('0' if f[j][-1]=='1' else '1'); A[i]=' | '.join(f)
    elif name=='box shrunk': i=pick(leafhas('E')); f=A[i].split(' | '); j=next(k for k,x in enumerate(f) if x.startswith('E ')); p=f[j].split(); p[2+M+2]=str(int(p[2+M+2])-5000); f[j]=' '.join(p); A[i]=' | '.join(f)
    elif name=='W without Z': i=pick(leafhas('W')); f=A[i].split(' | '); j=next(k for k,x in enumerate(f) if x.startswith('W ')); p=f[j].split(); p[1]=str((int(p[1])+7)%(M*M)); f[j]=' '.join(p); A[i]=' | '.join(f)
    elif name=='T unlicensed': i=pick(lambda l:l[0]=='L' and ' | T ' not in l); A[i]+=' | T 0 %d 1'%(M-2)
    elif name=='fact removed': i=pick(leafhas('U')); f=A[i].split(' | '); f=[x for x in f if not x.startswith('U ')]; A[i]=' | '.join(f)
    elif name=='negative index': i=pick(leafhas('w')); f=A[i].split(' | '); j=next(k for k,x in enumerate(f) if x.startswith('w ')); f[j]='w -1'; A[i]=' | '.join(f)
    elif name=='kind flipped': i=pick(lambda l:l[0]=='L' and l.split()[2]=='O'); A[i]=A[i].replace(' O | -',' I | V 0',1)
    return A
bad=0
for name in ['untouched','header target','drop leaf','drop split','duplicate leaf','orphan leaf','split sign','P group lost','wrong sibling fact','box shrunk','W without Z','T unlicensed','fact removed','negative index','kind flipped']:
    f=os.path.join(sd,'tamper.txt'); open(f,'w',newline='\n').write('\n'.join(L if name=='untouched' else mut(name))+'\n')
    a=subprocess.run([sys.executable,'-I','check5.py',str(M),rat,f]+r,capture_output=True,text=True,env=dict(os.environ,PROCS='1')).returncode==0
    n,d=rat.split('/'); b=subprocess.run([exe,n,d,f,os.path.join(sd,'tamper.rest'),'1']+r,capture_output=True,text=True).returncode==0
    if b: b=subprocess.run([sys.executable,'check_rest.py',os.path.join(sd,'tamper.rest')]+r,capture_output=True,text=True,env=dict(os.environ,PROCS='1')).returncode==0
    good=(a and b) if name=='untouched' else not (a or b); bad+=not good; print('%-20s check5 %s  fast+rest %s  %s'%(name,'accepts' if a else 'rejects','accepts' if b else 'rejects','as expected' if good else '<<< WRONG'))
sys.exit(bad)
