"""Exact rational check of the final cases that check5fast left over, using check5.py's leaf().
usage: check_rest.py restfile r3=13/12 ... [patch=file]
The rest file ends with 'END n', n = number of cases; a file without it, or with another number of cases, is refused.
A patch file holds replacement final cases "L id ..." (other multiplier supports for the same case, found by repair_rest.py). A replacement
is judged by the same leaf() against the path that check5fast recorded for that case, so patches need no trust.
Cases that still fail are written to restfile.bad."""
import os, sys, multiprocessing as mp
import check5 as K
from fractions import Fraction as F
def body(l): p=l.split(' | '); h=p[0].split(); K.need(h[0]=='L' and len(h)==3,'leaf'); return int(h[1]),h[2],None if p[1].strip()=='-' else tuple(p[1].split()),[tuple(x.split()) for x in p[2:]]
def jobs(fn,known):
    H=None; x=None; n=0; end=False
    for l in open(fn):
        l=l.rstrip('\n'); K.need(not end,'record after the end')
        if l[:4]=='END ': K.need(H is not None and x is None and int(l[4:])==n,'rest file incomplete'); end=True
        elif l[0]=='H': h=l.split(); K.need(H is None,'header'); H=(int(h[1]),int(h[3]),int(h[4]),known)
        elif l[0]=='X': K.need(x is None,'order'); x=l
        else: K.need(x is not None,'order'); i,kd,ex,fa=body(l); n+=1; yield i,(H,kd,ex,fa,tuple(tuple(z.split()) for z in x.split(' | ')[1:])),x,l; x=None
    K.need(end and x is None,'rest file incomplete: no END line')
PATCH={}; SUB={}
def sub(job,txt):
    """a case may be replaced by a further case tree below the same path (block 'S id', then N and L records with their own numbering)"""
    H,path=job[0],job[4]; kids={'A':path}; leaves={}
    for l in txt:
        if l[0]=='N': h=l.split(); K.need(int(h[1]) not in kids,'duplicate node'); kids[int(h[1])]=(int(h[2]),tuple(h[3:]))
        else: i,kd,ex,fa=body(l); K.need(i not in leaves,'duplicate leaf'); leaves[i]=(kd,ex,fa)
    return all(K.leaf(j)[0]=='ok' for j in K.jobs(H,kids,leaves))
def init(p,s): PATCH.update(p); SUB.update(s)
def test(t):
    i,job,x,l=t; m,_=K.leaf(job)
    if m!='ok' and i in PATCH: m,_=K.leaf((job[0],)+PATCH[i]+(job[4],)); m='ok (patched)' if m=='ok' else m
    if not m.startswith('ok') and i in SUB:
        try: m='ok (split further)' if sub(job,SUB[i]) else m
        except K.Bad as e: m='error in sub-tree: '+str(e)
    return m,x,l
def args(a):
    known={1:F(1),2:F(1)}; patch={}; subs={}; cur=None
    for s in a:
        k,v=s.split('=',1)
        if k=='patch':
            for l in open(v):
                l=l.rstrip('\n')
                if l[0]=='S': cur=subs[int(l.split()[1])]=[]
                elif cur is not None: cur.append(l)
                else: i,kd,ex,fa=body(l); patch[i]=(kd,ex,fa)
        else: known[int(k[1:])]=F(v)
    return known,patch,subs
if __name__=='__main__':
    fn=sys.argv[1]; known,patch,subs=args(sys.argv[2:]); res={}; nb=0
    with mp.Pool(int(os.environ.get('PROCS','8')),init,(patch,subs)) as pool, open(fn+'.bad','w',newline='\n') as bad:
        bad.write(open(fn).readline())
        for m,x,l in pool.imap_unordered(test,jobs(fn,known),64):
            res[m]=res.get(m,0)+1
            if not m.startswith('ok'): bad.write(x+'\n'+l+'\n'); nb+=1
        bad.write('END %d\n'%nb)
    print(res); ok=set(res)<={'ok','ok (patched)','ok (split further)'}; print('REST VERIFIED' if ok else 'REST NOT VERIFIED'); sys.exit(0 if ok else 1)
