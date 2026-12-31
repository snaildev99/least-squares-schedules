"""Assemble the final patch: keep the last block for every sub-tree and re-solve its failing leaves exactly. Not trusted.
usage: repair_sub.py file.bad in.patch out.patch r3=.."""
import sys
import check5 as K, check_rest as R, repair5
if __name__=='__main__':
    known,patch,subs=R.args(sys.argv[4:]+['patch='+sys.argv[2]]); used={}; left=[]
    for i,job,x,l in R.jobs(sys.argv[1],known):
        if K.leaf(job)[0]=='ok' or (i in patch and K.leaf((job[0],)+patch[i]+(job[4],))[0]=='ok'): continue
        txt=subs.get(i,[]); kids={'A':job[4]}; leaves={}; good=True
        for t in txt:
            if t[0]=='N': h=t.split(); kids[int(h[1])]=(int(h[2]),tuple(h[3:]))
            else: q,kd,ex,fa=R.body(t); leaves[q]=(kd,ex,fa)
        out=[t for t in txt if t[0]=='N']
        try:
            for n,j in K.jobs(job[0],kids,leaves,True):
                kd,ex,fa=j[1:4]
                if K.leaf(j)[0]!='ok':
                    o=repair5.fix((n,j))
                    if not o[1]: good=False; print('case',i,'sub-case',n,'excess',o[2]); continue
                    kd,ex,fa=o[1],o[2],o[3]
                out.append('L %d %s | %s | '%(n,kd,' '.join(ex) if ex else '-')+' | '.join(' '.join(f) for f in fa))
        except K.Bad as e: good=False; print('case',i,e)
        if good: used[i]=out
        else: left.append(i)
    with open(sys.argv[3],'w',newline='\n') as f:
        for l in open(sys.argv[2]):
            if l[0]=='S': break
            f.write(l)
        for i,o in used.items(): f.write('S %d\n'%i+'\n'.join(o)+'\n')
    print('sub-trees kept',len(used),'left',left)
