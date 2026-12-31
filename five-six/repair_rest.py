"""Find replacement supports for cases in a .bad file with an exact rational simplex. Not trusted. usage: repair_rest.py file.bad out.patch r3=.."""
import os, sys, multiprocessing as mp
import check_rest as R, repair5
def go(t): i,j,_,_=t; return repair5.fix((i,j))
if __name__=='__main__':
    known,_,_=R.args(sys.argv[3:]); n=0; left=[]
    with mp.Pool(int(os.environ.get('PROCS','8'))) as pool, open(sys.argv[2],'w',newline='\n') as out:
        for o in pool.imap_unordered(go,list(R.jobs(sys.argv[1],known)),1):
            if o[1]: n+=1; out.write('L %d %s | %s | '%(o[0],o[1],' '.join(o[2]) if o[2] else '-')+' | '.join(' '.join(f) for f in o[3])+'\n')
            else: left.append((o[0],o[2]))
    print('repaired',n,'left',len(left),left[:10])
