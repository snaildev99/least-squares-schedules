# test: the numbering of NOTES 2 always yields S4,S5,T (incl. zero closure) on random matrices with many zeros/ties
import random
from rest import zeroset
random.seed(1);M=6;bad=0;used=0
for it in range(60000):
    p=random.choice([.3,.5,.7,.85]);W=[[0 if random.random()<p else random.randint(1,2) for _ in range(M)] for _ in range(M)]
    def rs(a,k): # rows a.. by cols 0..k
        W[a:]=sorted(W[a:],key=lambda r:r[:k+1],reverse=True)
    def cs(a,k): # cols a.. by rows 1..k
        o=list(range(a))+sorted(range(a,M),key=lambda j:[W[h][j] for h in range(1,k+1)],reverse=True)
        for r in range(M):W[r]=[W[r][j] for j in o]
    rs(1,0);cs(1,1)
    for k in range(2,M):rs(k,k-1);cs(k,k)
    I=lambda i,j:W[i][j]
    ok=all(I(i,0)>=I(i+1,0) for i in range(1,M-1)) and all(I(1,j)>=I(1,j+1) for j in range(1,M-1))
    for i in range(1,M-1):
        for k in range(1,i):
            if all(I(i,h)==0==I(i+1,h) for h in range(k)):used+=1;ok&=I(i,k)>=I(i+1,k)
    for k in range(2,M):
        for j in range(k,M-1):
            if all(I(h,j)==0==I(h,j+1) for h in range(1,k)):used+=1;ok&=I(k,j)>=I(k,j+1)
    z=[(i,j) for i in range(M) for j in range(M) if W[i][j]==0];sub=random.sample(z,len(z)//2)
    ok&=all(W[c//M][c%M]==0 for c in zeroset(["Z %d 0"%(i*M+j) for i,j in sub]))
    bad+=not ok
print("matrices 60000 bad",bad,"tie comparisons used",used)
