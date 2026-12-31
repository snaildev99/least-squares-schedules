"""Check that region certificates together cover everything. usage: cover.py certificate[.gz|.xz] ...
Each certificate assumes some cells zero (Z c 0) or positive (Z c 1). Every pattern of zero/positive cells must match some region."""
import sys, gzip, lzma
def head(fn):
    f=(gzip.open if fn.endswith('.gz') else lzma.open if fn.endswith('.xz') else open)(fn,'rt'); H=f.readline().split(); reg={}
    for l in f:
        if l[0]!='A': break
        p=l.split()
        if len(p)!=4 or p[1]!='Z' or p[3] not in '01' or reg.get(p[2],p[3])!=p[3]: raise SystemExit('bad region in '+fn)
        reg[p[2]]=p[3]
    return tuple(H),reg
def cover(R):
    if any(not r for r in R): return True
    if not R: return False
    c=next(iter(min(R,key=len))); return all(cover([{k:x for k,x in r.items() if k!=c} for r in R if r.get(c,v)==v]) for v in '01')
hs=[head(f) for f in sys.argv[1:]]; ok=len({h for h,_ in hs})==1 and cover([r for _,r in hs])
for f,(h,r) in zip(sys.argv[1:],hs): print(f,' '.join(h),r)
print('REGIONS COVER EVERYTHING' if ok else 'REGIONS DO NOT COVER EVERYTHING'); sys.exit(0 if ok else 1)
