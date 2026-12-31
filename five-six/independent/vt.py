from math import isqrt
VT={3:[(4,3,1,0),(6,3,0,1)],4:[(3,2,1,0),(12,4,0,2),(1101,1000,633,-133)],
5:[(8,5,3,0),(20,5,0,3),(76,50,31,-1),(49,50,49,-10),(31,50,76,-19)],
6:[(35,18,11,1),(30,6,0,4),(13094,10000,9268,-1029),(9261,10000,13103,-2307),(6125,10000,19375,-3875)]}
for M,l in VT.items():
  for n,(c0,cx,ca,cs) in enumerate(l):
    ok=cx>0; tight=[]
    for k in range(M+1):
      # need M*c0 - cx*k - M*ca*[k==M] - M*cs*k >= cx*sqrt((M-1)k(M-k))
      l_=M*c0-cx*k-(M*ca if k==M else 0)-M*cs*k; r=cx*cx*(M-1)*k*(M-k)
      g=l_>=0 and l_*l_>=r; ok&=g
      if l_*l_==r: tight.append(k)
    print(M,n,(c0,cx,ca,cs),"OK" if ok else "FAIL","tight at k=",tight)
