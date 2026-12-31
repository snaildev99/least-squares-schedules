# Referee's own proofs of every fact and split (fact language of check5.py)

## 0. Setting and simultaneity of the choices
Jobs: finitely many reals >= 0, not all 0, M identical machines, C>0 the best makespan, T>=C, r_n numbers with "every global
least-squares schedule of any job set on n machines has peak <= r_n * (best makespan on n machines)", r_1=r_2=1.
(r_2=1: for two loads a+b=S, a^2+b^2=(S^2+(a-b)^2)/2, so least squares = least |a-b| = least max. r_1 trivial.)
Fix ANY global minimiser x with peak X and suppose X>T. The set of schedules with makespan <= C is finite and nonempty; fix y of least
squares in it. x, y never change again. Everything else chosen is a NAMING of machines: a naming of y's machines (rows) and of x's
machines (columns), independent of the properties of x and y. All facts except S, T, Z(region/cell number) are true for every naming with
row 0 a least load of y and column 0 a peak of x (V, K, D, P, bounds) or for every naming at all. Hence it is enough to produce ONE naming
satisfying S and T together (section 1); the case tree is then walked with that one fixed matrix W: at each split at least one child
condition is true, so a root-to-final-case path exists all of whose conditions are true for W. The regions of m=6 are splits of the
same kind on Z of the numbered W.

## 1. Numbering: S 2..5, T, derived zeros
Row 0 := a least load of y (ties: any), column 0 := a peak of x. S2, S3 hold and involve only which line is number 0; it never moves again.
Procedure. A(0): sort rows 1..M-1 by column 0, descending. B(0): sort columns 1..M-1 by row 1, descending.
For k=1..M-1: A(k): let G = { i>k : W[i][h]=0 for 0<=h<k }; permute G to make column k descending on it.
B(k) (k+1<=M-1): H = { j>k : W[h][j]=0 for 1<=h<=k }; permute H to make row k+1 descending on it.
(With G for k=0 = all rows>=1 and H for k=0 = all columns >=1, A(0), B(0) are the same rule.)

Invariant I: after each step, for every A(k') and B(k') already done:
 (a) for i>=max(1,k'+1), if rows i,i+1 vanish in columns 0..k'-1 then W[i][k']>=W[i+1][k'];
 (b) for j>=k'+1, if columns j,j+1 vanish in rows 1..k' then W[k'+1][j]>=W[k'+1][j+1];
 (c) G_k := {i>k: row i zero in columns 0..k-1} is a final segment of {k+1..M-1} for each k<=(last A done)+1; same for H_k={j>k: column j zero in rows 1..k}, k<=(last B done)+1.
(c) at the time it is needed: G_0 is everything. If G_k is a final segment and A(k) has been done, column k is descending on G_k, so its zeros
in G_k are a final segment of G_k, and G_{k+1} = {i in G_k, i>k+1, W[i][k]=0} is a final segment. (i>k+1 only removes the first index.) Same for H.
So A(k), B(k) permute consecutive positions at the end, and (a),(b) hold for k'=k just after the step.
Old statements survive A(k):
 - (a) for k'<k. Every moved row vanishes in columns 0..k-1, which include column k'. If i+1 is a moved position, the right side W[i+1][k'] is 0
   before and after, so the inequality is true. If i+1 is not moved then, G_k being a final segment, i is not moved either; nothing changed.
 - (b) for k'<k. Its inequality and its hypothesis use rows 1..k'+1 <= k only. A(k) moves rows of index >k only. Unchanged.
 - (c): old G_k' (k'<=k): moved rows vanish in columns 0..k-1, so they are in G_k' before and after. H_k' uses rows 1..k', k'<=k: untouched.
Old statements survive B(k):
 - (b) for k'<k. Moved columns vanish in rows 1..k, which include row k'+1; same argument.
 - (a) for k'<=k. Uses columns 0..k'<=k; B(k) moves columns of index >k. Unchanged. (c) likewise.
Row 0 is never a key, so nothing is claimed about it; column 0 is a key for rows and never moves.
At the end (a) with k'=0 is S4, (b) with k'=0 is S5, (a) with k'=k>=1 is T 0 i k (index range i>k, i<=M-2: exactly the checker's),
(b) with k'+1=k>=2 is T 1 j k (hypothesis rows 1..k-1, j>=k: exactly the checker's `lic` with range(1,k) and `order`).
The hypotheses are about the true matrix; the checker uses a set z of cells KNOWN zero, a subset of the true zeros:
Derived zeros. By induction on the order of insertion: a path zero is a true zero. If a in z and the licence of the pair (a,b) is inside z, then
W_a>=W_b by S4, S5 or T, so 0<=W_b<=W_a=0. No circularity: the inequality is a property of the fixed matrix, not of the set z. QED
Ties of positive value: only >= is claimed, so no choice matters. Zero lines (empty machine in x or y, zero-size jobs) are ordinary zero lines.
A tie for the peak or for the least load is broken once at the start and is harmless.

## 2. w, U, B, Z
w: sizes >=0. U: y has makespan <=C. B: a real is <=v or >=v; both closed forms are kept, overlap is harmless.
Z: W_c is =0 or >0. The child ">0" is strict and is used only through W (below); the child "=0" gives -W_c>=0. Exhaustive.

## 3. Exchange lemma; C, R, W, K
Move a set of jobs from machine p to q and another set back, net size d. With loads a (p), b (q): (a-d)^2+(b+d)^2-a^2-b^2 = -2d(a-b-d). (*)
x: this must be >=0, so d>0 implies d>=a-b. Hence always d<=0 or d>=a-b. (No assumption a>=b.) Machines may be empty before or after.
y: if 0<d<a-b then a-d<a<=C and b+d<a<=C, other loads are unchanged, so the new schedule is admissible for y's class and (*)<0, contradiction.
C p q s t: the sets are whole cells (jobs common to a y-machine and an x-machine), d=W(s,p)-W(t,q). They are unions of whole jobs. s and t may intersect,
be empty or full. Children d<=0, d>=L_p-L_q are exhaustive. R: transpose, with y.
W: if W_c>0, c=(i,j), move this one cell from column j to column q!=j: d=W_c>0 so W_c>=L_j-L_q, for every q simultaneously (each is a separate
comparison with x). Same for y and rows. Under Z c 0 nothing is claimed.
K: X>T>=C>=R_i>=W[i][0], so d=X-W[i][0]>0; moving it from column 0 to column j>=1 gives X-W[i][0]>=X-L_j, i.e. W[i][0]<=L_j. The strict X>C is
really needed (false in 6,000 of 360,000 random tests with X=C), and it is available: K is used inside the refutation of X>T only.

## 4. D and P
Restriction lemma. J a set of n columns containing column 0. x restricted to J is a global least-squares schedule on n machines of the jobs in J
(a better one, put back beside the other columns, would beat x). Its peak is X>0. So X<=r_n*c_J, c_J = best makespan of these jobs on n machines (c_J>0).
P, n<M: a partition of the cells of J into n groups (groups may be empty) is a schedule of these jobs on n machines, so its largest group is >=c_J>=X/r_n.
One child per group is exhaustive. n=M: the groups partition all jobs, so the largest is >=C (definition of C).
D: groups = the n-1 rows outside s, restricted to J, and the union of the M-n+1 rows of s: together (M-(M-n+1))+1 = n groups.
Some group is >=X/r_n. A single row outside s has size <=R_i<=C<=T/r_n<X/r_n (r_n C<=T tested by the checker, X>T strict). So the merged group is. Closed form
r_n*merged>=X. QED  Edge cases. |J|=1: s = all rows, fact X>=X. |J|=2: r_2=1, C<=T: two-machine statement, merged M-1 rows have >=X. J with empty columns:
the restriction lemma allows empty machines. Fewer jobs than machines: same. J=all columns is refused by the checker (n<M), rightly, since r_M is what is being proved.
r_n is used for ANY minimiser on n machines (x|J may have ties), and the theorem for n is stated for every minimiser. Good.

## 5. V
Let mu=S/M be the common mean, f(R)=mu+sqrt((M-1)/M)*|R-mu 1|. sum L^2<=sum R^2 as x is a global minimiser. The other M-1 loads sum to S-X, so
sum (L-mu)^2 >= (X-mu)^2+(X-mu)^2/(M-1) = (X-mu)^2 M/(M-1) by Cauchy-Schwarz; and sum (L-mu)^2 = sum L^2-S^2/M <= |R-mu 1|^2. X>=mu, so X<=f(R).
Claim: c0 U-cx X-ca a-cs S>=0, a=min R=R_0, U=max R, provided cx>0, c0=cx+ca+M cs and the vertex test.
If a=U: |R-mu|=0, X<=U, and c0U-cxX-caU-csMU=cx(U-X)>=0. If a<U pick p with R_p=a and q with R_q=U, p!=q. g(R')=cx f(R')+ca a+cs sum R'-c0 U with a,U FIXED
is convex on the face {R'_p=a, R'_q=U, a<=R'_i<=U}, because cx>0 and linear terms of any sign (cs<0 included) keep convexity. So g(R)<=max over the
vertices of the face; every vertex has k coordinates U and M-k coordinates a with 1<=k<=M-1. At such a vertex R'=a+(U-a)e, f(R')=a+(U-a)f(e), and by c0=cx+ca+Mcs
g=(U-a)[cx f(e)+cs k-c0]. f(e)=(k+sqrt((M-1)k(M-k)))/M. So the test is cx f(e)<=c0-cs k for k=1..M-1; the checker's form (d>=0, d^2 M/(M-1)>=k-k^2/M with
d=(c0-cs k)/cx-k/M) is the same thing. No sign condition on ca or cs is needed. The set {min=a,max=U} is not convex but R is in one of these faces. QED
Finally U<=C and c0>0 give c0 C >= c0 U. (cx>0 is not mentioned in RESULT.md but is tested by both checkers.)
Exact test repeated with my own formula for all 15 rows of the table: all pass, all with cx+1,ca-1 fail.

## 6. E
For any set J of n columns (column 0 not needed) and any grouping of its cells into n groups, the restriction lemma gives sum_J L^2<=sum Z^2.
L^2>=2tL-t^2 for every real t. (Z-lo)(hi-Z)>=0 if lo<=Z<=hi, so Z^2<=(lo+hi)Z-lo hi. Add up. The checker asks for lo<=l and h<=hi where [l,h] is known on the path:
default 0<=Z<=M C (total size = sum R_i <= M C), improved by B conditions; for a full row also Z<=C and Z>=R_0>=any lower B bound on row 0 (S2). All sound.

## 7. Final cases
Kind O: T-X = nonneg. combination + nonneg. cells + constant>=0, so X<=T, against X>T. Kind I: -e = same with constant>0 while e>=0 is a valid fact. All facts closed,
X>T enters strictly only at the end and in K, D. Sizes scaled so that the best makespan is the integer C of the header; job sizes stay arbitrary reals.
check5fast adds multiples of C-R_i>=0, valid.

## 8. Chain and theorem
r_1=r_2=1 -> m=3 (T/C=13/12, uses r_2: 1<=13/12) -> m=4 (13/12<=10/9) -> m=5 (13/12, 10/9<=9/8) -> m=6 (13/12,10/9,9/8<=17/15). Each stage proves
"X<=T for ANY minimiser of ANY job set with C>0", exactly the r_n needed later. C>0 scaled to the header's C: both sides homogeneous.
Regions (row*6+col): 30=(5,0), 0=(0,0), 24=(4,0), 18=(3,0), 11=(1,5), 31=(5,1). A 30>0; else B 0>0; else C 24>0; else D 18>0; else E2 11>0; else E1 31>0; else E0: a binary tree, exhaustive.
The theorem as worded (every minimiser, sizes >=0 real, C*>0, 9/8 and 17/15) is what follows.

## 9. Attained, family (7m-8)/(6m-6)
m=6: 12,9,9,8,8,7,7,6,6,5,5,5, sum 87. x=(12,5)(9,5)(9,5)(8,6)(8,6)(7,7), loads 17,14^5, squares 289+980=1269.
x is a minimiser: in any schedule let t be the load of the machine of job 12. Either t=12, squares>=144+75^2/5=1269; or t>=17 (least job 5), and
h(t)=t^2+(87-t)^2/5 increases for t>=87/6=14.5, so squares>=h(17)=289+980=1269. Best makespan: sizes are integers, 6*14=84<87 so C*>=15; (12)(9,6)(9,6)(8,7)(8,7)(5,5,5) has 15.
Ratio 17/15 = (42-8)/(36-6). m=5: 19,14,14,12,12,10,10,8,8,8, sum 115: alone 361+96^2/4=2665, company t>=27 (115/5=23<27): 729+88^2/4=2665; average 23, but the machine of 19
has 19 or >=27, so not all loads are 23, C*>=24, attained; 27/24=9/8. m=4: 7,5,5,4,4,3,3,3 (sum 34): 49+27^2/3=292, 100+24^2/3=292, C*>=ceil(8.5)=9, 10/9.
m=3: 9,6,6,4,4,4 (sum 33): 81+24^2/2=369, 169+20^2/2=369; average 11, but the machine of 9 has 9 or >=13, so C*>=12; 13/12. All confirmed by exhaustive enumeration of load vectors (v.py).

## 10. Tests (own code)
lem.cpp (all facts by meaning, all minimisers, all y, random tie-breaking, zero jobs, fewer jobs than machines), mut.cpp (six deliberate errors: each caught),
num.cpp (numbering on all 3x3, 4x4 matrices over {0,1,2}, all 5x5 over {0,1}, random 5x5, 6x6), v.py, sem.py (linear forms of check5.py and check5fast.cpp against my reading).
