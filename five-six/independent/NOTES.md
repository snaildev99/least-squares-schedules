# Own proofs of the fact kinds (short)
Zero-size jobs are dropped. Finite set of schedules, so x, y exist. Assume X=L_0 > T >= C (C=C*>0). Facts are used only to contradict this.

0. Exchange. Moving net amount d from a machine with load a to one with load b changes the sum of squares by 2d(d-(a-b)).
1. w: sizes >=0. U: y has makespan <=C. S2,S3: numbering (row 0 = least loaded row, column 0 = most loaded column).
2. S4,S5,T: numbering of the other rows/columns. Do: sort rows 1.. by col 0, fix row 1; sort cols 1.. by row 1, fix col 1; for k=2,..:
   re-sort rows k.. lexicographically by cols 0..k-1, fix row k; re-sort cols k.. lexicographically by rows 1..k, fix col k.
   Each re-sort only permutes ties of a shorter key, inside the rows (cols) not yet fixed, so earlier comparisons survive.
   End result: rows i>=k+1 are in descending lex order by cols 0..k ; cols j>=k are in descending lex order by rows 1..k.
   So W[i][k]>=W[i+1][k] if i>k, k>=1 and the entries before k agree in both rows (e.g. all zero) = T 0 ;
   W[k][j]>=W[k][j+1] if j>=k, k>=2 and the entries in rows 1..k-1 agree = T 1. S4, S5 are the k=0 / k=1 cases.
   Known-zero closure: a>=b in one of these orders and a=0 gives b=0. By induction each closure step is valid.
3. K i j (j>=1): a = X-W[i][0] >= X-R_i >= X-C > 0. Move the peak column's jobs not on row i to column j. By 0 and optimality
   of x: a >= X-L_j, so L_j >= W[i][0].
4. C: swap (rows s of col p) with (rows t of col q), p!=q, net d. Optimality: d<=0 or d >= L_p-L_q. Two sides exhaust.
   R: same in y. If 0<d<R_p-R_q both new loads are <R_p<=C, so the swapped schedule is still admissible for y and has a
   smaller sum of squares: contradiction. So d<=0 or d>=R_p-R_q.
5. Z: W_c<=0 or W_c>0. If W_c>0: take the jobs of c away from column j to q (0 with d=W_c>0): W_c>=L_j-L_q. Same for rows by 4.
6. D: x restricted to J minimises the sum of squares of those jobs on n=|J| machines (else improve x). J contains 0, its makespan is X,
   so X <= r_n OPT_n. Keep n-1 rows, merge the M-n+1 rows s: n-machine schedule with makespan max(merged, some R_i-parts <=C).
   If that max is <=C then X<=r_n C<=T, contradiction. So X <= r_n*merged. (r_1=r_2=1: for 2 machines least squares = least makespan.)
7. P: n<M: same with any schedule g of the jobs on J: X<=r_n max_k Z(g_k), so one child holds (needs 0 in J). n=M: max_k Z(g_k)>=C.
8. B: exhaustive split on a number.
9. E: sum_{J} L_j^2 <= sum_k Z_k^2 for any partition into |J| groups (optimality of x on J). L^2>=2tL-t^2 always;
   Z^2<=(lo+hi)Z-lo hi iff lo<=Z<=hi. The bounds must be proved on the branch (path B facts, 0<=Z, rows <=C, or an LP).
10. V: X^2+(S-X)^2/(M-1) <= sum L^2 <= sum R^2, so X <= F(R) = S/M + sqrt((M-1)/M * (sum R^2 - S^2/M)) = linear + const*norm of the
   centred vector: convex in R. cx F + ca R_0 + cs S (cx>=0) is convex on the polytope 0<=R_0<=R_i<=C, whose vertices are:
   k entries C and M-k entries 0 with R_0=0 (k<=M-1), and all C. At k: F/C=(k+sqrt((M-1)k(M-k)))/M. Finite check of
   c0 >= cx F + ca[k=M] + cs k, done in integers by vt.py.
11. Closing: facts f>=0 valid, nonneg multipliers; sum lam f + target == -(nonneg combination of W) - delta, with
   target = X-T (>0) and delta>=0, or target = a valid branch fact (>=0) and delta>0: contradiction.
Induction order M=3 (r_2=1), 4, 5, 6 is well-founded.
