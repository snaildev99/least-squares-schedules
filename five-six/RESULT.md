# Five machines: exactly 9/8. Six machines: exactly 17/15 (computer-assisted)

**Claim.** Take finitely many jobs with sizes >= 0 on five identical machines, best possible makespan C* > 0. Every schedule that
minimises the sum of squared loads has makespan at most (9/8) C*. The value 9/8 is attained.
The same statement holds for six machines with 17/15 in place of 9/8.

*Status: computer-assisted. Every final case was verified in exact arithmetic by the programs here and again by an independent verifier
(`independent/`). The arguments and programs were written by AI agents, and other AI agents refereed them. No human has checked the proof.
Not peer reviewed. The five- and six-machine cases are not formalised.*

**Earlier work.** The lower bounds and the examples below are from Mamageishvili and Penna (arXiv 1512.03484, Theorem 3.1), who also proved 4/3
as an upper bound. Houlberg (github.com/joangorting/ainders-quadratic-load-makespan, 12 December 2026) proved 13/12 for three machines, 29/25,
99/80 and 129/100 for four, five and six, and 9/8 for five machines when some best schedule has least load at least (19/24) C*. An anonymous,
unrefereed preprint (alphaXiv, December 2026) gives 29/24 for every number of machines, which was the best public bound we found for five and
six. New here: 10/9, 9/8 and 17/15 as upper bounds with no restriction. No earlier claim of these was found up to 31 December 2026.

Attained (Mamageishvili and Penna 2016): jobs 19,14,14,12,12,10,10,8,8,8. (19)(14,10)(14,10)(12,12)(8,8,8) has loads 19,24,24,24,24 and
(19,8)(14,8)(14,8)(12,10)(12,10) has loads 27,22,22,22,22; both have squared sum 2665. The total is 115. If the job 19
is alone, the squared sum is at least 19^2 + 96^2/4 = 2665. If it has company, its load is t >= 27 and the sum is at least
t^2 + (115-t)^2/4 >= 2665. So both schedules minimise squares. A makespan of 23 = 115/5 would need every load equal to 23, which the job 19
rules out (19 alone, or at least 27), so the best makespan is 24 and the ratio is 27/24.

Six machines, attained by the same source: jobs 12,9,9,8,8,7,7,6,6,5,5,5, total 87. (12)(9,6)(9,6)(8,7)(8,7)(5,5,5) has loads 12,15,15,15,15,15
and (12,5)(9,5)(9,5)(8,6)(8,6)(7,7) has loads 17,14,14,14,14,14; both have squared sum 1269. With the job 12 alone the squared sum is at
least 144 + 75^2/5 = 1269, and with company its load is t >= 17 and the sum is at least t^2 + (87-t)^2/5 >= 1269. A makespan of 14 would
allow a total of only 84, so the best makespan is 15 and the ratio is 17/15.

## The argument

Units: C* = C. Let x be any global minimiser of the sum of squares, with largest load X. Let y minimise the sum of squares among the
schedules with makespan <= C. W[i][j] is the total size of the jobs on machine i of y and machine j of x; R_i are row sums (loads of y),
L_j column sums (loads of x), L_0 = X. Each cell is a set of whole jobs and moves as a unit. Suppose **X > T**, where T = (9/8) C for M = 5 and T = (17/15) C for M = 6.
The certificate is a tree of exhaustive case splits; in each final case a nonnegative combination of valid linear facts gives X <= T or a
contradiction. The number of jobs is unrestricted: only the M^2 real numbers W[i][j] matter, and every fact is a closed inequality.

**Numbering of machines (S, T facts).** Row 0 is a least load of y, column 0 the peak of x. Sort rows 1.. by their cell in column 0,
descending. Then sort columns 1.. by their cell in row 1. Then, for k = 1,2,...: among the rows i > k whose cells in columns 0..k-1 are all
zero, sort by the cell in column k; then among the columns j >= k+1 whose cells in rows 1..k are all zero, sort by the cell in row k+1.
Each step only permutes lines that are tied (all zero) in every earlier key, and never moves a line that served as an earlier key, so
earlier orders survive. (Written proof: `independent/PROOFS.md`, section 1.) A `T` fact is used only when the needed cells are known to be zero on the branch. Lines tied at zero are
consecutive, being last in the earlier orders.

**Swaps (C, R facts).** As in the four-machine proof: moving net size d from machine p to machine q changes the sum of squares by
-2d(load_p - load_q - d). So d <= 0 or d >= load_p - load_q, for x always, and for y because both new loads stay below load_p <= C.
This holds whichever load is larger (if load_p <= load_q the second option is implied by d > 0), so no sorting by load is needed.

**Positive cells (Z split, W facts).** Split on W_c = 0 or W_c > 0. If W_c > 0 then moving that one cell gives W_c >= L_j - L_q for
*every* q and W_c >= R_i - R_q for *every* q. One split yields 2(M-1) inequalities.

**K.** W[i][0] <= L_j for every j >= 1. Since X > T >= C >= R_i >= W[i][0], the rest of the peak column has positive size X - W[i][0].
Moving it to column j must not help, so X - W[i][0] >= X - L_j.

**D (deletion).** Let J be a set of n < M columns containing column 0, and r_n a proved bound for n machines. x restricted to J is a global
minimiser for the jobs in J on n machines, with peak X. So any grouping of the cells of J into n groups has a group of size >= X/r_n.
Take the M rows restricted to J and merge M-n+1 of them. The unmerged groups are <= C <= T/r_n < X/r_n, so the merged one is >= X/r_n.
This is a linear fact with no case split. It generalises Houlberg's deletion lemma. The checker tests r_n C <= T.

**P (splits).** For any grouping of the cells of J into n = |J| groups, some group is >= X/r_n (n < M), or >= C if J is all columns, since C is
the best makespan. One child per group.

**V (load inequality).** If R has minimum a and maximum U, then X <= f(R) = mean(R) + sqrt((M-1)/M) |R - mean(R)|, by Cauchy-Schwarz on the
other M-1 columns and sum L^2 <= sum R^2. f is convex, so cx f + linear terms is convex because cx > 0, whatever the signs of ca and cs. f commutes with adding a constant and with positive scaling. So a linear bound
c0 U - cx X - ca a - cs sum(R) >= 0 with c0 = cx+ca+cs M holds once it holds for R in {0,1}^M with a = 0, U = 1, i.e. for k = 1..M-1
ones. (Both sides are then compared on the vertices of the box a <= R_i <= U with one coordinate at each end, and f is convex. Equal loads,
a = U, give X = U and the bound is an equality.) Both checkers prove this for every constant in their table, in exact arithmetic.
U <= C and c0 > 0 finish. For M = 5 the table holds 5X + 3a <= 8U (Houlberg) and four companions such as 50X + 31a <= 76U + sum(R).

**E (energy).** For any reassignment of the cells of columns J into |J| groups Z_k, sum_J L_j^2 <= sum Z_k^2. The rows are one such
reassignment. For all numbers t_j and all bounds lo <= Z_k <= hi known on the branch, this gives
sum (2 t_j L_j - t_j^2) <= sum ((lo+hi) Z_k - lo hi), because L^2 >= 2tL - t^2 and (Z-lo)(hi-Z) >= 0. The bounds come from `B` splits
(Z <= v or Z >= v) and from the defaults 0 <= Z <= M C and, for a whole row of y, R_0 <= R_i <= C (so a lower bound on R_0 serves every row). With non-row groupings this is a sound treatment of moves among three or more machines, which the older search
silently dropped. The final trees closed without needing them; the search at slightly lower targets does use them.

**Chain.** M=3 (13/12) uses nothing, M=4 (10/9) uses r_3, M=5 (9/8) uses r_3, r_4, M=6 (17/15) uses
r_3, r_4, r_5. All are certified here in the same format, so this folder
does not depend on the separate four-machine proof.

## Files and how to reproduce

`bb5.cpp` search (floating point, not trusted). `check5.py` exact checker with the full fact language in its header. `check5fast.cpp` second
checker, integers only; cases with no slack go to `check_rest.py`, which uses the rational arithmetic of check5.py.
`cover.py` checks that the six-machine regions cover everything.
`repair5.py`, `repair_rest.py`, `repair_sub.py` find exact multipliers, or further splits, where the floating-point search accepted a case
wrongly; their output is judged by the checkers like everything else. The three- to five-machine files needed no repair. `test_facts.py`, `tamper.py` controls.

    python -I check5.py 3 13/12 certs/m3.txt
    python -I check5.py 4 10/9  certs/m4.txt r3=13/12
    python -I check5.py 5 9/8   certs/m5.txt r3=13/12 r4=10/9        (about 8 minutes on one process; PROCS=8 by default)

    g++ -O3 -march=native -fno-math-errno -fno-trapping-math -static -std=c++20 -DMM=5 bb5.cpp -o b5
    b5 T=27 C=24 SYM=1 BP=20 LAM=4 GF=0 KD=15 PRU=2 th=1 cert=certs/m5.txt        (about 6 seconds)
    m=3: T=13 C=12 a0=9      m=4: T=10 C=9 a0=7      m=6: T=17 C=15 a0=12      (same other options, -DMM=3, 4, 6)

A new search run need not reproduce the stored file byte for byte (one rebuild gave 70,414 final cases for five machines in place of 52,539). Any tree it writes has
to pass the checkers on its own; the stored files are the ones verified here.

    g++ -O2 -march=native -static -std=c++20 -DMM=5 check5fast.cpp -o c5
    c5 9 8 certs/m5.txt rest.txt 8 r3=13/12 r4=10/9   then   python check_rest.py rest.txt r3=13/12 r4=10/9

    bash verify6.sh TMPDIR 8                                          (all six-machine files, exact)

The six-machine tree is cut into seven regions by which cells are zero or positive (`A Z cell 0/1` lines). Example search:
`b6 T=17 C=15 a0=12 SYM=1 BP=20 LAM=4 GF=0 KD=15 PRU=2 th=9 tl=3400 reg=30:1 cert=A.gz`. The regions are A 30:1, B 30:0,0:1,
C 30:0,0:0,24:1, D 30:0,0:0,24:0,18:1, and with 30:0,0:0,24:0,18:0 in common E2 11:1, E1 11:0,31:1, E0 11:0,31:0.

| file | final cases | no slack or near it, done in rationals | rejected by the exact check, then repaired |
|---|---:|---:|---:|
| m3.txt | 11 | 3 | 0 |
| m4.txt | 350 | 96 | 0 |
| m5.txt | 52,539 | 3,871 | 0 |
| m6/A | 2,070,223 | 208,228 | 2 |
| m6/B | 11,700,459 | 488,191 | 199 |
| m6/C | 1,314,448 | 49,914 | 2 |
| m6/D | 8,110,000 | 122,601 | 47 |
| m6/E0 | 11,460,712 | 156,601 | 36 |
| m6/E1 | 3,486,104 | 47,775 | 1 |
| m6/E2 | 1,328,825 | 277 | 0 |

All m3, m4, m5 cases were checked by both checkers. For six machines each case was checked once: by `check5fast` if it has slack, by the
rational code if not. As a cross-check, an earlier run (SAMPLE=50) also sent about 2% of all cases, whatever their slack, to
the rational code. `certs/m6/verify6.log` is the output of one complete run of `verify6.sh`. The "rejected" column counts cases the search had accepted on rounding error; each now has an exact
proof in the `.patch` file (new multipliers for 187 of them, a further exact case split for the other 100).

The cross-check covered about 0.77 million cases that `check5fast` accepts and found one that the rational code rejected (region D, case 11961800).
Its list holds more facts than needed, so the multipliers are not unique; check5.py sets the spare ones to zero and hit a combination that is
too weak, while check5fast had verified another one. An explicit exact proof, accepted by the rational code, was added to D.patch. check5.py can thus reject a true case but not accept a false one.
Expect a few more such rejections if all 39 million cases are ever sent through check5.py.

An earlier build of `check5fast` crashed at shutdown in about 9% of runs, before printing any verdict (a thread-local container in a static
MinGW build). It could truncate the rest file but not print a false VERIFIED. That container is gone (200 clean runs out of 200), and the
six-machine verification was repeated from the start with the repaired program.

## Controls

* Target just below the truth, floating-point search only: with T = 12.99, 9.99, 26.99 (C = 12, 9, 24) the search leaves 2, 2 and 22 boxes open,
  and in each the largest possible X is reached at the known example, up to relabelling.
* `test_facts.py`: every fact and split evaluated on true optimal pairs (x,y) of random integer instances, solved by exhaustive search.
  No false fact in about 0.6 million fact checks and 1.5 million split checks per run; the largest ratios seen are 13/12, 10/9, 9/8, 17/15.
* `tamper.py`: 14 kinds of damage to the four-machine file are rejected by both checkers.

* `independent/`: a verifier written from the format description alone (`SPEC.md`), without sight of the programs above, accepts all files;
  `python independent/run.py TMPDIR 6`. `PROOFS.md` and `NOTES.md` are separate proofs of every fact, by two other agents.
* Exhaustive search, by a program written from the statement alone: every integer job list with C* <= 24 on five machines and C* <= 18 on six.
  None exceeds the bound, and only the known example attains it, up to scaling.
* A code audit found three ways to make the first version of the scripts accept a damaged input (assumption lines in the middle of a file, a cut
  rest file, an extra region file). None occurred in the stored files. All are closed, and the full verification was run again afterwards.

## Not proved, and what to doubt first

* No human has checked any of this. All referees were AI agents, so a shared blind spot remains possible.
* The new facts carry the result. The ones to referee first are the numbering (`S`, `T`), `D`, and `V`.
* Seven or more machines. The value 41/36 suggested by the lower bound would need a search far larger than the six-machine one (39 million cases).
