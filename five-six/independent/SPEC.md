# Certificate format (statement and format only; no proofs and no code)

Claim for M machines: every schedule minimising the sum of squared loads has makespan <= (T/C) * best makespan.
M=3: 13/12 assuming nothing. M=4: 10/9 assuming R_3<=13/12. M=5: 9/8 assuming R_3<=13/12, R_4<=10/9.
M=6: 17/15 assuming R_3<=13/12, R_4<=10/9, R_5<=9/8. (r_1=r_2=1.)

Setting. Best makespan C, target T. y: least sum of squares among schedules with makespan <= C (rows).  x: global minimiser
of the sum of squares (columns), column 0 = its largest load X.  W[i][j] >= 0 = total size of the jobs on machine i of y and
machine j of x.  R_i row sums, L_j column sums. The tree refutes X > T; every fact below holds for x,y under that assumption.
All sizes are integers after multiplying by the grid G. A set of cells is a bit mask, cell (i,j) = bit i*M+j.

Facts valid everywhere
  w c          W_c >= 0
  U i          C - R_i >= 0
  S 2 i        R_i - R_0 >= 0        (i>=1) machine 0 of y has least load
  S 3 j        L_0 - L_j >= 0        (j>=1) column 0 is the peak
  S 4 i        W[i][0] - W[i+1][0] >= 0   (1<=i<=M-2) the other rows are numbered by their peak cell
  S 5 j        W[1][j] - W[1][j+1] >= 0   (1<=j<=M-2) then the other columns are numbered by their cell in row 1
  K i j        L_j - W[i][0] >= 0    (j>=1) else moving the rest of the peak column (positive, as X>C>=R_i) to column j helps
  V n          c0 C - cx X - ca R_0 - cs sum(R) >= 0 with (c0,cx,ca,cs) = VT[M][n]   (proof in RESULT.md, constants re-proved by vtable())
  D J s        n*..: r_n * (cells in rows s, columns J) - X >= 0 ; J contains column 0, n=|J|<M, |s|=M-n+1, r_n*C <= T.
               x restricted to columns J is optimal for those jobs on n machines; merging rows s gives an n-machine schedule
  E J t.. (mask lo hi)..   sum((lo+hi)Z_k - lo hi) - sum_{j in J}(2 t_j L_j - t_j^2) >= 0, masks = a partition of the cells of
               columns J into |J| groups (another assignment), valid when lo<=Z_k<=hi on this branch
Facts valid on a branch (must come from the path)
  C p q s t 0/1  d = W(rows s, column p) - W(rows t, column q):  0: -d >= 0   1: d - (L_p - L_q) >= 0
  R p q s t 0/1  the same with rows and columns exchanged (y)
  B mask 0/1 v   v - Z(mask) >= 0  /  Z(mask) - v >= 0
  Z c 0          -W_c >= 0           Z c 1 (meaning W_c > 0) gives no inequality itself but licenses
  W c 0 q        W_c - (L_j - L_q) >= 0    and    W c 1 q     W_c - (R_i - R_q) >= 0      for c=(i,j)
  T 0 i k        W[i][k] - W[i+1][k] >= 0   (k>=1, i>k)   if cells (i,h),(i+1,h), 0<=h<k, are known to be zero
  T 1 j k        W[k][j] - W[k][j+1] >= 0   (k>=2, j>=k)  if cells (h,j),(h,j+1), 1<=h<k, are known to be zero
                 known zero: Z c 0 on the path, or below/right of a known zero in one of the S 4, S 5, T orders (justified in RESULT.md)
  P J g1..gn k   r_n * Z(g_k) - X >= 0 ; g = partition of the cells of columns J into n=|J| groups; one child for each k.
                 For n=M the inequality is Z(g_k) - C >= 0 instead: no schedule of all jobs has makespan below C
A final case closes if nonnegative multipliers turn its facts into T - X >= 0 (kind O) or a contradiction (kind I).

(VT table, tuples (c0,cx,ca,cs) indexed from 0:)
VT={3:[(4,3,1,0),(6,3,0,1)],4:[(3,2,1,0),(12,4,0,2),(1101,1000,633,-133)],
    5:[(8,5,3,0),(20,5,0,3),(76,50,31,-1),(49,50,49,-10),(31,50,76,-19)],
    6:[(35,18,11,1),(30,6,0,4),(13094,10000,9268,-1029),(9261,10000,13103,-2307),(6125,10000,19375,-3875)]}

## File syntax
 H M G C T 1        header; C and T are integers already multiplied by the grid G. T/C must equal the claimed ratio.
 A Z c 0|1          (six-machine files only) the file treats only the region where cell c is zero (0) or positive (1).
 N id first split   node; `split` is the first alternative; children are numbered first, first+1, ... in order of alternatives
                    (C, R, B, Z: side 0 then side 1; P: k = 0,1,...). Root is 0.
 L id kind | extra | fact | fact ...    final case. kind O: extra is "-". kind I: extra is a fact; -(extra) is to be shown > 0.
 Multipliers are not stored: any nonnegative multipliers on the listed facts (plus W_c >= 0 for `w c` listed, or in fact any cell) will do.
 A fact listed at a case may use every split on its path and the A lines.

Six-machine files: certs/m6/NAME.xz with certs/m6/NAME.patch, NAME in A B C D E0 E1 E2. The seven regions must together cover all cases.
 patch file: lines "L id kind | extra | facts" replace the final case with that id in NAME.xz (same path).
             a block starting "S id" replaces final case id by a sub-tree below the same path: N and L lines with their own numbering, root 0.
             The S blocks come after all the single L replacements; each block runs to the next S line or the end of the file.
