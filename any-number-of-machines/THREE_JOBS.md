# Least-squares schedules: three jobs on the busiest machine

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. All theorems in this note are computer-assisted: parts of their proofs are finite checks done by the programs in the folder [`three-jobs`](three-jobs). Nothing in this note is formally proved in Lean.

**The 7/6 question is still open.** This note is about a busiest machine with exactly three jobs. It does not settle this case completely, and it says nothing about a busiest machine with two jobs.

This is a sequel to [PROOF.md](PROOF.md), which we call *the first note*, and to [PEAKS.md](PEAKS.md). The question, its history and the notation are explained in the first note. From PEAKS.md we use Lemma D (the Domination Lemma) and Theorem P for three jobs. Both are stated again in section 2.

## 1. Results

Finitely many jobs are put on $m$ identical machines. $C$ is the best (smallest possible) makespan. $x$ is a least-squares schedule, that is, a schedule whose sum of squared loads is as small as possible. $X$ is the makespan of $x$. The conjecture is $X \le 7C/6$.

### Three jobs on the busiest machine, for every instance

The theorems of this subsection hold for every number $m$ of machines and for all positive real job sizes.

**Theorem T1.** If some machine of load $X$ in $x$ has exactly three jobs, then

$$X \le \tfrac{577}{480}\ C = 1.20208\dots C .$$

**Theorem T2 (some machine has a low load).** If some machine of load $X$ in $x$ has exactly three jobs, and some machine has load at most $181C/192 = 0.9427\dots C$ in $x$, then $X \le 7C/6$.

**Theorem T3 (the two smaller jobs lie in a rectangle).** Let a machine of load $X$ in $x$ have exactly three jobs. Let $b$ be the middle one and $c$ the smallest one. If

* $3C/8 \le b \le 49C/120$ and $C/5 \le c \le 17C/60$, or
* $3C/8 \le b \le 5C/12$ and $5C/24 \le c \le 17C/60$,

then $X \le 7C/6$. Nothing is assumed about the other machines.

**What this means.** PEAKS.md gives the bounds $6C/5$, $85C/72$ and $7C/6$ for a busiest machine with four, five, and six or more jobs. All three are below $577C/480$. So we get:

* If $X > 577C/480$, then every busiest machine has exactly two jobs.
* If $X > 7C/6$ and some load is at most $181C/192$, then every busiest machine has exactly two jobs. (For four and five jobs this is Theorem L in PEAKS.md, which needs only a load of at most $19C/20$ or $173C/180$.)

So any example with a ratio above $1.2021$ must come from a busiest machine with two jobs.

### Shapes that a normalised counterexample cannot have

The other theorems are not about every instance. They are about counterexamples to $7/6$ of a special form. Let $k > 0$ be a real number. A **normalised counterexample** consists of a least-squares schedule $x$ of finitely many jobs of positive real sizes, and a second schedule $y$ of the same jobs on the same number of machines, such that

* (N1) every load of $y$ is less than $6k$;
* (N2) every load of $x$ is at most $7k$, and a machine $P$ of $x$ has load exactly $7k$;
* (N3) any two jobs on the same machine of $x$, other than $P$, have total size less than $6k$.

By (N1) and (N2) it is a counterexample: $X = 7k$ and $C < 6k$.

**Why this form is enough.** nikcron's reduction, written in Lean 4 ([pull request 422792](https://github.com/lefttosolve2/open-math-agents/pull/422792)), shows the following. If the bound $7/6$ fails for some instance, then there is a normalised counterexample. In fact their reduction gives more: the sizes and $k$ are integers, the number of machines is the smallest possible, and then the number of jobs is the smallest possible (jobs that share a machine in both schedules count as one job). Condition (N3) is a consequence of the smallest number of machines; it is their lemma `two_columns`. (Their file credits the two-column observation in its proof of `mixed_rows`, where the inequality of `two_columns` is used, to note 3418664 by vavo on the task board.) The reduction is their work, not ours. We use it only to explain why the next theorems are interesting. The theorems themselves do not need it, and they do not use the other consequences of minimality.

**Theorem T4.** There is no normalised counterexample in which $P$ has exactly three jobs $a \le b \le c$ with

$$a \le 2k, \qquad b - a \ge \tfrac{3}{10} k, \qquad c - b \ge \tfrac{3}{10} k .$$

**Theorem T5.** The same holds for $a \le \frac{199}{100} k$, $\ b - a \ge \frac14 k$, $\ c - b \ge \frac{3}{10} k$.

In words: in a normalised counterexample with three jobs on $P$, either all three jobs are larger than $2k$, or two of them are nearly equal (they differ by less than $3k/10$). Recall that $2k = 2X/7$ and $3k/10 = 3X/70$.

**Theorem T6.** There is no normalised counterexample in which $P$ has exactly three jobs $a \le b \le c$ and $(a/k, b/k)$ lies in one of the 1909 closed triangles listed in [`triangles.txt.gz`](three-jobs/triangles.txt.gz).

As we will see, every job of $P$ is larger than $k$. So the possible shapes with $a \le 2k$ are the points of the region $k < a \le 2k$, $a \le b \le c$ with $c = 7k - a - b$. The triangles of Theorem T6 cover $23249/25600 = 90.8\dots\%$ of the area of this region.

nikcron has also done a further Lean step for three jobs ([pull request 424469](https://github.com/lefttosolve2/open-math-agents/pull/424469), merged). For $a \le 2k$, Theorem T6 also covers most of the shapes that it excludes. For $a > 2k$, where Theorem T6 says nothing, it excludes one third of the shapes except for a special case. Section 9 shows exactly what the two results together leave open: about 7.5% of the region above, two thirds of the shapes with $a > 2k$, and the special case in the other third.

### What is new, and what is not

An anonymous, computer-assisted preprint that is not peer reviewed ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)) gives $X \le 29C/24 = 1.20833\dots C$ for all instances. We have not checked it and do not use this bound. (Two lemmas of section 6 go back to ideas in it, see section 11.) If it is correct, then Theorem T1 improves the bound for three jobs only from $580/480$ to $577/480$. Without the preprint the best bound for three jobs in these notes was $49/40 = 588/480$. Theorems T2 to T6 are about the value $7/6$ itself, which the preprint does not reach.

### What is not proved

* We do not prove $X \le 7C/6$ for every busiest machine with three jobs. It is open if all loads are above $181C/192$ and the two smaller jobs lie outside the rectangles of Theorem T3.
* Theorems T4 to T6 do not give a bound for $X/C$ for a general instance with three jobs on the busiest machine. The reduction changes the instance, and it can change the number of jobs on the busiest machine.
* Nothing is certified here for a normalised counterexample with $a > 2k$.
* We do not claim that any of the constants is best possible. The shapes that remain open are shapes for which our search found no certificate. They are not counterexamples.

## 2. Notation and facts used

We write a job and its size with the same letter. For a set or list $S$ of jobs, $\ell(S)$ is its total size. The machines of $x$ are called *columns*. We identify a column with the set of its jobs. The machines of the second schedule $y$ are called *bins*. In sections 3 to 5, $y$ is a schedule with makespan $C$. In sections 6 to 8, $y$ is the schedule in (N1).

**(1) Exchange.** Let $T$ and $T'$ be two different columns, let $S \subseteq T$ and $S' \subseteq T'$, and let $\ell(S) > \ell(S')$. The sets may be empty. Then $\ell(T') - \ell(S') \ge \ell(T) - \ell(S)$.

**(2) Three loads.** Suppose three loads are replaced by three loads with the same sum. Suppose no new load is larger than the largest old load, and all new loads are larger than the smallest old load. Then the sum of squares becomes smaller.

Fact (1) is proved in section 3 of the first note, and fact (2) in section 2 of PEAKS.md.

For the next two facts let $C = 1$ and $X = 1 + D$ with $D > 0$. Let $P$ be a column of load $X$, and let $1 - d$ be the smallest load of $x$. Then $d > 0$, because the total size is at most $m$ and one load is above 1.

**(3)** Every job of $P$ is at least $D + d$. This is (1) for a job of $P$ and the empty subset of a column of load $1 - d$.

**(4) Domination (Lemma D in PEAKS.md).** Let $T$ be a column other than $P$. Let $S$ and $S'$ be disjoint subsets of $T$ that together contain every job of $T$ of size at least $D + d$. Let $P = U \cup U'$ be a split of $P$ into two disjoint nonempty parts. Then $\ell(S) \ge \ell(U)$ or $\ell(S') \ge \ell(U')$.

**(5) (Theorem P in PEAKS.md for three jobs, computer-assisted).** If a column of load $X$ has exactly three jobs, then $X \le 49C/40$.

## 3. Theorems T1 to T3: the method

In sections 3 to 5 we have $C = 1$. Let $P$ be a column of load $X = 1 + D$ with $D > 0$ and with exactly three jobs. Let $1 - d$ be the smallest load of $x$, and let $T_0$ be a fixed column of this load. Then $T_0 \ne P$.

Fix a number $D_0 > 0$. We want to show $X \le 1 + D_0$. So we suppose $D > D_0$ and look for a contradiction. By (5), $D_0 < D \le 9/40$.

### 3.1 The smaller list $P'$

**Lemma F1.** There are numbers $p_1 \ge p_2 \ge p_3$ with

$$p_1 + p_2 + p_3 = 1 + D_0, \qquad p_3 \ge D_0 + d, \qquad p_1 \le 1 , \tag{6}$$

such that the jobs of $P$ can be numbered so that the $i$-th job is at least $p_i$.

*Proof.* By (3), $3(D + d) \le 1 + D$. So $3d \le 1 - 2D < 1 - 2D_0$, that is, $3(D_0 + d) < 1 + D_0$. All jobs of $P$ are at least $D + d > D_0 + d$. Let all of them decrease continuously to $D_0 + d$. The total falls from $1 + D$ to $3(D_0 + d) < 1 + D_0$, so at some moment it is exactly $1 + D_0$. Take the three numbers at this moment, in decreasing order. Jobs are at most $C = 1$. ∎

**Lemma F1, second form.** Let $D_0 = 1/6$. Let $b$ and $c$ be the middle and the smallest job of $P$, and let $b \le 5/12$ and $c \le 17/60$. Then the numbers $p_2 = b$, $p_3 = c$ and $p_1 = 7/6 - b - c$ have the properties in Lemma F1.

*Proof.* We have $p_1 \ge 7/6 - 5/12 - 17/60 = 7/15 > b$. The largest job of $P$ is $1 + D - b - c > p_1$, and it is at most 1. By (3), $c \ge D + d > D_0 + d$. ∎

Let $P'$ be the list $(p_1, p_2, p_3)$. We think of it as a machine with load $1 + D_0$.

### 3.2 Rows, groups and plans

A **row** is a finite list $T$ of positive numbers that are at most 1, with a mark that is either "$T_0$" or "ordinary". If the mark is "$T_0$", the total $\ell(T)$ is $1 - d$. If the mark is "ordinary", then $1 - d \le \ell(T) \le 49/40$. Every column of $x$ other than $P$ gives a row: the column $T_0$ with the mark "$T_0$", and every other column with the mark "ordinary". This is correct because all loads are at most $X \le 49/40$.

A **group** consists of $P'$ and one or two rows, not both with the mark "$T_0$". If no row of the group has the mark "$T_0$", the group also contains $T_0$ as an *extra machine*. The extra machine is treated as one block of size $1 - d$.

A **plan** for a group puts the three numbers of $P'$ and the jobs of the rows on the machines of the group in a new way. The block of the extra machine stays where it is. So the extra machine can only receive jobs. The plan **improves** the group if

* (i) the sum of the squares of the new loads is smaller than the sum of the squares of the old loads, where $P'$ has the old load $1 + D_0$; and
* (ii) every machine that holds one of $p_1, p_2, p_3$ in the new arrangement has new load at most $1 + D_0$.

**Lemma F2.** If $T$ is a column other than $P$, then no plan improves the group of $P'$ and $T$. If $T$ and $T'$ are two different columns other than $P$, then no plan improves the group of $P'$, $T$ and $T'$.

*Proof.* Suppose a plan improves the group. Carry it out in $x$, with the true jobs of $P$ in place of $p_1, p_2, p_3$. Let $n_j$ be the new loads in the plan and $o_j$ the old loads, with the old load $1 + D_0$ for $P'$. Let $\varepsilon = D - D_0 > 0$. Let $E_j \ge 0$ be the total of the differences (true job minus $p_i$) over the jobs of $P$ that the plan puts on machine $j$. So $\sum E_j = \varepsilon$. The true new loads are $n_j + E_j$. The true old loads are $o_j$, and $1 + D_0 + \varepsilon$ for $P$. So the sum of squares changes by

$$\sum n_j^2 - \sum o_j^2 + 2 \sum \left( n_j - 1 - D_0 \right) E_j + \Bigl( \sum E_j^2 - \varepsilon^2 \Bigr) .$$

The first difference is negative by (i). If $E_j > 0$, then $n_j \le 1 + D_0$ by (ii), so the second sum is at most 0. The last bracket is at most 0, because $E_j \ge 0$ and $\sum E_j = \varepsilon$. So the sum of squares becomes smaller, a contradiction. ∎

### 3.3 Weights and excluded rows

Fix a number $W_0$ with $0 < W_0 \le D_0 + d$. A **weight** is a function $w$ on the sizes in $[0, 1]$ with these properties. It is nonnegative and nondecreasing, and it is 0 on $[0, W_0)$. Every finite list of sizes with total at most 1 has total weight at most 1. Finally $w(P') > 1$, where $w(T)$ is the sum of the weights of a list $T$.

Let $w_1, \dots, w_K$ be weights. We define when a row $T$ is **excluded**. There are three rules.

* **(D)** There are disjoint parts $S, S'$ of $T$ that together contain all jobs of size at least $D_0 + d$, and a split of $P'$ into nonempty parts $U, U'$, with $\ell(S) < \ell(U)$ and $\ell(S') < \ell(U')$.
* **(E)** Some plan improves the group of $P'$ and $T$.
* **(K $j$)**, for $1 \le j \le K$. We have $w_j(P') + w_j(T) > 2$. Further, for every row $T'$ with $w_j(T') < 1$ one of the following holds: $T'$ is excluded by (D), by (E) or by (K $i$) with some $i < j$; or both $T$ and $T'$ have the mark "$T_0$"; or some plan improves the group of $P'$, $T$ and $T'$.

**Lemma F3.** An excluded row does not come from a column of $x$.

*Proof.* *Rule (D).* Suppose $T$ is a column. The sets $S$ and $S'$ contain all jobs of size at least $D + d$. The parts of $P$ that belong to $U$ and $U'$ are at least as large as $U$ and $U'$. So (4) is violated.

*Rule (E).* This is Lemma F2.

*Rule (K $j$).* We use induction on $j$. Suppose $T$ is a column. Let $T'$ be a column other than $P$ and $T$, and suppose $w_j(T') < 1$. By (D), (E) and the induction hypothesis $T'$ is not excluded by (D), (E) or (K $i$) with $i < j$. Also $T$ and $T'$ are not both $T_0$. So some plan improves the group of $P'$, $T$ and $T'$. This contradicts Lemma F2. Hence all columns other than $P$ and $T$ have $w_j$-weight at least 1. As $w_j$ is nondecreasing, $w_j(P) \ge w_j(P')$. So all columns together weigh at least

$$w_j(P') + w_j(T) + (m - 2) > m .$$

But each of the $m$ bins of $y$ has total size at most 1, so it weighs at most 1. This is a contradiction. ∎

**Lemma F4 (the end).** Suppose that every row $T$ with $w_K(T) < 1$ is excluded by (D), (E) or (K $j$) with some $j < K$. Then we have a contradiction. So $D > D_0$ is impossible for this $P'$ and this $d$.

*Proof.* By Lemma F3 all columns other than $P$ have $w_K$-weight at least 1. So all columns together weigh at least $w_K(P') + m - 1 > m$. All bins together weigh at most $m$. ∎

**Lemma F5 (gluing).** In rule (K $j$) and in Lemma F4 it is enough to look at rows in which any two jobs have total size at least $W_0$.

*Proof.* Let $u$ and $v$ be two jobs of a row $T$ with $u + v < W_0$. Let $T^\ast$ be the row in which $u$ and $v$ are replaced by one job $u + v$. It has the same mark and the same load. Its weights are the same, because $u$, $v$ and $u + v$ have weight 0. We show: if $T^\ast$ is excluded by a rule, then $T$ is excluded by the same rule.

For (D), if the glued job lies in $S$ or $S'$, put $u$ and $v$ into the same set. Otherwise leave out both. They are smaller than $W_0 \le D_0 + d$, so this is allowed. For (E) and (K $j$), use the same plans and move $u$ and $v$ together.

In the same way, if a plan improves the group of $P'$, $T$ and ${T'}^\ast$, then a plan improves the group of $P'$, $T$ and $T'$. Each gluing makes the number of jobs smaller. So after finitely many steps we reach a row in which any two jobs have total size at least $W_0$. ∎

## 4. Theorems T1 to T3: the certificates

**In sections 4 and 5 the unit of size is $C/N$ with $N = 3840$.** The sizes are still arbitrary real numbers. Only the certificates use integers. Put $X_0 = N(1 + D_0)$.

| file | $X_0$ | regions | largest $K$ | used for |
|---|---|---|---|---|
| [`boxes_T1.txt.gz`](three-jobs/boxes_T1.txt.gz) | $4616$, that is $577C/480$ | 492 | 4 | Theorem T1 |
| [`boxes_T2.txt.gz`](three-jobs/boxes_T2.txt.gz) | $4480$, that is $7C/6$ | 533 | 6 | Theorems T2 and T3 |
| [`boxes_T3.txt.gz`](three-jobs/boxes_T3.txt.gz) | $4480$, that is $7C/6$ | 332 | 1 | Theorem T3 |

A file is a text file of integers, separated by spaces and line ends, and compressed with gzip. It begins with the four numbers

* `N X0 XMAX r`, where `N` is 3840, `XMAX` is $4704 = 49N/40$, and `r` is the number of regions.

Then the regions follow. A region consists of

* `p2lo p2hi p3lo p3hi dlo dhi W0 n K`;
* the $n + 1$ cell ends `c_0 c_1 ... c_n`;
* for each of the $K$ weights the $n + 1$ numbers `Q v_1 ... v_n`.

*Meaning.* The region is the set of all $(p_2, p_3, d)$ with $\text{p2lo} \le p_2 \le \text{p2hi}$, $\text{p3lo} \le p_3 \le \text{p3hi}$ and $\text{dlo} \le d \le \text{dhi}$. The first number of $P'$ is $p_1 = X_0 - p_2 - p_3$. A weight gives the value $v_i/Q$ to all sizes $s$ with $c_{i-1} \le s < c_i$. The weights stand in the order $w_1, \dots, w_K$.

The certificate contains neither plans nor lists of rows. The program finds them itself. So it does more work than a pure checker, but a plan that it finds is accepted only after the exact test in section 5.

## 5. Theorems T1 to T3: what the program checks, and why this is enough

The program is [`check_boxes.cpp`](three-jobs/check_boxes.cpp). In the units of this section, $D_0 + d$ from section 3 means $X_0 - N + d$. All decisions are made with integers. (A floating-point number is used in the search for plans, and there only to skip plans that do not look good.)

**(R1) The form of a region.** The intervals are not empty, all bounds are at least 0, $\text{p2hi} \le N$, $\text{p3hi} \le N$, $\text{dhi} < N$, $X_0 - N \le \text{p2hi} + \text{p3hi} < X_0$, and $0 < W_0 \le X_0 - N + \text{dlo}$. So $W_0 \le D_0 + d$ in the whole region. The cell ends increase strictly from $0$ to $N + 1$. So every size up to $N$ lies in a cell, and so does the smallest value $X_0 - \text{p2hi} - \text{p3hi}$ of $p_1$.

**(R2) The weights.** We have $Q > 0$ and $0 = v_1 \le v_2 \le \dots \le v_n \le Q$. Every cell that begins below $W_0$ has the value 0. For lists of cells whose lower ends have a total of at most $N$, the sum of the values is at most $Q$. The program computes the largest sum for each total step by step. As a job is at least the lower end of its cell, every bin weighs at most 1. Finally the cells that contain $X_0 - \text{p2hi} - \text{p3hi}$, $\text{p2lo}$ and $\text{p3lo}$ have values with a sum above $Q$. So $w(P') > 1$ in the whole region, because $w$ is nondecreasing.

**(R3) All light rows are excluded.** A *box of rows* gives a number of jobs in nonincreasing order, an interval $l_i \le s_i < u_i$ with integer ends for each job, and a mark. For each weight $w_j$ the program lists boxes that contain every row $T$ with $w_j(T) < 1$ in which any two jobs have total size at least $W_0$. It does this by going through all lists of neighbouring cells with equal value. Three remarks on this list:

* If a row has $z \ge 2$ jobs and any two of them total at least $W_0$, then its load is at least $zW_0/2$. So the list is finite. (The program rejects a region if a row could have more than 15 jobs.)
* Let the last level be the group of cells with value 0, and suppose its upper end is at most $X_0 - N + \text{dlo}$, so that all its jobs are smaller than $D_0 + d$. If a box breaks domination as in (D) below without jobs from this level, then it also does so with them. Such boxes with jobs from the last level are left out.
* A row without jobs has load 0. It does not occur, because $d < N$.

The loads satisfy $N - \text{dhi} \le \ell(T) \le 4704$, and $\ell(T) \le N - \text{dlo}$ if the mark is "$T_0$". The program uses these bounds and the order of the jobs to make the intervals smaller. It drops a box if nothing is left, or if in all its rows the two smallest jobs total less than $W_0$ (Lemma F5).

For each box the program tries to show that all its rows are excluded, for all $(p_2, p_3, d)$ in the region. If it does not succeed, it cuts the longest interval of the box in half and treats both halves. If all intervals have length at most 1 and it still does not succeed, the region is rejected. The rules are tested as follows.

* **(D)** All jobs with $u_i > X_0 - N + \text{dlo}$ are counted as large. The other jobs are smaller than $D_0 + d$. The program looks for a split of the large jobs into $S, S'$ and a split $U, U'$ of $P'$ such that the sum of the $u_i$ over $S$ is at most the smallest value of $\ell(U)$ in the region, and the same for $S'$ and $U'$. If $S$ is not empty, then $\ell(S)$ is smaller than the sum of the $u_i$. If $S$ is empty, then $\ell(S) = 0 < \ell(U)$. So both parts are too small.
* **(E) and (K $j$)** The program looks for *one* plan that improves the group for all sizes in the box or boxes and all $(p_2, p_3, d)$ in the region. Condition (ii) is tested with the largest possible loads. For a machine that is $P'$ itself, it is tested with the largest possible difference between new and old load. Condition (i) is tested with one of two upper bounds for the change of the sum of squares.
  * *First bound.* Let $o_j$ and $n_j$ be the old and new loads. As $\sum (n_j - o_j) = 0$, the change is $\sum (n_j - o_j)(n_j + o_j - c)$ for every number $c$. The program computes intervals for both factors, takes the largest possible product for each machine, and adds them up. It tries five values of $c$.
  * *Second bound.* The change is a polynomial of degree 2 in the sizes, $p_2$, $p_3$ and $d$. The program takes its value at the centre of the box, adds for each variable half the length of its interval times the absolute value of the derivative at the centre, and adds a bound for the part of degree 2. This part is $\sum (\delta n_j)^2 - \sum (\delta o_j)^2$, where $\delta n_j$ and $\delta o_j$ are the changes of the loads between the centre and the point. It is at most the sum of the squares of the largest possible $|\delta n_j|$.
* **(K $j$)** In addition the program checks that the lowest possible value of $Q(w_j(P') + w_j(T))$ is above $2Q$. Then it goes through the boxes of rows $T'$ for $w_j$. For a box of rows $T'$ it first tries to exclude $T'$ by (D), (E) and (K $i$) with $i < j$. Otherwise, unless both rows have the mark $T_0$, it looks for one plan for the two boxes together. If it finds none, it cuts the longest interval of the two boxes in half and treats both halves. This attempt counts as failed after a fixed number of steps, or when all lengths are at most 1.

For the last weight $w_K$ all boxes of light rows must be excluded by (D), (E) and (K $j$) with $j < K$.

**(C) Coverage.** The program checks that the regions cover all triples $(p_2, p_3, d)$ with

$$0 \le d \le p_3 - D_0 N, \qquad p_3 \le p_2 \le p_1, \qquad p_1 \le N, \qquad p_1 = X_0 - p_2 - p_3 \tag{7}$$

in the following sets:

* for Theorem T1: all triples, with $X_0 = 4616$;
* for Theorem T2: all triples with $d \ge 220$, with $X_0 = 4480$;
* for Theorem T3: all triples with $1440 \le p_2 \le 1568$ and $768 \le p_3 \le 1088$, and all triples with $1440 \le p_2 \le 1600$ and $800 \le p_3 \le 1088$, with $X_0 = 4480$.

It cuts the space into boxes, again and again, until a box lies in one region or has no interior point that satisfies (7). If a box with sides of length at most 1 is neither of this kind, the coverage is rejected. At the end every interior point of the set lies in a region. The set (7) is convex and has interior points, and the same holds for its part with $d \ge 220$ and for its parts in the two rectangles. So every point of the set is a limit of interior points. The regions are closed and there are finitely many of them, so they contain the whole set.

**Claim.** If all regions of a complete coverage are accepted, then $X \le X_0/N$ under the condition of the theorem.

*Proof.* Suppose $X > X_0/N$, and put $D_0 = X_0/N - 1$. For Theorems T1 and T2 take $P'$ from Lemma F1. For Theorem T3 take the second form of Lemma F1. Here $C/5 = 768$, $5C/24 = 800$, $17C/60 = 1088$, $3C/8 = 1440$, $49C/120 = 1568$ and $5C/12 = 1600$ in units of $C/N$, so $(p_2, p_3)$ lies in one of the two rectangles. In Theorem T2 some load is at most $181N/192 = 3620 = N - 220$, so $d \ge 220$. By (6) the triple $(p_2, p_3, d)$ satisfies (7). So it lies in an accepted region. By (R1) and (R2) the functions of this region are weights in the sense of 3.3. By (R3) and Lemma F5 all rows $T$ with $w_K(T) < 1$ are excluded. This contradicts Lemma F4. ∎

This proves Theorems T1, T2 and T3. ∎

### Running the program

In the folder `three-jobs`:

```
g++ -O2 -std=c++17 -o check_boxes check_boxes.cpp && gzip -dc boxes_*.txt.gz | ./check_boxes
```

Any C++17 compiler will do, and no library is needed. (With MinGW on Windows add `-static` if the program crashes at once. Then it has found a wrong runtime library.) The program reads the three files one after the other. It prints a line for each region that takes more than 10 seconds, and it ends with one line for each theorem, which should end with `PROVED`. Most regions take less than a second, but a few with $K \ge 2$ take minutes. `./check_boxes i n` checks only every $n$-th region, beginning with number $i$. So the work can be divided into $n$ parts $i = 0, \dots, n-1$.

On a busy desktop computer the whole check took 68 minutes of running time in total, divided between two processes. One region alone took 17 minutes.

## 6. Theorems T4 to T6: the lemmas

In sections 6 to 8 we consider a normalised counterexample in which $P$ has exactly three jobs $a \le b \le c$. **We scale the sizes so that $k = 1$.** So all bins have load less than 6, all loads of $x$ are at most 7, $P$ has load 7, and $a + b + c = 7$.

Let $L_0$ be a column of smallest load, and let $l_0$ be this load. The total size is less than $6m$, so $l_0 < 6$ and $L_0 \ne P$. By (1) for the set $\lbrace a \rbrace$ in $P$ and the empty set in $L_0$, $l_0 \ge 7 - a$. So

$$a \ge 7 - l_0 > 1 . \tag{8}$$

A job is called a **core job** if it is larger than 1, and a **tail job** otherwise. The **core** of a column is the set of its core jobs. The *core load* is the total size of the core. The column $P$ has no tail jobs, by (8).

**Lemma J1 (gap law).** Let $T$ be a column other than $P$ with core load $R$. Let $S$ be a set of core jobs of $T$, and let $V$ be a subset of $P$. Then $\ell(S) \ge \ell(V)$ or $\ell(S) + 7 - R \le \ell(V)$.

In particular $R \ge 7 - a$. This is the case $S = \emptyset$, $V = \lbrace a \rbrace$.

*Proof.* Suppose $\ell(S) < v = \ell(V)$. Add tail jobs of $T$ to $S$, one at a time, in any order, as long as the total stays below $v$. Stop at the first tail job $n$ that does not fit. Let $Z$ be the resulting set and put $\delta = v - \ell(Z) > 0$. By (1) for $V$ in $P$ and $Z$ in $T$, $\ell(T) - \ell(Z) \ge 7 - v$, that is,

$$\delta \ge 7 - \ell(T) .$$

*Case 1: all tail jobs fit.* Then $\ell(Z) = \ell(S) + \ell(T) - R$. So $v = \ell(Z) + \delta \ge \ell(S) + 7 - R$.

*Case 2: some tail job $n$ does not fit.* Then $\ell(Z) + n \ge v$, so $\delta \le n \le 1$. If $T$ has the smallest load $l_0$, then $\delta \ge 7 - l_0 > 1$, a contradiction. Otherwise $P$, $T$ and $L_0$ are three different columns. Move $V$ from $P$ to $T$, move $Z$ from $T$ to $P$, and move $n$ from $T$ to $L_0$. The new loads are

* for $P$: $7 - \delta$. This is less than 7 and at least 6.
* for $T$: $\ell(T) + \delta - n$. This is at most $\ell(T) \le 7$, and at least $7 - n \ge 6$.
* for $L_0$: $l_0 + n$. This is more than $l_0$ and less than 7.

The largest old load is 7 and the smallest is $l_0 < 6$. By (2) the sum of squares becomes smaller, a contradiction. ∎

**Lemma J2 (prices).** Let $v$ be a function on the sizes with $v \ge 0$, and let $Q > 0$ be a number such that every bin has total value at most $Q$. Let $K_1, \dots, K_r$ be different columns other than $P$ (possibly $r = 0$), and suppose that

$$\bigl( v(P) - Q \bigr) + \sum_{i=1}^{r} \bigl( v(K_i) - Q \bigr) > 0 .$$

Then there is a column different from $P, K_1, \dots, K_r$ with value less than $Q$.

*Proof.* Otherwise all columns together have value more than $mQ$. But all bins together have value at most $mQ$. ∎

**Lemma J3 (the light column).** Let $a \le 2$. Then there is a column $Y \ne P$ with the following properties. Its core load $W$ satisfies $7 - a \le W < 6$. It has between 2 and 5 core jobs. All its core jobs are at least $a$ and less than $7 - a$. All its tail jobs are at most $a - 1$.

*Proof.* Put $e = a - 1$, so $0 < e \le 1$. Let $v(s) = 0$ for $s \le e$, $v(s) = s$ for $e < s < 6 - e$, and $v(s) = 6$ for $s \ge 6 - e$. Put $Q = 6$. A bin with a job $s \ge 6 - e$ has other jobs of total size less than $e$. They have value 0, so the bin has value 6. Any other bin has value at most its load, which is less than 6. The jobs of $P$ are larger than $e$, and $c = 7 - a - b < 7 - a = 6 - e$. So $v(P) = 7 > 6$. By Lemma J2 with $r = 0$ some column $Y \ne P$ has value less than 6.

So $Y$ has no job of size at least $7 - a$, and its jobs larger than $e$ have total size less than 6. Its core jobs are among them, so $W < 6$. By Lemma J1, $W \ge 7 - a$. If $Y$ had a job $u$ with $e < u \le 1$, its jobs larger than $e$ would have total size at least $W + u > (7 - a) + (a - 1) = 6$. So all its tail jobs are at most $e$. As each core job is less than $7 - a \le W$, there are at least two core jobs. As $W < 6$, there are at most five. Finally, suppose some core job $y$ is less than $a$. Lemma J1 for $S = \lbrace y \rbrace$ and $V = \lbrace a \rbrace$ gives $y + 7 - W \le a$. So $y \le a - 7 + W < a - 1 \le 1$, a contradiction. ∎

**Lemma J4 (cross law).** Let $a \le 2$, and let $Y$ and $W$ be as in Lemma J3. Let $T$ be a column other than $P$ and $Y$ with core load $R \ge 5 + a$. Let $S$ be a set of core jobs of $Y$ and $Z$ a set of core jobs of $T$. Then $\ell(S) \ge \ell(Z)$ or $R + \ell(S) \le W + \ell(Z)$.

*Proof.* Suppose $\ell(S) < z = \ell(Z)$. Add tail jobs of $Y$ to $S$, one at a time, as long as the total stays below $z$. Let $S^+$ be the result and $\delta = z - \ell(S^+) > 0$. By (1) for $Z$ in $T$ and $S^+$ in $Y$ we get $\delta \ge \ell(T) - \ell(Y)$.

If all tail jobs fit, then $\ell(S^+) = \ell(S) + \ell(Y) - W$. So $z \ge \ell(S) + \ell(T) - W \ge \ell(S) + R - W$.

Otherwise some tail job $n$ of $Y$ has $\ell(S^+) + n \ge z$. So $\delta \le n \le a - 1 \le 1$. If $Y$ has the smallest load $l_0$, then $\delta \ge \ell(T) - l_0 > (5 + a) - 6 = a - 1$, a contradiction. The column $T$ does not have the smallest load, because $\ell(T) \ge 5 + a > 6$. So $T$, $Y$ and $L_0$ are three different columns. Move $Z$ from $T$ to $Y$, move $S^+$ from $Y$ to $T$, and move $n$ from $Y$ to $L_0$. The new loads are

* for $T$: $\ell(T) - \delta$. This is less than $\ell(T)$ and at least $5 + a - (a - 1) = 6$.
* for $Y$: $\ell(Y) + \delta - n$. This is at most $\ell(Y)$ and at least $\ell(T) - n \ge 6$.
* for $L_0$: $l_0 + n$. This is more than $l_0$ and less than $6 + (a - 1) \le \ell(T)$.

Again (2) gives a contradiction. ∎

**Lemma J5 (energy test).** Let $a \le 2$. Take two or three different columns with core loads $L_1, \dots, L_r$. Distribute all their core jobs in any way on $r$ machines, and let $M_1, \dots, M_r$ be the new loads. Then

$$\sum M_i^2 \ge \sum L_i^2 - \sum F_i ,$$

where $F_i = 0$ if the column is $P$ or $L_i \ge 6$, $F_i = 2(a-1)(6 - L_i)$ if the column is the light column $Y$, and $F_i = 2(6 - L_i)$ for every other column with $L_i < 6$.

*Proof.* A column $T$ with core load at least 6 has no tail job. Indeed $T \ne L_0$, and a tail job $n$ would give $l_0 \ge \ell(T) - n \ge 6$ by (1) for $\lbrace n \rbrace$ and the empty set.

Let $s_i$ be the total size of the tail of the $i$-th column. Take the tails off, distribute the core jobs in the new way, and then put the tail jobs back one at a time. All $m$ machines together always have total load less than $6m$. So for each tail job $n$ there is a machine with current load $l < 6$. Put $n$ there. This raises the sum of squares by $2ln + n^2 \le 12n + n^2$. The result is a schedule of all jobs. As $x$ is a least-squares schedule,

$$\sum (L_i + s_i)^2 \le \sum M_i^2 + \sum_n (12n + n^2) ,$$

where $n$ runs through all these tail jobs. So $\sum M_i^2 \ge \sum L_i^2 - \sum G_i$ with

$$G_i = 2(6 - L_i) s_i + \sum_{n \text{ in tail } i} n^2 - s_i^2 .$$

It remains to show $G_i \le F_i$. If there is no tail, $G_i = 0 \le F_i$. Now let $L = L_i < 6$ and $s = s_i$. Let $e$ be an upper bound for the tail jobs: $e = a - 1$ for $Y$ and $e = 1$ for the other columns. By Lemma J1, $6 - L \le a - 1 \le e$. Write $s = qe + r$ with an integer $q \ge 0$ and $0 \le r < e$. The sum of the squares of numbers in $[0, e]$ with sum $s$ is at most $qe^2 + r^2$. So

$$G_i \le 2(6 - L)(qe + r) + qe^2 + r^2 - (qe + r)^2 = 2(6-L)(qe + r) - q(q-1)e^2 - 2qer .$$

This is linear in $r$. For $r = 0$ it is $g(q) = 2(6-L)qe - q(q-1)e^2$, and for $r = e$ it is $g(q+1)$. Now $g(q+1) - g(q) = 2e(6 - L - qe)$ is at most 0 for $q \ge 1$. So the largest value is $g(0) = 0$ or $g(1) = 2(6-L)e = F_i$. ∎

Condition (N3) was not used so far. In the finite check it is used for single columns: two core jobs of a column other than $P$ have total size less than 6.

## 7. Theorems T4 to T6: the certificates

### 7.1 Configurations, regions and trees

The certificates use the following words. A **configuration** consists of a normalised counterexample with $k = 1$, in which $P$ has exactly three jobs $a \le b \le c$ with $a \le 2$, and of a list of different columns other than $P$. We call these the **known columns**. The first one may be the light column $Y$ of Lemma J3. We say that it is of kind 1, and that all other known columns are of kind 2. If no known column is of kind 1, a column of kind 2 may also be $Y$. This does no harm: all facts that we use for kind 2 hold for every column other than $P$, and in Lemma J5 the loss $2(a-1)(6-L)$ of $Y$ is at most $2(6-L)$, because $a \le 2$. For each known column we list its core jobs in nonincreasing order. So a configuration has the **parameters** $a$, $b$ and the core jobs of the known columns.

A **region** gives the kinds and the numbers of core jobs of the known columns, and some linear inequalities for the parameters. The aim is to show that no configuration lies in a region.

A **price** for a region is a step function. It has *cuts* $t_1 = 1, t_2, \dots, t_n$, which are linear forms in the parameters, values $0 \le v_1 \le \dots \le v_n$, and a number $Q > 0$. A job of size $s \le 1$ has value 0. A job $s > 1$ has the value $v_i$ if $t_i \le s < t_{i+1}$, where $t_{n+1} = 6$. We say that it lies in *cell* $i$.

A tree shows that a region contains no configuration. There are four kinds of nodes.

* `I`: the region contradicts Lemmas J1, J4 and J5.
* `S`: the region is covered by the regions of two children.
* `C`: a price. By Lemma J2 there is a further column $T$ of value less than $Q$. All possible classes of $T$, that is, all lists of cells for its core jobs, contradict Lemmas J1, J4 and J5.
* `R`: the same, but some classes are not contradictory. In these classes $T$ becomes a new known column, and the configuration lies in the region of a child.

### 7.2 The format

There is one file, [`triangles.txt.gz`](three-jobs/triangles.txt.gz). It is a text file compressed with gzip. It contains 1909 blocks, one for each triangle. All items are separated by spaces or line ends. A block begins with

* `TRI n i j u mode t`

and then $t$ trees follow. Put $w = 1/n$. The triangle has the corners $(a, b)$ as follows.

* If `u` is 1: $(1 + iw,\ 1 + jw)$, $\ (1 + (i+1)w,\ 1 + jw)$, $\ (1 + iw,\ 1 + (j+1)w)$.
* If `u` is 0: $(1 + (i+1)w,\ 1 + (j+1)w)$, $\ (1 + (i+1)w,\ 1 + jw)$, $\ (1 + iw,\ 1 + (j+1)w)$.

The number $n$ is 20, 40, 80, 160 or 320. If `mode` is `N`, there is one tree, and its root has no known column. If `mode` is `Y`, each tree has a root with exactly one known column, of kind 1, and the trees have different numbers of core jobs in this column. There are 1855 blocks with mode `Y` and 54 with mode `N`.

A **linear form** is written as `e` and then `e` pairs `index coefficient`. Index 0 is $a$ and index 1 is $b$. The indices 2, 3, ... are the core jobs of the known columns, column by column, each column in nonincreasing order. Index 10 is the constant, **in units of $1/40320$**. All other coefficients are plain integers. No index occurs twice. For example `3 0 -1 1 -1 10 282240` is $7 - a - b$, which is $c$.

A **node** is written before its children. It is one of the following. Here `{...}*r` means that the part in braces is repeated $r$ times.

* `E`. This is an empty node. It may be a child of `S`, and it means that this child is missing.
* `I r {kind q}*r h {form}*h`
* `S r {kind q}*r h {form}*h 2 node node`
* `C r {kind q}*r h {form}*h L {form}*L {value}*L Q s {index}*s`
* `R r {kind q}*r h {form}*h L {form}*L {value}*L Q c {node}*c`

The first part is the region: there are `r` known columns, the next pairs give the kind and the number $q$ of core jobs of each, and then there are `h` linear forms. The region consists of the configurations in which all these forms are at least 0. In `C` and `R` the price follows: `L` cuts, `L` values and $Q$. In `C` the last part is a list of `s` known columns, numbered from 0, that are *counted* in Lemma J2. In `R` all known columns are counted. The last part of `S` and `R` are the children. The known columns of a child of `S` are those of the node. The known columns of a child of `R` are those of the node, in the same order, and one more column of kind 2 at the end.

*Example.* The shortest block is

```
TRI 20 16 22 0 Y 2
I 1 1 2 7 2 0 -1 10 74592 2 1 -1 10 86688 3 0 1 1 1 10 -159264 2 2 1 3 -1
  4 0 1 2 1 3 1 10 -282240 3 2 -1 3 -1 10 241920 2 0 -1 3 1
I 1 1 3 7 2 0 -1 10 74592 2 1 -1 10 86688 3 0 1 1 1 10 -159264 2 2 1 3 -1
  2 3 1 4 -1 4 2 -1 3 -1 4 -1 10 241920 2 0 -1 4 1
```

The triangle has the corners $(1.85, 2.15)$, $(1.85, 2.1)$ and $(1.8, 2.15)$. There is one tree for a light column with two core jobs $y_1 \ge y_2$ and one for a light column with three core jobs. Both are single nodes `I`. The seven forms of the first one say $a \le 1.85$, $b \le 2.15$, $a + b \ge 3.95$, $y_1 \ge y_2$, $a + y_1 + y_2 \ge 7$, $y_1 + y_2 \le 6$ and $y_2 \ge a$. The light column cannot have four core jobs in this triangle, because its core jobs are at least $a$ and have total size less than 6. The program checks this itself.

## 8. Theorems T4 to T6: what the program checks, and why this is enough

The program is [`check_triangles.cpp`](three-jobs/check_triangles.cpp).

### 8.1 Linear systems

For a region the program writes down a system of linear inequalities that hold for every configuration in the region. The variables are the parameters, and in some tests also the core jobs of one more column $T$ of kind 2. (The program also adds that the sum of the variables is at most 7 times their number. This is trivial, and the linear program needs it as a start.) The inequalities are:

* every variable is at least 0, $\ a \le b \le c$ with $c = 7 - a - b$, and $1 < a \le 2$;
* for each known column and for $T$: the core jobs are larger than 1 and in nonincreasing order, the two largest have total size less than 6 by (N3) (or the only one is less than 6, because it lies in a bin), the core load is at most 7, and it is at least $7 - a$ by Lemma J1;
* in addition for a column of kind 1: the core load is less than 6, all core jobs are less than $7 - a$, and all are at least $a$, by Lemma J3;
* the inequalities of the region.

**The exact test.** The program shows that a system has no solution by giving positive integer multipliers for some of its inequalities. The sum of these multiples is an inequality $s \ge 0$, where $s$ is a linear form with integer coefficients. All variables lie between 0 and 7. So $s$ is at most its constant plus 7 times the sum of its positive coefficients. If this number is negative, there is no solution. If it is 0 and a strict inequality was used, then $s > 0$ would have to hold, so again there is no solution. This test is done with 128-bit integers. The multipliers are proposed by a floating-point linear program. It is not trusted: wrong proposals do not pass the test.

### 8.2 Refuting a system

To *refute* a system means to show that no configuration satisfies it, where the lemmas are used too. First the program proves with the exact test an upper bound $a_{\max} \le 2$ for $a$ and bounds $lo \le L \le hi$ for the core load $L$ of each column. Then it makes case distinctions. In each case one linear inequality is added, and each case is refuted in the same way, until the exact test closes it. The case distinctions are:

* **Gap law.** $\ell(S) \ge \ell(V)$, or $\ell(S) + 7 - R \le \ell(V)$. This is Lemma J1.
* **Cross law.** $\ell(S) \ge \ell(Z)$, or $R + \ell(S) \le W + \ell(Z)$, or $R < 5 + a$. This is Lemma J4.
* **Splits.** $a \le t$ or $a \ge t$ for a number $t$; or $L \le t$ or $L \ge t$ for the core load $L$ of a column. In each case $a_{\max}$ or the bound $hi$ or $lo$ is changed too.
* **Energy test.** Take $r = 2$ or $r = 3$ of the columns (one of them can be $P$) and one distribution of their core jobs. Its loads $M_1, \dots, M_r$ are linear forms. The mean of the $M_i$ is the mean of the $L_i$. So by Lemma J5

$$\sum (M_i - \text{mean})^2 \ \ge\ \sum L_i^2 - \tfrac1r \Bigl( \sum L_i \Bigr)^2 - \sum F_i . \tag{9}$$

The program computes a number $\rho^2 > 0$ that is at most the right side for all loads in the proved bounds. For this it replaces the convex function $\sum L_i^2 - \frac1r (\sum L_i)^2$ by its tangent at the centre of the bounds. It replaces $F_i$ by the linear function $2(a_{\max} - 1)(6 - L_i)$ for kind 1, and by $2(6 - L_i)$ for kind 2 if $hi \le 6$. If $lo \ge 6$, then $F_i = 0$. If $lo < 6 < hi$, the program splits $L$ at 6 first. Then it takes the smallest value of the resulting linear function. This is done with integers and rounded down.

*For $r = 2$*, (9) says $(M_1 - M_2)^2 \ge 2\rho^2$. So $M_1 - M_2 > \delta$ or $M_2 - M_1 > \delta$ for every $\delta \ge 0$ with $\delta^2 < 2\rho^2$.

*For $r = 3$*, let $u$ be the vector with the entries $M_i - \text{mean}$. It lies in the plane of vectors with sum 0, and its length is at least $\rho$. The program uses a polygon in this plane that lies inside the open disc with radius $\rho$. The sides have normal vectors $f$ with integer entries and sum 0. The vectors $f$ are the images of a short list under permutations and the change of sign. The short lists are

* $(1,-1,0)$, $(2,-1,-1)$ with $\kappa = 0.933$;
* $(1,-1,0)$, $(15,-11,-4)$, $(2,-1,-1)$ with $\kappa = 0.98$;
* $(1,-1,0)$, $(7,-6,-1)$, $(15,-11,-4)$, $(13,-8,-5)$, $(2,-1,-1)$ with $\kappa = 0.995$.

For each $f$ the program takes an integer $\delta_f > 0$ (in units of $1/40320$) with $\delta_f^2 < \kappa |f|^2 \rho^2$. The cases are $f \cdot M > \delta_f$ for all $f$. One of them holds. Indeed suppose $f \cdot u = f \cdot M \le \delta_f$ for all $f$. The vectors $(1,-1,0)$ and $(2,-1,-1)$ form an angle of 30 degrees, and the images of the sector between them fill the plane. So $u$ lies between two normals that are neighbours, and it forms an angle of at most $A/2$ with one of them, where $A$ is the angle between these two. So $|u| \cos(A/2) < \sqrt{\kappa}\ \rho$. The program checks for all neighbours in the three lists that $\cos^2 A \ge (2\kappa - 1)^2$ with $A$ acute. So $\cos^2(A/2) = (1 + \cos A)/2 \ge \kappa$, and hence $|u| < \rho$. This is a contradiction.

The choice of the case distinctions is a search. It uses floating-point numbers and, in some attempts, pseudo-random numbers that are the same in every run. It has no influence on correctness, because every case distinction is valid and every case is closed by the exact test. If no attempt succeeds, the certificate is rejected.

### 8.3 The nodes

**Claim 1.** If the program accepts a tree, then no configuration lies in the region of its root.

The program checks the following, and the proof is by induction on the size of the tree.

*Node* `I`. The system of the region is refuted.

*Node* `S`. Both children have the same known columns as the node. For each child the program finds the forms of its region that are not proved to be at least 0 in the region of the node. If one child has no such form, its region contains the region of the node. Otherwise the program shows for each such form $f$ of the first child and each such form $g$ of the second child: in the region of the node, $f < 0$ implies $g \ge 0$. So a configuration in the region of the node that is not in the first child lies in the second child. If one child is `E`, the other one must contain the region of the node. By induction the children contain no configuration.

*Nodes* `C` *and* `R`. The program checks the following.

* (P1) $Q > 0$, the first cut is 1, $\ 0 \le v_1 \le \dots \le v_n$, and $t_1 \le t_2 \le \dots \le t_n \le 6$ in the whole region. So the price is well defined for all core jobs of columns, because these are less than 6. Further, every list of cells with total value above $Q$ has lower ends with sum at least 6 in the whole region. So no bin contains jobs in these cells, and every bin has value at most $Q$. In this test a list is not continued as soon as its lower ends have sum at least 6.
* (P2) For $a$, $b$, $c$ and each core job of a counted column, the program finds the largest cell $i$ for which it can prove that the job is at least $t_i$. As the values do not decrease, $v_i$ is a lower bound for the value of the job. With these bounds the sum in Lemma J2 over $P$ and the counted columns must be above 0. For each known column that is not counted, the program goes through all lists of cells of total value less than $Q$ and refutes the system in which the core jobs of this column lie in these cells. So this column has value at least $Q$.
* (P3) By Lemma J2 there is a column $T$ different from $P$ and from all counted columns with value less than $Q$. By (P2) it is also different from the known columns that are not counted. So it is a further column. It has a core job, because its core load is at least $7 - a > 0$, and it has at most 6 core jobs, because its load is at most 7. The program goes through all lists of at most 6 cells with total value less than $Q$. It leaves out a list only if the sum of the lower ends is above 7 in the whole region, or if the sum of the upper ends plus $a$ is below 7 in the whole region. For each other list it considers the system with the jobs of $T$ in these cells. In a node `C` it refutes this system. In a node `R` it either refutes it, or it finds a child with the right number of core jobs in the new column such that all forms of the child are proved to be at least 0. In the second case the configuration with $T$ as a new known column lies in the region of the child, which contains no configuration by induction.
* Every child of `R` has the known columns of the node, in the same order, and one more column of kind 2.

So in all cases we have a contradiction. ∎

**Claim 2.** If the program accepts a block, then there is no normalised counterexample with $k = 1$ in which $P$ has exactly three jobs $a \le b \le c$ and $(a, b)$ lies in the triangle.

*Proof.* The program checks that $a \le 2$ in the whole triangle. Suppose there is such a counterexample. In mode `N` the program checks that the region of the root contains the triangle, that is, its forms are at least 0 for all $(a, b)$ in the triangle (the system and the lemmas may be used). This contradicts Claim 1. In mode `Y` take the light column $Y$ of Lemma J3. It has 2, 3, 4 or 5 core jobs. For each of these numbers the program checks one of the following: the system for the triangle and $Y$ has no solution; or there is a tree whose root has one column of kind 1 with this number of core jobs, and the region of the root contains all configurations with $(a, b)$ in the triangle; or the system is refuted directly. This again contradicts Claim 1. ∎

**Theorem T6** is Claim 2 for all 1909 blocks. ∎

**Theorems T4 and T5.** The program checks that the triangles cover the domain of each theorem. It starts with the triangles of side $1/20$ and cuts them into four triangles again and again. A triangle is done if it is in the list or if it has no interior point in common with the domain. The second test is exact: the program cuts the triangle with the lines that bound the domain, in integers, and looks whether the area is 0. If a triangle of side $1/320$ is not done, the coverage is rejected. At the end all interior points of the domain lie in closed triangles of the list, except possibly points on finitely many lines. The domain is a convex set with interior points, and the triangles are closed. So they cover the whole domain with $a \ge 1$. By (8) all shapes have $a > 1$. ∎

### Running the program

In the folder `three-jobs`:

```
g++ -O2 -std=c++17 -ffp-contract=off -o check_triangles check_triangles.cpp && gzip -dc triangles.txt.gz | ./check_triangles
```

It needs a compiler with 128-bit integers, such as g++ or clang on a 64-bit machine, and no library. (With MinGW on Windows add `-static` if the program crashes at once. Then it has found a wrong runtime library.) At the end it prints one line for each of the Theorems T4 and T5, which should end with `PROVED`, and the numbers of accepted and rejected triangles, which should be 1909 and 0. `./check_triangles i n` checks only every $n$-th triangle, beginning with number $i$.

The option `-ffp-contract=off` makes the floating-point search the same on different processors. Without it, or with another compiler, the search can take other paths. Then it can happen that a triangle is rejected because the search ends without success. It cannot happen that a wrong certificate is accepted for this reason.

On a busy desktop computer the whole check took about two hours of running time in total, divided between two processes. Most triangles take a few seconds.

## 9. What is open for three jobs, together with nikcron's step

nikcron's Lean step for three jobs ([pull request 424469](https://github.com/lefttosolve2/open-math-agents/pull/424469)) is about the counterexample of their reduction, which has the smallest number of machines and then the smallest number of jobs. It is a normalised counterexample in our sense. According to the text of their file, the step leaves four cases, here with the jobs $a \le b \le c$ of $P$:

* H1: $a \le 2k$, $\ b > a + k$ and $3a < 5k$.
* H2: $a \le 2k$, $\ b \le a + k$, $\ c > b + k$, $\ 4a < 7k$, $\ 4c > 13k$, and $2a < 3k$ or $4b < 7k$.
* H3: $a > 2k$ and $3c < 8k$.
* H4: $a > 2k$, $\ 3c \ge 8k$, and some machine other than $P$ has exactly one job larger than $k$, of a size $s$ with $7k - a \le s$ and $29k/6 \le s < 5k$.

All other shapes are excluded by their step. (The conditions $a \le 2k$ in H1 and H2 follow from the other conditions.)

The picture shows all shapes. Every point is a pair $(a/k, b/k)$, and $c = 7k - a - b$. The pale triangle is case H4, where only the special case is open.

![Shapes of a busiest machine with three jobs](three-jobs/open_shapes.svg)

For $a \le 2k$ the areas are as follows. The area of all shapes with $k \le a \le 2k$ is $5/4$ in units of $k^2$.

| shapes with $a \le 2k$ | area | share |
|---|---|---|
| excluded by Theorem T6 | $23249/20480$ | 90.816% |
| left open by Theorem T6 | $2351/20480$ | 9.184% |
| left open by nikcron's step | $27/32$ | 67.5% |
| left open by both | $4831/51200$ | 7.548% |

For $a > 2k$ Theorem T6 excludes nothing. This part has the area $1/12$. In two thirds of it (case H3) everything is open. In the other third (case H4) only the special case described above is open.

**What both together leave open for $a \le 2k$** consists of three larger pieces and 15 very small ones. The larger pieces are:

| piece | $a/k$ | $b/k$ | where | area |
|---|---|---|---|---|
| 1 | 1.375 to 1.75 | 1.425 to 1.75 | near $a = b$, with $b - a \le 0.25k$ | 0.0448 |
| 2 | 1 to 1.35 | 2.7 to 3 | near $b = c$, with $c - b \le 0.3k$ | 0.0306 |
| 3 | 1.119 to 1.3 | 1.125 to 1.35 | near $a = b$, with $b - a \le 0.2k$ | 0.0172 |

The 15 small pieces have total area about 0.0018 and lie close to these three pieces or to the line $a = b$. The program [`open_shapes.py`](three-jobs/open_shapes.py) lists all pieces, computes the areas with exact fractions and draws the picture:

```
python -I open_shapes.py
```

**Further facts about the open shapes.** Theorems T1 and T2 hold for every instance, so they also hold for a normalised counterexample with three jobs on $P$. There $X = 7k$ and $C < 6k$. So Theorem T1 gives $C \ge \frac{480}{577} \cdot 7k > 5.823k$. By Theorem T2 all loads are larger than $181C/192$. Theorem T3 excludes nothing new here: its shapes lie in the part that Theorem T6 covers.

**In summary.** Take nikcron's reduction and their steps for three jobs and for four to six jobs ([pull request 423597](https://github.com/lefttosolve2/open-math-agents/pull/423597)) together with Theorem T6. If the bound $7/6$ is false, then there is a normalised counterexample in which $P$ has either exactly two jobs, or exactly three jobs with a shape that is marked as open in the picture. In the pale triangle (case H4) there is then also another machine as described in H4. We have read the statements in their files, but we have not reviewed their proofs.

## 10. What was checked, and how

**The certificates.** The program `check_boxes.cpp` accepts all 1357 regions, and the coverage is complete for Theorems T1, T2 and T3. The program `check_triangles.cpp` accepts all 1909 triangles, and the coverage is complete for Theorems T4 and T5. We ran both with the files in the folder, in parts. Each set of certificates was also accepted by a second, separately written program, which is not included here. For the boxes it uses other bounds and another search for plans. For the triangles it was written by an AI referee from the lemmas and the format, and its acceptances come from several versions of it that differ mainly in the search. The same referee computed the coverage with another method and got the same area of 90.816%.

**Limits of these checks.** The two programs for the triangles use the same Lemmas J1 to J5, and the two programs for the boxes use the same method of section 3. So they do not protect against an error in the lemmas. The search programs that made the certificates used floating-point numbers. The proofs do not depend on them.

**Damaged certificates.** We changed one number at random and ran the programs again.

* *Boxes.* We made 300 changed copies of regions with one weight. The program rejected 205 and accepted 95. Changes that are accepted do no harm to the proof, because the test of a region does not assume anything about where its numbers come from. For example, a smaller $W_0$ or a slightly different cell end is often still correct. If a changed region is smaller, the coverage can fail. We removed or shrank one region in 24 copies of the files, and the program found a hole in 22 of them. In the other two the region was not needed for the coverage.
* *Triangles.* We made 250 changed copies of blocks. The program rejected 186 and accepted 64. Here, too, accepted changes are possible, for example a cut that has some room, or a region that becomes larger.
* An AI referee found that an earlier version of the program accepted two certificates that were written to deceive it: one with a negative $Q$, and one in which the children of a node `R` change the known columns of the node. The program given here tests for both and rejects them.

**The written proofs.** AI referees re-derived the lemmas of sections 3 and 6 and the rules for the certificates line by line from the working notes on which this text is based. They found no error in them. No human expert has checked them.

**What comes from elsewhere.** Theorems T1, T2 and T3 use Theorem P of PEAKS.md for three jobs, which is itself computer-assisted. Theorems T4 to T6 do not use it. The reduction to normalised counterexamples and the steps in section 9 are nikcron's Lean code. We have not reviewed it.

## 11. Credits

* Akaki Mamageishvili and Paolo Penna found the family with ratio tending to $7/6$ and proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* nikcron (GitHub) wrote the Lean 4 reduction to a normalised counterexample ([pull request 422792](https://github.com/lefttosolve2/open-math-agents/pull/422792)), the step for four to six jobs ([pull request 423597](https://github.com/lefttosolve2/open-math-agents/pull/423597)) and the step for three jobs ([pull request 424469](https://github.com/lefttosolve2/open-math-agents/pull/424469)). Sections 6 to 8 of this note grew out of a study of the step for four to six jobs. The gap law (Lemma J1), the use of prices (Lemma J2), the light column (Lemma J3) and the cross law (Lemma J4, a part of their lemma `peak_profiles`) come from there. So does the idea of Lemma J5, to take the tails off and put them back. Their lemmas `no_repack` and, in the step for three jobs, `no_repack_triple` treat the case of $P$, the light column and a column without tail jobs, with the same loss $2(a-1)(6-L)$. Ours are the version of Lemma J5 for other columns with a tail, the trees of prices, and the certificates and their checker. According to the comments in their files, the gap law is the core argument of section 2 of the anonymous preprint below, and the count that gives the light column is from its section 7.
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). We do not use its result. But the ideas of Lemmas J1 and J3 go back to it, by way of nikcron's files. Section 6 gives full proofs of both.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) shows that rearrangements of a bounded number of machines cannot give $7/6$ in general. In sections 3 to 5 we compare $x$ only with schedules that differ from it on at most four machines. In Lemma J5 the tail jobs can go to any machine.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
