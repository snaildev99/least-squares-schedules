# Least-squares schedules on any number of machines: the bound 7/6 next to small jobs

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. Nothing in this note is formally proved in Lean.

**The 7/6 question is still open.** This note proves the conjectured bound $7/6$ for some classes of instances that may contain any number of small jobs, for every number of machines. It does not prove $7/6$ for all instances, and it gives no new bound for all instances.

This is a continuation of [SMALL_JOBS.md](SMALL_JOBS.md) and of [PROOF.md](PROOF.md), which we call *the first note*. The question, its history and the definitions are explained in the first note. We repeat what is needed to read this one. Theorem numbers and equation numbers continue those of SMALL_JOBS.md. So Theorems 3, 4 and 5, Lemma C and the facts (22) to (28) are proved or explained there, and Theorems 6 and 7 are new.

## 1. The main result

Put finitely many jobs on $m$ identical machines. The load of a machine is the total size of its jobs, and the makespan is the largest load. A *least-squares schedule* is a schedule whose sum of squared loads is as small as possible. Let $C$ be the best possible makespan, and let $X$ be the makespan of a least-squares schedule $x$. The conjecture is that $X \le 7C/6$ for every $m$.

**Theorem 6 (simple form).** Let $p$ be the smallest job on a machine of load $X$ in $x$. Suppose that

* $\tfrac{3}{10} C \le p \le \tfrac{1}{3} C$, and
* no job has its size strictly between $\tfrac{1}{30} C$ and $p$.

Then $X \le \tfrac{7}{6} C$, for every number of machines.

**What it means.** The bound is the conjectured one, $7/6$ itself, and not a slightly larger number. There may be any number of small jobs of size up to $C/30$, and they may lie anywhere. There is no condition on the jobs larger than $p$.

**The number 7/6 cannot be lowered here.** Mamageishvili and Penna found a family of instances whose ratio $X/C$ tends to $7/6$ (section 2 of the first note). In this family every job is at least $C/3$, and the busiest machine has a job of size exactly $C/3$. So the family satisfies the conditions of Theorem 6.

**What it says about a counterexample.** Suppose $X > 7C/6$, and the smallest job $p$ on a busiest machine is between $3C/10$ and $C/3$. Then the instance has a job strictly between $C/30$ and $p$.

## 2. All results

### Definitions

These are the definitions of the first note. All job sizes are positive real numbers. We write a job and its size with the same letter. For a set $S$ of jobs, $\ell(S)$ is its total size.

* $m$ is the number of machines, and $C$ is the best makespan.
* $x$ is a least-squares schedule. If there are several, $x$ is any one of them.
* $X$ is the makespan of $x$.

Both theorems look at one machine $P$ of load $X$ in $x$ and at the smallest job $p$ *on this machine*. The instance may have many smaller jobs on other machines. If several machines have load $X$, we may take any of them as $P$.

We call a machine of $x$ other than $P$ *exposed* if it has at most two jobs of size at least $p$, and all of these are smaller than $X - p$. (Here "at most two" includes "none".) The theorems need conditions only for exposed machines.

As in the first note,

$$\Lambda(c) = \frac{c}{2} + \frac{(1-3c)^2}{2c} = 5c - 3 + \frac{1}{2c} .$$

This function is convex for $c > 0$. Its values at $3/10$ and at $1/3$ are both $1/6$. So $\Lambda(c) \le 1/6$ for $3/10 \le c \le 1/3$.

### Statements

**Theorem 6.** Let $p$ be the smallest job on a machine $P$ of load $X$ in $x$, and let $\tfrac{3}{10} C \le p \le \tfrac{1}{3} C$. Suppose that no exposed machine contains a job strictly between $\tfrac{1}{30} C$ and $p$. Then for every $m$

$$X \le \left(1 + \Lambda(p/C)\right) C \le \tfrac{7}{6}\ C .$$

The simple form in section 1 is a special case. In the full form, machines that are not exposed may contain any jobs. These are the machines with a job of size at least $X - p$ and the machines with at least three jobs of size at least $p$.

The next theorem has no condition on the sizes of the small jobs. Instead it has a condition on the loads in $x$.

**Theorem 7.** Let $p$ be the smallest job on a machine $P$ of load $X$ in $x$, let $\tfrac{1}{4} C < p \le \tfrac{1}{3} C$, and let $\varepsilon \ge 0$. Suppose that $P$ does not have exactly three jobs. Suppose also that every exposed machine that contains a job smaller than $p$ has load at most $(1+\varepsilon) C$ in $x$. Put $c = p/C$. Then for every $m$

$$X \le \left(1 + \varepsilon + \frac{c}{2} + \frac{\max(0, 1-3c-\varepsilon)^2}{2c}\right) C .$$

**Consequences.**

* Under the conditions of Theorem 7: if $\tfrac{3}{10} C \le p \le \tfrac{1}{3} C$, then $X \le (\tfrac{7}{6} + \varepsilon)\ C$.
* In particular: let $\tfrac{3}{10} C \le p \le \tfrac{1}{3} C$, let $P$ not have exactly three jobs, and suppose that no exposed machine with a job smaller than $p$ has load above $C$. Then $X \le \tfrac{7}{6} C$.

So if the conjecture fails for such a $P$, some exposed machine contains a job smaller than $p$ and has load above $C$.

**Addendum to Theorem 7.** The condition on the loads is needed only for machines with *exactly* two jobs of size at least $p$, both smaller than $X - p$, and at least one job smaller than $p$, if in addition the following holds:

**(28)** *On every exposed machine the jobs smaller than* $p$ *have total size less than* $p$.

Condition (28) holds in each of these two cases.

* **(a)** No exposed machine has a job $r$ with $X - L \le r < p$, where $L$ is the smallest load of $x$.
* **(b)** $P$ has exactly two jobs, $p \le \tfrac{1}{3} C$, some machine has load at most $\tfrac{11}{12} C$ in $x$, and $X > \tfrac{7}{6} C$.

Case (b) assumes $X > 7C/6$. So with (b) alone we get only that $X$ is at most $7C/6$ or at most the bound of Theorem 7. For $\tfrac{3}{10} C \le p \le \tfrac{1}{3} C$ this gives: if $P$ has exactly two jobs, some load is at most $\tfrac{11}{12} C$, and the weaker condition on the loads holds, then $X \le (\tfrac{7}{6} + \varepsilon)\ C$.

### Comparison with earlier bounds

**With Theorem 1 of the first note.** Theorem 1 gives the bound $(1 + \Lambda(p/C))\ C$ if $p$ is a smallest job of the whole instance and $C/4 < p \le C/3$. Theorem 6 gives the same bound, for $3C/10 \le p \le C/3$, when there are also jobs of size up to $C/30$.

**With Theorem 4 of SMALL_JOBS.md.** Theorem 4(a) gives $X < \tfrac{6}{5} C$ if $\tfrac{29}{100} C \le p \le \tfrac{1}{3} C$ and no job is strictly between $\tfrac{2}{25} C$ and $p$. Theorem 6 gives the better number $7/6$. But it needs a larger gap, which starts at $C/30$ and not at $2C/25$, and it needs $p \ge 3C/10$.

**With Theorem Q of the first note.** Theorem Q assumes that no job is strictly between $\mu C$ and $tC$. It does not ask what the smallest job on the busiest machine is. Its bound is above $7/6$ for every $\mu > 0$, and it tends to $7/6$ as $\mu \to 0$ and $t \to 1/3$. For $\mu = 1/30$ its condition fails for every $t$ between $1/4$ and $1/3$. Theorem 6 gives $7/6$ for $\mu = 1/30$, but only for $p$ in the stated range.

**With Theorem 5 of SMALL_JOBS.md.** Theorem 5 gives $X \le (1.202 + \varepsilon)\ C$ for $\tfrac{7}{25} C \le p \le \tfrac{1}{3} C$, if *every* other machine with a job smaller than $p$ has load at most $(1+\varepsilon) C$. Theorem 7 gives a smaller number on this whole range, because $\Lambda(c) < 0.202$ there, and it has a weaker condition on the loads. But Theorem 5 also covers the case that $P$ has exactly three jobs.

**With Theorem H of [TWO_JOBS.md](TWO_JOBS.md).** Theorem H gives $7/6$ if $P$ has exactly two jobs, $p \le \tfrac{1}{3} C$, some load in $x$ is at most $\tfrac{11}{12} C$, and some best schedule has no machine with three jobs of size at least $p$. It has no condition on the jobs smaller than $p$.

**With Theorem Y of [MEDIUM_JOBS.md](MEDIUM_JOBS.md).** Theorem Y is computer-assisted. It gives the weaker bound $X < 1.205\ C$ for all $p$ with $\tfrac{3}{10} C \le p \le \tfrac{1}{3} C$, without any condition on the other jobs or on the loads.

**With the bound 29/24.** An anonymous, computer-assisted preprint that is not peer reviewed ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)) gives $X \le \tfrac{29}{24} C$ for all instances and all $m$. We do not use it. The number $7/6 = 1.1666\dots$ is smaller than $29/24 = 1.2083\dots$. But Theorem 6 holds only under its conditions, while the bound $29/24$ is stated for all instances. The number $7/6 + \varepsilon$ is below $29/24$ only if $\varepsilon < 1/24$.

### What is not proved

* Nothing here covers all instances. Theorem 6 says nothing if an exposed machine has a job of medium size, strictly between $C/30$ and $p$. Theorem 7 allows such jobs, but then we need to know that the machine has little overload, and we cannot guarantee this.
* Theorem 6 says nothing if the smallest job on the busiest machine is above $C/3$ or below $3C/10$.
* We do not claim that the number $1/30$ is best possible.

## 3. Facts used in both proofs

From now on $C = 1$. This is only a choice of the unit. The machines of $x$ are called *columns*. We identify a column with the set of its jobs. Write $X = 1 + D$. The theorems are clear if $X = 1$, so let $D > 0$.

**Letters.** The letters $C, D, X, P, H, p, h, \lambda, m, \ell$ keep their meaning in the whole note. The chain notation of this section ($T_0$, $\alpha$, $s_j$, $z_1$, $z_2$ and so on) is used in sections 4 and 5. Other letters may get a new meaning in a later section or subsection, and we say so there. For example, $A$ and $B$ are columns in section 4 and numbers in section 5.

**Cost and level.** For a number $c$, the *cost at level* $c$ of a schedule is the sum of $(\text{load} - 1 - c)^2$ over all $m$ machines. The number of machines and the total size of the jobs do not change when we rearrange jobs. So a change of $c$ adds the same constant to the cost of every schedule. A least-squares schedule has the least cost at every level. If we do not mention a level, we mean level 0. The *deviation* of a column is its load minus 1.

**The column** $P$. Let $H$ be the set of the jobs of $P$ other than $p$. It is not empty, because no single job is larger than 1. Put

$$h = \ell(H) = 1 + D - p, \qquad \lambda = p - D, \qquad \text{so} \quad h = 1 - \lambda .$$

Then $\lambda > 0$, that is, $D < p$ and $h < 1$. Let $T$ be a column other than $P$ with load $1 + e$, and let $S$ be a subset of $T$, possibly empty. In section 3 of SMALL_JOBS.md the following is proved from the fact that an exchange of jobs between two columns does not lower the cost:

$$e \ge -\lambda ; \tag{22}$$

$$\text{if } \ell(S) < p , \text{ then } \ell(S) \le \lambda + e ; \tag{23}$$

$$\text{every job of } T \text{ is larger than } e . \tag{25}$$

**Cores and small jobs.** Jobs of size at least $p$ are called *cores*, and jobs smaller than $p$ are called *small*. All jobs of $P$ are cores. So a column $T \ne P$ is exposed if it has at most two cores, all smaller than $h$.

We look at the schedule $x$ without the job $p$. Its $m$ columns are $H$ and the columns of $x$ other than $P$. For such a column $T$ let $1 + e_T$ be its load, let $V_T$ be the total size of its small jobs, and let $\alpha_T$ be 1 minus the total size of its cores. So $V_T = \alpha_T + e_T$. For $H$ we have $e = -\lambda$, $V = 0$ and $\alpha = \lambda$.

**Lemma C (chain; proved in section 5 of SMALL_JOBS.md).** Let $1/4 < p \le 1/3$, let $D > 0$, and suppose that (28) holds: on every exposed column the small jobs have total size less than $p$. Then $x$ without $p$ has a column $T_0$ with exactly two cores $a_1 \ge a_2$, both at most $1/2$. For $i = 1$ and for $i = 2$ there is a finite list of columns, called the *rows* of *branch* $i$, with the following properties. Let $N \ge 0$ be the number of rows of the branch, and let $u_0 = a_i$.

* Row $j$ has exactly two cores $u_j$ and $v_j$, for $1 \le j \le N$.
* $u_0 > u_1 > \dots > u_N$, and $u_N \le 1 - 2p$. If $N \ge 1$, then $u_{N-1} > 1 - 2p$.
* $v_j \le 1 - u_{j-1}$ for $1 \le j \le N$.
* The column $T_0$ and the rows of both branches are all different.
* The *step* $s_j = u_{j-1} - u_j$ of row $j$ satisfies $0 < s_j \le \alpha_j \le \lambda$, where $\alpha_j$ belongs to row $j$. The column $T_0$ has $0 \le \alpha \le \lambda$.

The column $H$ may be $T_0$, or it may be a row, or neither.

**The chain columns are exposed.** Let $T$ be $T_0$ or a row, and let $T \ne H$. Then $T$ is a column of $x$ other than $P$ with exactly two cores. Both are smaller than $h$. Indeed $h = 1 + D - p > 2/3$. The cores $u_j$ and the cores of $T_0$ are at most $1/2$. And $v_j \le 1 - u_{j-1} < 2p \le 2/3$, because $u_{j-1} \ge u_{N-1} > 1 - 2p$.

**Moving along the chain.** Take the two cores $a_1$ and $a_2$ off the column $T_0$. They are now *loose*. Go through the rows of a branch in their order. Row $j$ receives the loose job $u_{j-1}$ of its branch and gives away its core $u_j$, which is now the loose job of this branch. The cores of row $j$ are now $u_{j-1}$ and $v_j$. Their total size minus 1 was $-\alpha_j$ and is now

$$s_j - \alpha_j \le 0 . \tag{49}$$

If row $j$ keeps its small jobs, its deviation changes from $e_j$ to $e_j + s_j$. The two branches use different columns, so we may work on them in any order that respects each branch, and we may stop at any time.

At the end there are two loose jobs $z_1$ and $z_2$. We put $\lbrace p, z_1, z_2 \rbrace$ on one machine and call this column the *triple*. Its deviation without small jobs is $q = p + z_1 + z_2 - 1$. At the start, when the loose jobs are $a_1$ and $a_2$, we have $q = p - \alpha$ with the $\alpha$ of $T_0$. Each used row lowers $q$ by its step. The loose jobs are always at least $p$. If all rows of both branches have been used, they are at most $1 - 2p$. Then

$$3p - 1 \le q \le 1 - 3p . \tag{50}$$

The machines are used as follows. If $T_0 \ne H$, the set $H$ stays on the machine of $P$, and the triple goes on the machine of $T_0$. If $H$ is a row and is used, its cores change on the machine of $P$ as described. If $T_0 = H$, the triple goes on the machine of $P$, and there is no separate column $H$ any more. So the number of machines does not change.

## 4. Proof of Theorem 6

Let $3/10 \le p \le 1/3$ and $\mu = 1/30$. Suppose that no exposed column has a job strictly between $\mu$ and $p$. **Suppose** $D > \Lambda(p)$. We rearrange $x$ and show that the cost drops. This is a contradiction.

### 4.1 Numbers

Put

$$k = 1 - 3p, \qquad D_0 = \Lambda(p), \qquad \lambda_0 = p - D_0 .$$

So $D > D_0$ and $\lambda < \lambda_0$. By the definition of $\Lambda$ we have $p(2D_0 - p) = k^2$. Hence

$$D^2 - \lambda^2 = p(2D - p) > k^2 , \qquad D_0^2 - \lambda_0^2 = k^2 . \tag{51}$$

We use the following simple facts.

$$D_0 > 0.1622, \qquad \tfrac{2}{15} \le \lambda_0 \le \tfrac{1}{6}, \qquad 0 \le k \le \tfrac{1}{10} < 4\mu = \tfrac{2}{15}, \qquad D_0 \le \lambda_0 + k . \tag{52}$$

*Proof.* By the inequality between the arithmetic and the geometric mean, $5p + 1/(2p) \ge \sqrt{10}$. So $D_0 \ge \sqrt{10} - 3 > 0.1622$. The function $\lambda_0 = 3 - 4p - 1/(2p)$ has the derivative $-4 + 1/(2p^2) > 0$ for $p \le 1/3$. Its values at $3/10$ and $1/3$ are $2/15$ and $1/6$. The facts about $k$ are clear. Finally $D_0 - \lambda_0 - k = 2D_0 + 2p - 1 = (3p-1)(4p-1)/p \le 0$. ∎

**Lowering** $D$. Several times we have an upper bound of the form $W(\lambda) - D^2$ for the change of the cost, where $W(\lambda)$ does not decrease when $\lambda$ grows. Then the change is less than $W(\lambda_0) - D_0^2$, because $\lambda < \lambda_0$ and $D > D_0 > 0$. So it is enough to show $W(\lambda_0) \le D_0^2$.

### 4.2 The chain

**Lemma C applies.** Let $T$ be an exposed column of load $1 + e$. Suppose its small jobs have total size at least $p$. Add them one at a time. Some small job $r$ raises the total from a number below $p$ to a number that is at least $p$. By (23) the total before was at most $\lambda + e = p - D + e$. So $r \ge D - e$. By (25) $e < r$, and by assumption $r \le \mu$. So $r > D - \mu > 0.12 > \mu$, a contradiction. So (28) holds.

We use **all** rows of both branches. Let $J$ be the set of the rows other than $H$. The chain columns other than $H$ are exposed. So all their small jobs are at most $\mu$, and by (25) they are larger than the deviation of their column. If such a column has no small job, its deviation is $-\alpha \le 0$. So

$$e_j < \mu \quad \text{for } j \in J, \qquad \text{and} \qquad e_0 < \mu \quad \text{if } T_0 \ne H , \tag{53}$$

where $1 + e_0$ is the load of $T_0$.

**First let** $T_0 \ne H$. The case $T_0 = H$ comes in 4.6. After all steps of the chain we have the following columns.

* The column $A$ on the machine of $P$. It contains $H$, or if $H$ is a row, its new cores. It has no small jobs. Its deviation is $-\lambda$, or $-\lambda + s$ with the step $s \le \lambda$ of the row $H$. So it is between $-\lambda$ and 0.
* The column $B = \lbrace p, z_1, z_2 \rbrace$ on the machine of $T_0$. By (50) its deviation $q$ is between $-k$ and $k$.
* The rows $j \in J$ with their small jobs. Their deviations are $e_j + s_j$. Without small jobs their deviations would be at most 0, by (49).
* The small jobs of $T_0$. They are not on a machine yet. We call them the *pile*.

### 4.3 Placing the small jobs

*Phase 1.* Put the jobs of the pile one after the other on the column $A$ or $B$, always on the one that has the smaller load at that moment.

*Phase 2.* Repeat the following. Let $M$ be the largest deviation of the rows in $J$, and let $z'$ be the smaller one of the deviations of $A$ and $B$. If $J$ is not empty, $M > 0$ and $M > z' + \mu$, move one small job from a row of deviation $M$ to the column $A$ or $B$ that has the deviation $z'$. Otherwise stop.

The row of deviation $M$ has a small job, because without small jobs its deviation would be at most 0. A moved job has a size $r \le \mu < M - z'$. So the move changes the cost by $2r(z' - M + r) < 0$. There are finitely many schedules, so phase 2 ends.

**Notation for the end.** Let $a$ and $b$ be the final deviations of $A$ and $B$, and let $z = \min(a, b)$. Let $x_j$ be the final deviation of row $j \in J$, and let $c$ be the largest $x_j$. Let $y_j$ be the total size of the jobs that left row $j$ in phase 2. Let $R_a$ and $R_b$ be the total sizes of the jobs that $A$ and $B$ received in phase 2, and $R = R_a + R_b$. So $R$ is the sum of all $y_j$, and $x_j = e_j + s_j - y_j$.

The old cost of the columns $P$, $T_0$ and $J$ is $D^2 + e_0^2 + \sum e_j^2$. So the cost changes by

$$\Phi = a^2 + b^2 - e_0^2 - D^2 + \sum_{j \in J} (x_j^2 - e_j^2) .$$

We have to show $\Phi < 0$. We collect some facts.

**The total load.** It does not change. So

$$f := \sum_{j \in J} (x_j - e_j) = \sum_{j \in J} (s_j - y_j) = D + e_0 - a - b . \tag{54}$$

**The columns** $A$ **and** $B$. The smaller one of their deviations never goes down, in both phases. A column that receives a job has the smaller deviation just before. So *a column that received a job in phase 1 or 2 ends with deviation at most* $z + \mu$. If $A$ received nothing, then $-\lambda \le a \le 0$. If $B$ received nothing, then $b = q$ and $-k \le b \le k$. In all cases

$$a \ge -\lambda, \qquad b \ge -k, \qquad R_a \le a + \lambda, \qquad R_b \le b + k . \tag{55}$$

**Rows that gave away jobs.** Suppose there was at least one move in phase 2. Let $z_T$ be the smaller one of the deviations of $A$ and $B$ just before the last move. The largest deviation of the rows never goes up in phase 2. So at *every* move the row that gave a job had a deviation that was larger than $z_T + \mu$, larger than 0, and at least $c$. Consider a row $j$ that gave away jobs, and let $r$ be the last one. Then

$$x_j > z_T, \qquad x_j > -r, \qquad x_j \ge c - r, \qquad e_j < r \le \mu, \qquad r \le y_j . \tag{56}$$

Here $e_j < r$ is (25). Also $z \le z_T + \mu$, because the last move raises the smaller deviation by at most $\mu$.

**Row bound.** *Let* $c > 0$ *and* $g = \min(2c, c + \mu)$. *Then for every row* $j \in J$

$$x_j^2 - e_j^2 \le g(x_j - e_j) + \theta y_j \tag{57}$$

*with* $\theta = \mu$. *If there was a move and* $0 \le z_T < \mu$, *it also holds with* $\theta = \mu - z_T$. *If there was no move, or if* $z_T \ge \mu$, *then* $x_j \ge e_j$ *for all* $j$, *and (57) holds with* $\theta = 0$.

*Proof.* We leave out the index $j$. First let $x \ge e$. Then $x + e \le 2c$, and $x + e \le c + \mu$ by (53). So $x^2 - e^2 = (x-e)(x+e) \le g(x-e)$. This proves (57) for every $\theta \ge 0$.

Now let $x < e$. As $x = e + s - y$ with $s > 0$, the row gave away jobs, and (56) holds. Put $\delta = e - x$ and $u = c - x$. Then $0 < \delta < y$ and $0 \le u \le r$. We have

$$x^2 - e^2 - g(x - e) = \delta(g - e - x) .$$

As $g \le 2c$, we have $g - e - x \le 2u - \delta$. So the right side is at most $\delta(2u - \delta) \le u^2 \le r^2 \le \mu y$. This is (57) with $\theta = \mu$.

Let $z_T \ge 0$. Then $e > x > z_T \ge 0$. If $z_T \ge \mu$, this contradicts $e < \mu$. So then no row has $x < e$. Let $z_T < \mu$. As $g \le c + \mu$, we have $g - e - x \le u + \mu - e \le r + \mu - e$. This last number is positive. With $y \ge r > e$ we get

$$\frac{\delta(g - e - x)}{y} \le \delta\ \frac{r + \mu - e}{r} \le \delta\left(1 + \frac{\mu - e}{e}\right) = \frac{\delta \mu}{e} < \frac{(e - z_T)\mu}{e} = \mu - \frac{\mu}{e} z_T \le \mu - z_T .$$

This is (57) with $\theta = \mu - z_T$. Finally, if there was no move, then $x = e + s > e$ for every row. ∎

### 4.4 Case 1: $c \le 0$, or $J$ is empty

A row that gave nothing has $e_j < x_j \le 0$, so $x_j^2 - e_j^2 < 0$. A row that gave away jobs has $-r < x_j \le 0$ by (56), so $x_j^2 \le r^2 \le \mu y_j$. Hence

$$\Phi \le \mu R + a^2 + b^2 - e_0^2 - D^2 . \tag{58}$$

**1.1: there was no move in phase 2.** Then $R = 0$, and $f \ge 0$ because $f$ is the sum of the steps $s_j$.

* If neither $A$ nor $B$ received a job, then $a^2 + b^2 \le \lambda^2 + k^2 < D^2$ by (51).
* Let $z < 0$, and let $B$ have received a job. Just before, $B$ had the smaller deviation, and this was at least $-k$. So $a \ge -k$ and $b \ge -k$. A column that received a job ends at $z + \mu < \mu$ or lower, and if $A$ received nothing, $a \le 0$. So $a$ and $b$ lie between $-1/10$ and $1/10$, and $a^2 + b^2 \le 2/100 < D^2$.
* Let $z < 0$, and let only $A$ have received jobs. Then $b^2 = q^2 \le k^2$. If $a \le 0$, then $a^2 \le \lambda^2$, and the sum is less than $D^2$ by (51). If $a > 0$, then $a \le z + \mu < \mu$, and the sum is at most $\mu^2 + 1/100 < D^2$.
* Let $z \ge 0$. Then $a, b \ge 0$ and $|a - b| \le 1/10$. Indeed, the larger one of the two is at most $z + \mu$, or it received nothing and is at most $k$. By (54) $a + b \le D + e_0$. So

$$a^2 + b^2 - e_0^2 - D^2 \le \tfrac{1}{2}(D+e_0)^2 + \tfrac{1}{200} - e_0^2 - D^2 = \tfrac{1}{200} - \tfrac{1}{2}(D - e_0)^2 < 0 ,$$

because $D - e_0 > 0.1622 - \mu > 1/10$.

In all four cases $\Phi < 0$ by (58).

**1.2: there was a move in phase 2.** After the last move the row that gave the job $r$ has deviation at most $c \le 0$. So before this move its deviation was at most $r \le \mu$. It was also larger than $z_T + \mu$. So $z_T < 0$. The smaller one of the deviations of $A$ and $B$ never goes down, so at every earlier moment it was negative, too. Hence *a column* $A$ *or* $B$ *that received a job in phase 1 or 2 ends below* $\mu$.

By (58) and (55) the change is at most the sum of a term for $A$ and a term for $B$, minus $D^2$. These terms are as follows. We use that a convex function on an interval is at most the larger one of its values at the ends.

* If $A$ received nothing, its term is $a^2 \le \lambda^2$. Otherwise it is at most $a^2 + \mu(a + \lambda)$ with $-\lambda \le a \le \mu$, so at most $\max(\lambda^2, 2\mu^2 + \mu\lambda)$.
* If $B$ received nothing, its term is $b^2 \le k^2$. Otherwise it is at most $b^2 + \mu(b + k)$ with $-k \le b \le \mu$, so at most $\max(k^2, 2\mu^2 + \mu k)$.

These bounds do not decrease when $\lambda$ grows. So as explained in 4.1 we insert $\lambda_0$ and $D_0$. As $\lambda_0 \ge 4\mu$, we have $\lambda_0^2 - \mu\lambda_0 - 2\mu^2 = (\lambda_0 - 2\mu)(\lambda_0 + \mu) > 0$. So the term for $A$ is at most $\lambda_0^2$.

* If $k \ge 2\mu$, then in the same way $k^2 \ge 2\mu^2 + \mu k$. So the term for $B$ is at most $k^2$, and $\Phi < \lambda_0^2 + k^2 - D_0^2 = 0$.
* If $B$ received nothing, the term for $B$ is also at most $k^2$, and again $\Phi < 0$.
* Let $k < 2\mu$, and let $B$ have received a job. Just before, $B$ had the smaller deviation, and this was at least $-k$. So $a \ge -k$. If $A$ received nothing, then $-k \le a \le 0$ and its term is at most $k^2 < 4\mu^2$. If $A$ received a job, then $-k \le a \le \mu$, and its term is at most $\max(k^2 - \mu k + \mu\lambda, 2\mu^2 + \mu\lambda)$. This is $2\mu^2 + \mu\lambda$, because $k(k - \mu) < 2\mu^2$. So in both cases the term for $A$ is at most $4\mu^2 + \mu\lambda$. The term for $B$ is at most $4\mu^2$. So

$$\Phi \le 8\mu^2 + \mu\lambda - D^2 < 8\mu^2 + \tfrac{\mu}{6} - D^2 < 0.0145 - 0.0263 < 0 . \tag{59}$$

### 4.5 Case 2: $c > 0$

Phase 2 has ended, so $c \le z + \mu$. Hence $z > -\mu$. In (57) we have $g = \min(2c, c+\mu) \le G$ with

$$G = 2z + 2\mu \ \text{ if } z \le 0, \qquad G = z + 2\mu \ \text{ if } z \ge 0 .$$

*If one of the columns* $A$ *and* $B$ *ends above* $z + \mu$, *it is* $B$, *and* $b = q \le k$ *and* $R_b = 0$. Indeed, such a column received nothing. If it were $A$, then $z + \mu < a \le 0$, against $z > -\mu$.

Now there are two possibilities, by the row bound.

* **(E)** There was a move, and $z_T < \mu$. Then $z \le z_T + \mu < 2\mu$, and (57) holds with $\theta = \min(\mu, 2\mu - z) > 0$. For $z \le \mu$ this is $\theta = \mu$. For $z > \mu$ we have $z_T \ge z - \mu > 0$, so $\mu - z_T$ is allowed, and it is at most $2\mu - z$.
* **(N)** There was no move, or $z_T \ge \mu$. Then (57) holds with $\theta = 0$, and $x_j \ge e_j$ for all rows, so $f \ge 0$.

In both cases we sum (57) over all rows and get

$$\Phi \le g f + \theta R + a^2 + b^2 - e_0^2 - D^2 . \tag{60}$$

**2.1:** $f < 0$. Then we are in (E). As $g > 0$, we have $\Phi \le \theta R + a^2 + b^2 - D^2$.

*First let both* $a$ *and* $b$ *be at most* $z + \mu$. Then $R \le a + b + \lambda + k \le 2z + \mu + \lambda + k$ by (55). Also $\lambda + k = 1 - 2p - D < 0.4 - 0.1622 < 0.24$.

* If $z \le \mu$, then $-\mu < z \le \mu$. So one of $a^2$, $b^2$ is at most $\mu^2$ and the other is at most $4\mu^2$. The change is at most $\mu(3\mu + \lambda + k) + 5\mu^2 - D^2 = 8\mu^2 + \mu(\lambda + k) - D^2$.
* If $\mu \le z \le 2\mu$, it is at most $(2\mu - z)(2z + \mu + \lambda + k) + z^2 + (z+\mu)^2 - D^2$. In this expression the terms with $z^2$ cancel, so it is linear in $z$. At $z = \mu$ it is $8\mu^2 + \mu(\lambda + k) - D^2$, and at $z = 2\mu$ it is $13\mu^2 - D^2$.

We have $8\mu^2 + 0.24\mu < 0.0169$ and $13\mu^2 < 0.0145$, and $D^2 > 0.0263$. So $\Phi < 0$.

*Now let one of them be above* $z + \mu$. Then it is $b = q$, and $a = z$, and $R = R_a \le z + \lambda$. So $\Phi \le \theta(z + \lambda) + z^2 + k^2 - D^2$. This bound does not decrease when $\lambda$ grows. So $\Phi < \theta(z + \lambda_0) + z^2 + k^2 - D_0^2 = \theta(z + \lambda_0) + z^2 - \lambda_0^2$.

* For $-\mu \le z \le \mu$ we have $\theta = \mu$. The expression $\mu(z + \lambda_0) + z^2$ is convex in $z$. Its values at the ends are $\mu\lambda_0$ and $2\mu^2 + \mu\lambda_0$.
* For $\mu \le z \le 2\mu$ the expression $(2\mu - z)(z + \lambda_0) + z^2$ is linear in $z$. Its values at the ends are $2\mu^2 + \mu\lambda_0$ and $4\mu^2$.

As $\lambda_0 \ge 4\mu$, both $2\mu^2 + \mu\lambda_0$ and $4\mu^2$ are less than $\lambda_0^2$. So $\Phi < 0$.

**2.2:** $f \ge 0$. One of $a$ and $b$ is $z$. Write the other one as $z + t$ with $t \ge 0$. By (54) $f = D + e_0 - 2z - t$. As $g \le G$ and $f \ge 0$, (60) gives

$$\Phi \le G(D + e_0 - 2z - t) + \theta R + z^2 + (z+t)^2 - e_0^2 - D^2 . \tag{61}$$

There are three cases. (Their names have nothing to do with the columns $A$ and $B$.)

* **(A)** $t \le \mu$, and we have (E), or (N) with $z \le \mu$.
* **(B)** $t > \mu$, and we have (E), or (N) with $z \le \mu$.
* **(C)** We have (N) with $z > \mu$.

In (A) and (B) we have $-\mu < z < 2\mu$, and we put $\theta = \min(\mu, 2\mu - z)$. In (N) this is more than necessary, which does no harm, because $R \ge 0$.

*Lowering* $D$ *in (A) and (B).* By (55) $R \le 2z + t + \lambda + k$, and in (B) $R = R_a \le z + \lambda$. We insert this in (61). For fixed $p, z, t, e_0$ the bound is then a function of $D$ with $\lambda = p - D$. Its derivative is at most $G - 2D$. This is negative for all $D \ge D_0$, because $G < 4\mu < 2D_0$. So the bound is smaller than its value at $D_0$. **So in (A) and (B) we write** $D$ **and** $\lambda$ **for** $D_0$ **and** $\lambda_0$ **from now on.** It is enough to show that the bound is then at most 0. Put $L = \lambda + k$. By (52) $D \le L$.

**Case (A).** The bound is

$$F = G(D + e_0 - 2z - t) + \theta(2z + t + L) + z^2 + (z+t)^2 - e_0^2 - D^2 .$$

It is convex in $t$. So we may assume $t = 0$ or $t = \mu$.

*Let* $-\mu < z \le 0$. Here $G = 2(z+\mu)$ and $\theta = \mu$. We have $Ge_0 - e_0^2 \le (z+\mu)^2$. So

$$F \le 2(z+\mu)(D - 2z - t) + (z+\mu)^2 + \mu(2z + t + L) + z^2 + (z+t)^2 - D^2 .$$

The right side has the derivative $2D - 2z > 0$ in $z$. So it is at most its value at $z = 0$. This value is the bound of the next paragraph at $z = 0$.

*Let* $0 \le z \le \mu$. Here $G = z + 2\mu \ge 2\mu$ and $\theta = \mu$. As $e_0 \le \mu \le G/2$, we have $Ge_0 - e_0^2 \le G\mu - \mu^2$. So

$$F \le (z + 2\mu)(D + \mu - 2z - t) + \mu(2z + t + L) + z^2 + (z+t)^2 - \mu^2 - D^2 .$$

For $t = 0$ the right side is $z(D - \mu) + 2\mu D + \mu^2 + \mu L - D^2$. For $t = \mu$ it is larger by $\mu z$. Both increase in $z$. So the largest value is the one at $z = \mu$ and $t = \mu$.

*Let* $\mu \le z \le 2\mu$. Here $G = z + 2\mu$ and $\theta = 2\mu - z$, and again $Ge_0 - e_0^2 \le G\mu - \mu^2$. So

$$F \le (z + 2\mu)(D + \mu - 2z - t) + (2\mu - z)(2z + t + L) + z^2 + (z+t)^2 - \mu^2 - D^2 .$$

The right side has the derivative $D - L + \mu - 4z$ in $z$, for every $t$. This is at most $-3\mu < 0$. So the largest value is again at $z = \mu$, where the two bounds agree.

Altogether

$$F \le 3\mu D + \mu L + \mu^2 - D^2 = \mu(1 - 2p) + 2\mu D + \mu^2 - D^2 , \tag{62}$$

because $L = 1 - 2p - D$. Here $\mu(1-2p) + \mu^2 \le 0.4\mu + \mu^2 < 0.01445$. And $D^2 - 2\mu D$ increases for $D \ge \mu$, so it is at least $0.1622^2 - 0.1622/15 > 0.01549$. So $F < 0$.

**Case (B).** Here the other column is $B$, with $b = q = z + t > z + \mu$ and $q \le k$. The bound is

$$F = G(D + e_0 - z - q) + \theta(z + \lambda) + z^2 + q^2 - e_0^2 - D^2 .$$

For fixed $z$ and $e_0$ it is convex in $q$. So it is at most the larger one of its values at $q = z + \mu$ and at $q = k$.

*At* $q = z + \mu$ it is at most the bound of case (A) for $t = \mu$, because $z + \lambda \le 2z + \mu + L$. So it is negative.

*At* $q = k$ we use the same bounds for $Ge_0 - e_0^2$ as in case (A). Now $z$ may be any number between $-\mu$ and $2\mu$.

* For $-\mu < z \le 0$ we have $F \le 2(z+\mu)(D - z - k) + (z+\mu)^2 + \mu(z+\lambda) + z^2 + k^2 - D^2$. The derivative in $z$ is $2(D - k) + \mu > 0$, because $D > 0.1622 > k$.
* For $0 \le z \le \mu$ we have $F \le (z+2\mu)(D + \mu - z - k) + \mu(z + \lambda) + z^2 + k^2 - \mu^2 - D^2$. The derivative is $D - k > 0$.
* For $\mu \le z \le 2\mu$ we have $F \le (z+2\mu)(D + \mu - z - k) + (2\mu - z)(z + \lambda) + z^2 + k^2 - \mu^2 - D^2$. The derivative is $D - k - \lambda + \mu - 2z = D - L + \mu - 2z \le -\mu < 0$.

Neighbouring bounds agree at $z = 0$ and at $z = \mu$. So the value at $z = \mu$ is the largest. It is

$$3\mu(D - k) + \mu^2 + \mu\lambda + k^2 - D^2 = \left(3\mu D + \mu L + \mu^2 - D^2\right) + k(k - 4\mu) .$$

The bracket is negative by (62), and $k(k - 4\mu) \le 0$ by (52). So $F < 0$.

**Case (C).** Here $\theta = 0$, and $D$ is again the true $D$. As $G = z + 2\mu$ and $e_0 < \mu$, we have $Ge_0 - e_0^2 \le G\mu - \mu^2$. So (61) gives

$$\Phi \le (z + 2\mu)(D + \mu - 2z - t) + z^2 + (z+t)^2 - \mu^2 - D^2 = z(D - 3\mu) + 2\mu D + \mu^2 - D^2 + t(z + t - 2\mu) . \tag{63}$$

From $f \ge 0$ we get $2z + t \le D + e_0 < D + \mu$.

*Let* $t \le \mu$. Then $t(z + t - 2\mu) \le \mu(z - \mu)$, because $z + t - 2\mu \le z - \mu$ and $z > \mu$. So $\Phi \le z(D - 2\mu) + 2\mu D - D^2$. As $D > 2\mu$ and $z < (D+\mu)/2$, we get

$$\Phi < \tfrac{1}{2}(D+\mu)(D - 2\mu) + 2\mu D - D^2 = -\tfrac{1}{2}(D - \mu)(D - 2\mu) < 0 .$$

*Let* $t > \mu$. Then the other column is $B$, and $z + t = q \le k \le 1/10 = 3\mu$. So $z < 2\mu$ and $t < 2\mu$, and $z + t - 2\mu \le \mu$. So the last term of (63) is at most $2\mu^2 = 1/450$. As $D > 3\mu$, we get

$$\Phi \le 2\mu(D - 3\mu) + 2\mu D + \mu^2 + \tfrac{1}{450} - D^2 = 4\mu D - 5\mu^2 + \tfrac{1}{450} - D^2 .$$

This decreases for $D \ge 2\mu$. At $D = 0.1622$ it is less than $-0.008$. So $\Phi < 0$.

This finishes the case $T_0 \ne H$.

### 4.6 The case $T_0 = H$

Now $T_0$ has no small jobs, so there is no pile. There is no column $A$. The column $B = \lbrace p, z_1, z_2 \rbrace$ stands on the machine of $P$, and no row is $H$. We do phase 2 with $B$ alone: its deviation takes the place of the smaller deviation of $A$ and $B$. At the end $z = b$, and $z_T$ is the deviation of $B$ before the last move. The old cost of $P$ and the rows is $D^2 + \sum e_j^2$. So

$$\Phi = b^2 - D^2 + \sum_{j \in J} (x_j^2 - e_j^2), \qquad f := \sum_{j \in J}(x_j - e_j) = D - b .$$

The statements (56) and (57) and their proofs hold without change. Also $-k \le q \le k$ and $R \le b + k$.

**Let** $c \le 0$, **or let** $J$ **be empty.** In the same way as (58) we get $\Phi \le \mu R + b^2 - D^2$. If there was no move, this is $q^2 - D^2 \le k^2 - D^2 < 0$ by (51). If there was a move, then $z_T < 0$ for the same reason as in 1.2, so $-k \le b < \mu$. By convexity $b^2 + \mu(b + k) \le \max(k^2, 2\mu^2 + \mu k)$. Both numbers are less than $D^2$, because $k^2 < D^2$ and $2\mu^2 + \mu/10 < 0.0056$.

**Let** $c > 0$. Then $c \le b + \mu$, so $b > -\mu$. We have (E) or (N) of 4.5, with $z = b$.

*In (E), and in (N) with* $b \le 0$, we have $b < 2\mu < D$, so $f > 0$. We may use (57) with $\theta = \mu$. So $\Phi \le G(D - b) + \mu(b + k) + b^2 - D^2$.

* For $b \le 0$ this is $2(b+\mu)(D - b) + \mu(b+k) + b^2 - D^2$. Its derivative in $b$ is $2D - 2b - \mu > 0$. So it is at most its value at $b = 0$, which is $2\mu D + \mu k - D^2$.
* For $b \ge 0$ it is $(b + 2\mu)(D - b) + \mu(b+k) + b^2 - D^2 = b(D - \mu) + 2\mu D + \mu k - D^2$. This is again $2\mu D + \mu k - D^2$ at $b = 0$, and it increases in $b$.

As $b < 2\mu$, we get $\Phi < 4\mu D - 2\mu^2 + \mu k - D^2$. With $k \le 1/10$ and $D > 0.1622$ this is less than $-0.003$, because $4\mu D - D^2$ decreases for $D \ge 2\mu$. So $\Phi < 0$.

*In (N) with* $b > 0$ we use $\theta = 0$. If there was no move, then $x_j = e_j + s_j > e_j$ for all rows. If $z_T \ge \mu$, then a row that gave away jobs has $x_j > z_T \ge \mu > e_j$, and the other rows have $x_j > e_j$ anyway. As $c > 0$, the set $J$ is not empty. So $f > 0$, that is, $b < D$. Hence

$$\Phi \le (b + 2\mu)(D - b) + b^2 - D^2 = (D - b)(2\mu - D) < 0 .$$

So the cost drops in all cases, a contradiction. Hence $D \le \Lambda(p)$. This proves Theorem 6. ∎

## 5. Proof of Theorem 7

Let $1/4 < p \le 1/3$ and $\varepsilon \ge 0$. Let every exposed column with a small job have load at most $1 + \varepsilon$. Let $P$ not have exactly three jobs. Put

$$B = D - \varepsilon, \qquad A = \lambda + \varepsilon = p - B, \qquad \rho = \max(0, 1 - 3p - \varepsilon) .$$

(In this section $A$ and $B$ are numbers.) As $X = 1 + \varepsilon + B$, we have to show $B \le \tfrac{p}{2} + \tfrac{\rho^2}{2p}$. **Suppose that**

$$B > \frac{p}{2} + \frac{\rho^2}{2p} . \tag{64}$$

We derive a contradiction. Put

$$\kappa = B - A = 2B - p, \qquad K = \sqrt{B^2 - A^2} = \sqrt{\kappa p} .$$

By (64) $B > p/2$ and $K^2 = p(2B - p) > \rho^2$. Also $A \ge \lambda > 0$, so $B < p$. Hence

$$0 < A < \tfrac{p}{2} < B < p, \qquad \rho < K < B, \qquad 0 < \kappa < K, \qquad p - 2A = \kappa . \tag{65}$$

Here $\kappa < K$ follows from $\kappa^2 < \kappa p$, and this follows from $\kappa = B - A < p$.

**Lemma C applies.** Let $T$ be an exposed column with a small job. Then $e_T \le \varepsilon$. So by (23) every set of jobs of $T$ with total size below $p$ has total size at most $\lambda + \varepsilon = A$. Every small job alone is such a set. Now add the small jobs of $T$ one at a time. If the total is at most $A$, then with the next job it is at most $2A < p$, so it is again at most $A$. So the total of all small jobs of $T$ is at most $A < p$, and (28) holds.

**The column** $H$ **is not** $T_0$ **and not a row.** These columns have exactly two cores. But all jobs of $H$ are cores, and $H$ does not have exactly two jobs.

### 5.1 Numbers at level $\varepsilon$

We compare costs at level $\varepsilon$. So $P$ contributes $B^2$. The set $H$ alone on a machine contributes $A^2$, because its load is $1 - \lambda = 1 + \varepsilon - A$.

For the column $T_0$ let $v$ be the total size of its small jobs, and let $a = \alpha + \varepsilon$ with the $\alpha$ of $T_0$. So its load is $1 + \varepsilon + v - a$. For row $j$ let $V_j$ be the total size of its small jobs, let $\beta_j = \alpha_j + \varepsilon$, and let $w_j = \beta_j - V_j$. So its load is $1 + \varepsilon - w_j$. These columns are exposed. If they have small jobs, their load is at most $1 + \varepsilon$ by assumption. If they have none, their load is $1 - \alpha \le 1$. So with Lemma C

$$0 \le v \le a \le A, \qquad 0 < s_j \le \beta_j \le A, \qquad 0 \le w_j \le \beta_j . \tag{66}$$

We fix an order of all rows that respects the order of each branch. We use the rows in this order, and we may stop after any number of them. The rows used so far are called a *prefix*. Let $\Sigma$ be the sum of their steps, and let

$$g = p - a - \Sigma, \qquad u = a + g = p - \Sigma .$$

So $1 + \varepsilon + g$ is the load of the triple $\lbrace p, z_1, z_2 \rbrace$ without small jobs. Before the first row $g = p - a \ge p - A = B > K$. After all rows $g \le 1 - 3p - \varepsilon \le \rho < K$ by (50).

The small jobs of one column are called its *tail*. In this proof a tail always moves as a whole.

### 5.2 Two rearrangements

If row $j$ is used and keeps its tail, its contribution to the cost changes by

$$(s_j - w_j)^2 - w_j^2 = s_j(s_j - 2w_j) .$$

For a prefix let $\gamma$ be the largest one of the number 0 and the numbers $s_j - 2w_j$ of the used rows. So $0 \le \gamma \le A$. If all used rows keep their tails, they change the cost by at most $\gamma\Sigma = \gamma(p - u)$. Put

$$N = 2av - a^2 + g^2 - K^2 .$$

**Rearrangement 1.** Use the rows of the prefix. The tail of $T_0$ goes to $H$. All other tails stay. Then $H$ contributes $(v - A)^2$ and the triple contributes $g^2$. The old contributions of $P$ and $T_0$ were $B^2$ and $(v-a)^2$. We have $(v-A)^2 + g^2 - B^2 - (v-a)^2 = N - 2Av$. So the change $\Phi_1$ of the cost satisfies

$$\Phi_1 \le \gamma(p - u) + N - 2Av . \tag{67}$$

**Rearrangement 2.** If $\gamma = 0$, this is rearrangement 1. If $\gamma > 0$, let $i$ be a used row with $s_i - 2w_i = \gamma$. Do the same as in rearrangement 1, but also move the tail of row $i$ to $H$. We claim that the change $\Phi_2$ satisfies

$$\Phi_2 \le \gamma(\kappa - u) + N . \tag{68}$$

*Proof.* For $\gamma = 0$ this follows from (67), because $Av \ge 0$. Let $\gamma > 0$. We leave out the index $i$. The tail has size $V = \beta - w$. The move changes the contribution of $H$ from $(v - A)^2$ to $(v + V - A)^2$, and the contribution of the row from $(s - w)^2$ to $(s - \beta)^2$. So it lowers the cost by exactly

$$2(\beta - w)(s + A - v - \beta) . \tag{69}$$

We show that this is at least $2A(\gamma - v)$. Here $\beta$ lies between $s$ and $A$, and (69) is concave in $\beta$. So it is enough to look at the two ends.

* At $\beta = s$ it is $2(s - w)(A - v) \ge 2\gamma(A - v) = 2A(\gamma - v) + 2v(A - \gamma) \ge 2A(\gamma - v)$.
* At $\beta = A$ it is $2(A - w)(s - v) = 2A(\gamma - v) + 2w(2A - s + v) \ge 2A(\gamma - v)$.

So $\Phi_2 \le \gamma(p - u) + N - 2Av - 2A(\gamma - v) = \gamma(p - 2A - u) + N$, and $p - 2A = \kappa$. ∎

**Claim.** *One of the rearrangements 1 to 4 changes the cost by at most 0, for a suitable prefix.* (Numbers 3 and 4 are described in 5.4.)

We prove this in 5.3 and 5.4. In 5.5 we show that the change is even negative.

### 5.3 Case 1: some prefix has $0 \le g \le K$

We take this prefix. Then $u = a + g \ge 0$.

**Let** $u \le \kappa$. As $v \le a$ and $a, g \ge 0$, we have $N \le a^2 + g^2 - K^2 \le u^2 - K^2 \le \kappa^2 - K^2$. With $\gamma \le A$ and $K^2 = \kappa p$ we get from (68)

$$\Phi_2 \le A\kappa + \kappa^2 - K^2 = \kappa(A + \kappa - p) = \kappa(B - p) < 0 .$$

**Let** $u > \kappa$. If the right side of (68) is at most 0, we are done. Otherwise $N > \gamma(u - \kappa) \ge 0$, so $\gamma < N/(u - \kappa)$. We insert this in (67). As $p - u = \Sigma \ge 0$ and $(p-u) + (u - \kappa) = p - \kappa = 2A$, we get

$$\Phi_1 \le N\ \frac{p - u}{u - \kappa} + N - 2Av = 2A\left(\frac{N}{u - \kappa} - v\right) . \tag{70}$$

So it is enough to show $N - v(u - \kappa) \le 0$. For fixed $a$ and $g$ this expression is linear in $v$, and $0 \le v \le a$.

* At $v = 0$ it is $g^2 - K^2 - a^2 \le 0$.
* At $v = a$ it is $g^2 - K^2 - a(g - \kappa)$. For $g \ge \kappa$ this is at most 0. For $0 \le g < \kappa$ it is at most $g^2 - K^2 + A(\kappa - g)$. This is convex in $g$. At $g = 0$ it is $A\kappa - K^2 = -\kappa(p - A) < 0$, and at $g = \kappa$ it is $\kappa^2 - K^2 = -\kappa(p - \kappa) < 0$. So it is negative.

So $\Phi_1 \le 0$.

### 5.4 Case 2: no prefix has $0 \le g \le K$

At the start $g > K$, and at the end $g < K$. So some row takes $g$ from a number $y > K$ to a negative number $-\tau$. We call this row $L$. Let $s$, $\beta$, $w$ and $V = \beta - w$ be its numbers. So $s = y + \tau$ with $\tau > 0$. By (66) $s \le A$. Hence

$$\kappa < K < y < s \le A .$$

From now on the prefix is the one **before** $L$, and $\gamma$, $\Sigma$, $u$ and $N$ belong to it. So $g = y$ and

$$u = a + y > \kappa, \qquad N = 2av - a^2 + y^2 - K^2, \qquad p - u = \Sigma \ge 0 .$$

If the right side of (68) is at most 0, we are done. So let it be positive. Then $N > 0$ and $\gamma < N/(u-\kappa)$, and (70) follows in the same way as in 5.3.

**Let** $a \ge y$. The expression $N - v(u - \kappa)$ is linear in $v$ with slope $a - y + \kappa > 0$. So it is at most its value at $v = a$. This is

$$y^2 - K^2 - a(y - \kappa) \le y^2 - K^2 - y(y - \kappa) = y\kappa - p\kappa < 0 .$$

So $\Phi_1 \le 0$ by (70).

**Let** $a < y$. We need two more rearrangements.

**Rearrangement 3.** Do rearrangement 2 and then also use row $L$, which keeps its tail. The contribution of $L$ changes by $s(s - 2w)$, and the contribution of the triple changes by $\tau^2 - y^2 = (\tau + y)(\tau - y) = s(\tau - y)$. Together this is $s(s - 2w + \tau - y) = 2s(\tau - w)$. So the change is

$$\Phi_3 = \Phi_2 + 2s(\tau - w) \le \gamma(\kappa - u) + N + 2s(\tau - w) . \tag{71}$$

**Rearrangement 4.** Use the rows of the prefix and row $L$. The tail of $L$ goes to $H$. The tail of $T_0$ goes to the triple. All other tails stay. If $L$ kept its tail and $H$ stayed without small jobs, $L$ would change the cost by $s(s - 2w)$, and $H$ would contribute $A^2$. Moving the tail of $L$ to $H$ lowers the cost by (69) with $v = 0$ and the numbers of $L$, that is, by $2(\beta - w)(s + A - \beta)$. We show

$$2(\beta - w)(s + A - \beta) \ge 2A(s - w) . \tag{72}$$

The left side is concave in $\beta$, and $\max(s, w) \le \beta \le A$. At $\beta = A$ it is $2s(A - w) = 2A(s - w) + 2w(A - s) \ge 2A(s-w)$. If $w \le s$, the other end is $\beta = s$, and there the two sides of (72) are equal. If $w > s$, the other end is $\beta = w$, and there the left side is 0 and the right side is negative. So (72) holds.

The triple now contributes $(v - \tau)^2$. So the change satisfies

$$\Phi_4 \le \gamma(p - u) + s(s - 2w) - 2A(s - w) + A^2 - B^2 + (v - \tau)^2 - (v-a)^2 . \tag{73}$$

**The end of case 2.** If the right side of (71) is at most 0, we are done. So let it be positive, too. Together with the right side of (68) being positive this gives

$$\gamma(u - \kappa) < N - 2s \max(0, w - \tau) .$$

We insert this in (73). As $p - u \ge 0$ and $A^2 - B^2 = -K^2$,

$$\Phi_4 \le \frac{p - u}{u - \kappa}\left(N - 2s \max(0, w - \tau)\right) + s(s - 2w) - 2A(s - w) - K^2 + (v - \tau)^2 - (v-a)^2 .$$

Look at the right side as a function of $w$ alone.

* For $w \le \tau$ its slope is $2(A - s) \ge 0$.
* For $w \ge \tau$ its slope is $2(A - s) - 2s(p-u)/(u - \kappa)$. This has the same sign as $(A - s)(u - \kappa) - s(p - u)$. As $s > y$, this number is at most

$$(A - y)(u - \kappa) - y(p - u) = A(u - \kappa) - y(p - \kappa) = A(a + y - \kappa) - 2Ay = -A(y - a + \kappa) < 0 .$$

So the right side is largest at $w = \tau$. There we insert $s = y + \tau$. Then $s(s - 2\tau) = y^2 - \tau^2$ and $s - \tau = y$, so the terms after the first one are

$$y^2 - \tau^2 - 2Ay - K^2 + (v-\tau)^2 - (v-a)^2 = N - 2Ay - 2\tau v .$$

With $(p - u) + (u - \kappa) = 2A$ we get

$$\Phi_4 \le 2A\left(\frac{N}{u - \kappa} - y\right) - 2\tau v . \tag{74}$$

Finally $N \le y(u - \kappa)$. Indeed $N \le a^2 + y^2 - K^2$, because $v \le a$. We have $a^2 \le ya$, because $0 \le a < y$, and $y\kappa \le p\kappa = K^2$, because $y < A < p$. So $N \le ya + y^2 - y\kappa = y(a + y - \kappa)$. Hence $\Phi_4 \le 0$. This proves the claim. ∎

### 5.5 The cost even drops

So far we know only that some rearrangement changes the cost by at most 0. This is not yet a contradiction. We get a strict inequality by changing $B$ a little.

The proof in 5.3 and 5.4 is a calculation with the numbers $p$, $\varepsilon$, $B$, $a$, $v$, $s_j$, $\beta_j$, $w_j$ and with the order of the rows. It uses only the following: the inequalities (64) and (66) with $A = p - B$, the inequality $A > 0$, and that $g \le \rho$ after all rows. The statements (65) follow from these.

Keep all these numbers except $B$. Replace $B$ by a slightly smaller number $B_1$ that still satisfies (64), and $A$ by $A_1 = p - B_1 > A$. Then (66) remains true, because $A$ occurs there only as an upper bound. The numbers $g$ do not change. So the claim holds for $B_1$: there is a rearrangement 1, 2, 3 or 4 whose formula for the change of the cost gives a number $\Phi(B_1) \le 0$.

Now we use *the same* rearrangement with the true number $B$. Let $S$ be the total size of the tails that it moves to $H$. The number $B$ occurs in the exact change of the cost only in the contribution $(S - A)^2 = (S - p + B)^2$ of $H$ and in the old contribution $B^2$ of $P$. We have

$$(S - p + B)^2 - B^2 = (S - p)^2 + 2(S - p)B .$$

At most two tails go to $H$, and by (66) each of them has size at most $A$. So $S \le 2A < p$. Hence

$$\Phi(B) = \Phi(B_1) + 2(S - p)(B - B_1) < \Phi(B_1) \le 0 .$$

So the cost of $x$ can be lowered, a contradiction. So (64) is false. This proves Theorem 7. ∎

**Proof of the consequences.** Let $3/10 \le c \le 1/3$. Then $0 \le \max(0, 1 - 3c - \varepsilon) \le 1 - 3c$. So the bound of Theorem 7 is at most $(1 + \varepsilon + \Lambda(c))\ C \le (\tfrac{7}{6} + \varepsilon)\ C$. The second consequence is the case $\varepsilon = 0$. ∎

### 5.6 Proof of the addendum

As in section 2, $L$ is the smallest load of $x$. We may assume $X > 1$. Let (28) hold, and let $T$ be an exposed column of load $1 + e$. We show that $T$ *has exactly two cores.* Then the condition of the addendum implies the condition of Theorem 7. By (28) the small jobs of $T$ have total size $V < p$. By (23) $V \le \lambda + e$. So the cores of $T$ have total size $1 + e - V \ge 1 - \lambda = h > 0$. So $T$ has a core. It does not have exactly one, because this core would be smaller than $h$. As $T$ is exposed, it has exactly two cores.

It remains to show (28) in the two cases.

**(a)** We use the Crossing Lemma, which is Lemma C of [PEAKS.md](PEAKS.md) (not Lemma C of section 3). For the set $U = \lbrace p \rbrace$ it says the following. Let $Z$ be a set of jobs of a column $T \ne P$, and let $r$ be another job of $T$ with $r < X - L$. Then it is impossible that $\ell(Z) < p \le \ell(Z) + r$. Now let $T$ be exposed. By assumption all its small jobs are smaller than $X - L$. Add them one at a time, starting with the empty set. The total is below $p$ at the start, and by the Crossing Lemma no job raises it to $p$ or more. So (28) holds.

**(b)** Let $P$ have exactly two jobs, let $p \le 1/3$ and $L \le 11/12$, and let $X > 7/6$. By part (i) of Theorem S of [TWO_JOBS.md](TWO_JOBS.md) every column $T \ne P$ has at most one job $r$ with $X - L \le r < p$. Let $Z$ consist of this job, or let $Z$ be empty if there is none. Then $\ell(Z) < p$, and all other small jobs of $T$ are smaller than $X - L$. Add them to $Z$ one at a time. By the Crossing Lemma the total stays below $p$. So (28) holds. ∎

## 6. What is missing

* **Jobs of medium size on overloaded machines.** This is the main gap. Suppose the smallest job $p$ on a busiest machine is between $3C/10$ and $C/3$, this machine does not have exactly three jobs, and $X > 7C/6$. Then by Theorem 6 some exposed machine has a job strictly between $C/30$ and $p$. By Theorem 7 some exposed machine with a job smaller than $p$ has load above $C$. We cannot exclude this.
* **Three jobs on the busiest machine.** Theorem 7 does not cover this case. (Theorem 6 does, and Theorem T1 of [THREE_JOBS.md](THREE_JOBS.md) gives $577/480$ for it in general.) The set $H$ then has exactly two jobs, and it can be a row of the chain. The proof does not treat this.
* **Other values of** $p$. Theorem 6 says nothing for $p < 3C/10$ or $p > C/3$. For $p < 3C/10$ and $\varepsilon = 0$ the bound of Theorem 7 is above $7C/6$.
* **The conjecture.** Nothing here gives a bound below $29/24$ for all instances. The 7/6 question is open.

## 7. What was checked, and how

**The program.** Run

```sh
python -I check_sharp_small_jobs.py
```

The program [`check_sharp_small_jobs.py`](check_sharp_small_jobs.py) needs only the Python standard library, computes with exact numbers and takes about a minute on an idle computer. The last line should be `All checks passed: 24 inequalities, 49 identities.` It has three parts.

* Part 1 checks the numerical inequalities of section 4 and of the comparisons in section 2. Each of them says that a polynomial of degree at most 2 in one variable is negative, or at most 0, on a whole interval. The program computes the exact maximum over the interval. Nothing is sampled.
* Part 2 checks the main algebra of sections 4 and 5: derivatives, values at the ends and formulas for the change of the cost. These are identities between polynomials, and each listed identity is checked completely.
* Part 3 carries out the rearrangements of both proofs on 20,000 random chains each, with whole numbers and with $X$ just above the bound. The cost drops every time. This is a test and not a proof. The test can detect failures, but they are rare. With $0.07$ in place of $1/30$, the cost fails to drop on only one of the 20,000 chains for Theorem 6. To see this, run the program with the option `--weak`.

The program does not check the arguments that lead from the theorems to these formulas. The proofs are by hand and can be read without the program. This note needs no certificate files.

**Arguments.** An AI referee re-derived the proofs of Theorem 6, of Theorem 7 with condition (28), and of the two cases of the addendum line by line from the working notes on which this text is based, and found no gap. In this text the condition of Theorem 7 is stated for all exposed machines. Then (28) follows from it, by the argument at the beginning of section 5, which is the one used for Theorem 5 in SMALL_JOBS.md. This form was added when the text was written. No human expert has checked the proofs.

**Larger tests.** The referee also ran the rearrangements with separate code, which is not included here, in whole numbers: about 11.9 million chains and 387,000 complete instances for Theorem 6, and about 9 million chains and 285,000 complete instances for Theorem 7. The cost dropped every time. These inputs were built to satisfy the conditions and the facts that the proofs use. They are not least-squares schedules. So the tests support the constructions, but they do not test the theorems directly. With weaker assumptions the rearrangements do fail. For Theorem 6 this happens with $0.07$ in place of $1/30$, and for Theorem 7 with $p = C/3$ and $X$ lower than the bound by only $0.0001\ C$. This says something about these rearrangements. It does not say that stronger theorems are false.

## 8. Credits

* Akaki Mamageishvili and Paolo Penna found the family with ratio tending to $7/6$ and proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). It is not used here.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) explains why rearrangements of a bounded number of machines cannot give $7/6$ in general. The chains used here have no bound on the number of machines.
* Case (b) of the addendum to Theorem 7 uses Theorem S of [TWO_JOBS.md](TWO_JOBS.md). Some steps of its proof were already in Lean code of PythonProgrammer77 ([pull request 422963](https://github.com/lefttosolve2/open-math-agents/pull/422963)). See the credits there.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
