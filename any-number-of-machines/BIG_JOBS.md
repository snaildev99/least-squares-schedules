# Least-squares schedules: a busiest machine whose jobs are all larger than a third

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. Theorem B1 is proved by hand. Theorems B2, B3 and B4 are computer-assisted: parts of their proofs are finite checks done by the program in the folder [`big-jobs`](big-jobs). Nothing in this note is formally proved in Lean.

**The 7/6 question is still open.** This note bounds the ratio when every job on the busiest machine is larger than a third of the best makespan. All bounds here are above $7/6$. The note gives no new bound for all instances.

This is a continuation of [PROOF.md](PROOF.md), which we call *the first note*, and of [PEAKS.md](PEAKS.md). The question, its history and the notation are explained in the first note. Another companion is [SMALL_JOBS.md](SMALL_JOBS.md), which is about small jobs. [TWO_JOBS.md](TWO_JOBS.md) contains, among other things, a theorem about a busiest machine with two jobs and $p \le C/3$, under extra conditions. Neither is used here.

## 1. Results

Finitely many jobs are put on $m$ identical machines. $C$ is the best (smallest possible) makespan. $x$ is a least-squares schedule, that is, a schedule whose sum of squared loads is as small as possible. $X$ is the makespan of $x$. The conjecture is $X \le 7C/6$.

All results hold for every number $m$ of machines and for all positive real job sizes.

**Theorem B1 (by hand).** Let $p$ be the smallest job on a machine of $x$, and let $p > C/3$. Then the load of this machine is at most

$$C + \max \left( \frac{p}{2},\ C - 2p \right) .$$

The machine does not have to be a busiest one. The maximum is $C - 2p$ for $p \le 2C/5$ and $p/2$ for $p \ge 2C/5$. If the machine is a busiest one, the theorem gives, for example:

* $X \le 6C/5$ if $p = 2C/5$;
* $X < 29C/24$ if $19C/48 < p < 5C/12$.

In the next three theorems $p$ is the smallest job on a machine of load $X$ in $x$.

**Theorem B2 (computer-assisted).** If $C/3 < p < 5C/12$, then $X < 29C/24$. If $C/3 < p \le 799C/1920 = 0.41614\dots C$, then even

$$X \le \tfrac{4639}{3840}\ C = 1.208072\dots C .$$

**Theorem B3 (computer-assisted).** If $775C/1536 < p \le 3325C/6144$, then $X \le 4639C/3840$. In decimals the range is from $0.50455\dots C$ to $0.54117\dots C$.

**Theorem B4 (computer-assisted, a weaker bound).** If $799C/1920 < p \le 1375C/3072 = 0.44759\dots C$, then

$$X \le \tfrac{1553}{1280}\ C = 1.21328125\ C .$$

**Corollary.** If a machine of load $X$ has at least three jobs and all of them are larger than $C/3$, then it has exactly three jobs, its smallest job is at most $2C/5$, and $X \le 4639C/3840$.

The corollary is proved in section 4.

### What is new, and what is not

An anonymous, computer-assisted preprint that is not peer reviewed ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)) gives $X \le 29C/24$ for all instances. We have not checked it and do not use it. **If it is correct, it already covers most of this note:**

* Theorem B4 then gives nothing new, because $1553/1280 > 29/24$.
* Theorems B2 and B3 then improve the bound only from $29/24 = 4640/3840$ to $4639/3840$. This is a very small improvement, and it holds only in the stated ranges of $p$.
* As a bound on $X$, Theorem B1 is then new only for $19C/48 < p < 5C/12$. There it is better than $29/24$. At $p = 2C/5$ it gives $6/5$.

So two things are new in any case, as far as we know: Theorem B1 with its short proof by hand, and the number $4639/3840 = 1.208072\dots$ in Theorems B2 and B3. Beyond that, this note adds proofs that do not depend on the preprint.

For a busiest machine with three jobs, Theorem P in [PEAKS.md](PEAKS.md) gives $49/40 = 1.225$. The corollary above is better, but only if all three jobs are larger than $C/3$.

### What is not proved

* We do not claim that any bound in this note is sharp.
* Nothing here is about a busiest machine with a job of size at most $C/3$.
* Let the smallest job $p$ of the busiest machine satisfy $5C/12 \le p \le 775C/1536$ or $p > 3325C/6144$. Then this note gives no bound below $29/24$. It gives only $X \le C + p/2$ from Theorem B1, and Theorem B4 for $p \le 1375C/3072$. If $X > C$, the machine has exactly two jobs in these cases, by the corollary.

## 2. Notation and facts used

We scale all sizes so that $C = 1$. We write a job and its size with the same letter. For a set $S$ of jobs, $\ell(S)$ is its total size. The machines of $x$ are called *columns*. We identify a column with the set of its jobs. We fix a schedule $y$ of all jobs with all loads at most 1, and we call its machines *bins*. So every job is at most 1, and the total size of all jobs is at most $m$.

**(1) Exchange.** Let $T$ and $T'$ be two different columns, let $S \subseteq T$ and $S' \subseteq T'$, and let $\ell(S) > \ell(S')$. The sets may be empty. Then $\ell(T') - \ell(S') \ge \ell(T) - \ell(S)$.

**(2)** If $X > 1$, then $\ell(T) - u < 1$ for every column $T$ and every job $u$ of $T$.

**(3) Three loads.** Suppose three loads are replaced by three loads with the same sum. Suppose no new load is larger than the largest old load, and all new loads are larger than the smallest old load. Then the sum of squares becomes smaller.

Facts (1) and (2) are proved in section 3 of the first note. Fact (3) is proved in section 2 of [PEAKS.md](PEAKS.md).

If $X > 1$, then some column has load below 1, because the total size is at most $m$.

## 3. Proof of Theorem B1

Let $P$ be a column with smallest job $p > 1/3$. Suppose that its load is $1 + A$ with

$$A > \max \left( \frac{p}{2},\ 1 - 2p \right) .$$

We derive a contradiction. Put $\lambda = p - A$. As $A > 0$, we have $X > 1$. By (2), $1 + A - p < 1$. So

$$0 < \lambda < \frac{p}{2} < A < p .$$

As $p \le 1$, also $\lambda < 1/2$.

In this section a job is *small* if it is less than $p$, and *large* otherwise. Let $Q$ be a column other than $P$, and write its load as $1 + e$. The number $e$ may be negative.

**(4)** If $S \subseteq Q$ and $\ell(S) < p$, then $\ell(S) \le \lambda + e$, and the other jobs of $Q$ total at least $1 - \lambda$.

*Proof.* By (1) for $\lbrace p \rbrace$ in $P$ and $S$ in $Q$, we get $1 + e - \ell(S) \ge 1 + A - p = 1 - \lambda$. ∎

**Lemma 1.** Let $U$ be a set of small jobs of $Q$ with $\ell(U) \ge p$, and suppose that no proper subset of $U$ has this property. Then $U$ has at least two jobs, and every job of $U$ is larger than $A$.

*Proof.* A small job is less than $p$, so $U$ has $k \ge 2$ jobs. Let $s$ be the smallest job of $U$, and let $S'$ be the set of the other jobs of $U$. By the choice of $U$ we have $\ell(S') < p$. So $\ell(S') \le \lambda + e$ by (4). Also

$$\ell(S') \ge \frac{k-1}{k}\ \ell(U) \ge \frac{p}{2} > \lambda .$$

Put $a = \ell(S') - \lambda$. Then $0 < a \le e$. In particular $e > 0$.

Suppose $s \le A$. Let $T_0$ be a column of load $1 - d$ with $d > 0$. It is neither $P$ nor $Q$, because these have loads above 1. Move $S'$ to $P$, move $p$ to $Q$, and move $s$ to $T_0$. The new loads, minus 1, are

* for $P$: $A - p + \ell(S') = a$. This is positive and at most $e$.
* for $Q$: $e + p - \ell(U)$. This is at most $e$. It is also equal to $(e - a) + (A - s)$, so it is at least 0.
* for $T_0$: $s - d$. This is more than $-d$ and less than $A$.

The old loads, minus 1, were $A$, $e$ and $-d$. So no new load is larger than the largest old load, and all new loads are larger than the smallest old load. By (3) the sum of squares becomes smaller. This contradicts the choice of $x$. So $s > A$. ∎

**The weights.** We give each job $s$ a weight.

* *Type I*, weight 1: $s \ge 1 - \lambda$.
* *Type II*, weight $1/2$: $s$ is not of type I, and either $s \ge p$, or both $s \ge (1-\lambda)/2$ and $s > A$.
* *Type III*, weight $1/4$: $s$ is not of type I or II, and $s > A$.
* All other jobs have weight 0.

So every job larger than $A$ has weight at least $1/4$, and every large job has weight at least $1/2$.

**Every bin has weight at most 1.** Every job with positive weight is larger than $\lambda$, because $p > \lambda$, $A > \lambda$ and $1 - \lambda > \lambda$. So a job of type I shares its bin with no other job of positive weight. Now consider bins without a job of type I. If such a bin had weight above 1, it would contain one of the following four sets. We show that each of them has total size above 1.

*Three jobs of type II.* Each of them is larger than $1/3$. This is clear if the job is at least $p$. Otherwise it is at least $(1-\lambda)/2$ and larger than $A$. If $\lambda < 1/3$, then $(1-\lambda)/2 > 1/3$. If $\lambda \ge 1/3$, then $A > \lambda \ge 1/3$.

*Two jobs of type II and one of type III.* If the first two are both at least $p$, the total is more than $2p + A > 1$. If they are both at least $(1-\lambda)/2$, the total is more than $1 - \lambda + A > 1$. Otherwise the total is more than $p + (1-\lambda)/2 + A$. This is the average of $2p + A$ and $1 - \lambda + A$, so it is above 1.

*One job of type II and three of type III.* Suppose first that the job of type II is at least $p$. The total is more than $p + 3A$. If $p \ge 2/5$, then $p + 3A > 5p/2 \ge 1$. If $p \le 2/5$, then $p + 3A > p + 3(1 - 2p) = 3 - 5p \ge 1$. Otherwise the job of type II is at least $(1-\lambda)/2 = (1 - p + A)/2$. The total is more than $1/2 - p/2 + 7A/2$. If $p \ge 2/5$, this is more than $1/2 + 5p/4 \ge 1$. If $p \le 2/5$, it is more than $1/2 - p/2 + 7(1-2p)/2 = 4 - 15p/2 \ge 1$.

*Five jobs of type III.* The total is more than $5A$. If $p \ge 2/5$, then $5A > 5p/2 \ge 1$. If $p \le 2/5$, then $5A > 5(1-2p) \ge 1$.

**The column $P$ has weight at least 3/2.** The job $p$ has weight at least $1/2$. The other jobs of $P$ total $1 - \lambda > 0$, and they are all large. If there is only one of them, it has type I and weight 1. If there are at least two, each has weight at least $1/2$.

**Every other column $Q$ has weight at least 1.**

*Case 1: the small jobs of $Q$ total less than $p$.* By (4) the large jobs of $Q$ total at least $1 - \lambda > 0$. If there is only one large job, it has type I. If there are at least two, each has weight at least $1/2$.

*Case 2: the small jobs of $Q$ total at least $p$.* Then $Q$ contains a set $U$ as in Lemma 1. Its jobs are larger than $A$, and there are at least two of them. If $Q$ also has a large job, the weight is at least $1/4 + 1/4 + 1/2 = 1$.

Now suppose that all jobs of $Q$ are small. Let $B$ be the set of the jobs of $Q$ that are larger than $A$. It contains $U$, so it has at least two jobs. Let $u$ be its largest job. Let $V$ be the total size of the jobs of $Q$ outside $B$. We claim that $V + u < p$. Otherwise $u$ and the jobs outside $B$ together contain a set as in Lemma 1. All jobs of this set are larger than $A$, so it can only be $\lbrace u \rbrace$. But it has at least two jobs, a contradiction. So $V + u < p$, and by (4) the jobs of $B$ other than $u$ total at least $1 - \lambda$.

* If $B$ has two jobs, the second one is at least $1 - \lambda$. It has type I and weight 1.
* If $B$ has three jobs, the second largest is at least $(1-\lambda)/2$, and it is larger than $A$. So this job and $u$ both have weight at least $1/2$.
* If $B$ has at least four jobs, the weight is at least $4 \cdot 1/4 = 1$.

**The contradiction.** The columns together have weight at least $(m - 1) + 3/2 > m$. The bins together have weight at most $m$. But both contain the same jobs. ∎

**The two examples in section 1.** At $p = 2/5$ both terms of the maximum are $1/5$. Further, $1 - 2p < 5/24$ holds exactly for $p > 19/48$, and $p/2 < 5/24$ holds exactly for $p < 5/12$.

## 4. Facts for the computer-assisted theorems

From now on $P$ is a column of load $X = 1 + D$ with $D > 0$. We call it the *peak*. If there are several columns of load $X$, we fix one of them. All other columns are called *ordinary*. Let $p$ be the smallest job of $P$, and let $p > 1/3$. Put

$$\lambda = p - D, \qquad H = P \setminus \lbrace p \rbrace, \qquad h = \ell(H) = 1 + D - p = 1 - \lambda .$$

**(5)** We have $\lambda > 0$ and $h \ge p$. Further, $D \le 1 - 2p$ if $p \le 2/5$, and $D \le p/2$ if $p \ge 2/5$.

*Proof.* By (2), $h < 1$, so $\lambda > 0$. The load of $P$ is above 1, so $P$ has at least two jobs. All jobs of $H$ are at least $p$. The bounds on $D$ are Theorem B1. ∎

**(6)** $P$ has two or three jobs. If it has three, then $p \le 2/5$.

*Proof.* If $P$ has $k$ jobs, then $1 + D \ge kp$. Let $k \ge 4$. Then $D \ge 4p - 1$. But $4p - 1 > 1 - 2p$ and $4p - 1 > p/2$ for $p > 1/3$, against (5). Let $k = 3$ and suppose $p > 2/5$. Then $D \ge 3p - 1 > p/2$, against (5). ∎

*Proof of the corollary in section 1.* Three jobs larger than $1/3$ have total size above 1. So $X > 1$, and (6) applies. As $2/5 < 799/1920$, Theorem B2 gives the bound. ∎

**Lemma 2 (pad).** Add one machine and one job of size 1. Let $x^+$ be the schedule that puts the new job alone on the new machine and agrees with $x$ otherwise. Then $x^+$ is a least-squares schedule of the larger instance.

*Proof.* We measure the cost of a schedule by the sum of $(\text{load} - 1)^2$. For a fixed number of machines and fixed jobs this differs from the sum of squared loads by a constant. Take any schedule of the larger instance on its $m + 1$ machines. Let $S$ be the set of jobs that share the machine of the new job. The other $m$ machines have total load at most $m$, so one of them has load $1 - d$ with $d \ge 0$. Move $S$ to this machine. The cost changes by

$$(\ell(S) - d)^2 - d^2 - \ell(S)^2 = -2\ell(S) d \le 0 .$$

Now the new job is alone. The other $m$ machines carry a schedule of the old jobs, so their cost is at least the cost of $x$. So the cost of every schedule is at least the cost of $x^+$. ∎

We write $T$ for the column of $x^+$ that contains only the new job. Its load is exactly 1. By Lemma 2, no rearrangement of some columns of $x$ together with the column $T$ makes the sum of squares smaller.

**Lemma 3.** Let $Q$ be an ordinary column of $x$. We call its jobs of size at least $p$ *large* and its jobs larger than $D$ and smaller than $p$ *medium*.

* (a) $Q$ has a job larger than $D$. The jobs of $Q$ of size at most $D$ total at most $p$.
* (b) If the medium jobs of $Q$ total less than $p$, then the large jobs of $Q$ total at least $h$.
* (c) If the medium jobs of $Q$ total at least $p$, then there are at least two of them, and the jobs larger than $D$, without one largest medium job, total at least $h$.

*Proof.* We use the Domination Lemma (Lemma D in section 3 of [PEAKS.md](PEAKS.md)) with the split of $P$ into $\lbrace p \rbrace$ and $H$. Let $S \subseteq Q$ with $\ell(S) < p$, and let $S'$ be the set of the jobs of $Q$ outside $S$ that are larger than $D$. Let $1 - d$ be the smallest load of $x$. Then $d > 0$, so $S \cup S'$ contains all jobs of $Q$ of size at least $D + d$. The lemma says that $\ell(S) \ge p$ or $\ell(S') \ge h$. So $\ell(S') \ge h$.

For (a) take $S = \emptyset$. The jobs larger than $D$ total at least $h > 0$. The load of $Q$ is at most $1 + D$, so the other jobs total at most $1 + D - h = p$. For (b) let $S$ be the set of the medium jobs. For (c), each medium job is less than $p$, so there are at least two. Let $S$ consist of one largest medium job. ∎

## 5. The argument behind the certificates

In this section we assume that there is a peak as in section 4 with

$$D > D_0 \qquad \text{and} \qquad p_0 < p \le p_1 ,$$

where $D_0, p_0, p_1$ are given numbers. A certificate shows that this is impossible. The pair $(p, D)$ belongs to the instance and is fixed during the whole argument.

### 5.1 Step functions

A *step function* $f$ is given by an integer $K \ge 1$ and *levels* $0, 1, \dots, n-1$. Level $i$ goes from its left end $a_i$ to its right end $b_i$ and has an integer weight $u_i$. We require

$$0 < a_0 < b_0 = a_1 < b_1 = a_2 < \dots < b_{n-1} = 1 \qquad \text{and} \qquad 1 \le u_0 \le u_1 \le \dots \le u_{n-1} \le K .$$

Each left end is *open* or *closed*. If it is open, a job of size exactly $a_i$ does not belong to level $i$. If it is closed, it does. So level $i$ consists of the sizes $s$ with $a_i < s \le b_i$, with two changes: $s = a_i$ is included if the left end of level $i$ is closed, and $s = b_i$ is excluded if the left end of level $i + 1$ is closed. A job in level $i$ has weight $u_i$. All smaller jobs have weight 0. We say that they are in level $-1$. The number $a_0$ is called the *first cut*.

The ends may depend on the instance. Each of them is a constant, or a constant plus or minus one of $\lambda$, $p$, $D$.

We use only step functions with this property: **every set of jobs of total size at most 1 has weight at most $K$.** So every bin has weight at most $K$.

### 5.2 Classes of columns

Let $f$ be a step function, and let $Q$ be an ordinary column. We describe $Q$ as follows.

* $B$ is the list of the levels of the jobs larger than $D$, for the jobs in decreasing order. We call these jobs *big*. Level $-1$ is possible here. Let $nb$ be the number of big jobs.
* $S$ is the list of the levels of the jobs of size at most $D$ with positive weight, for the jobs in decreasing order.
* The remaining jobs have size at most $D$ and weight 0, so they are at most $a_0$. We put them into *bundles*. At first every such job is its own bundle. While there are two bundles with total size at most $a_0$, we join two such bundles. At the end every bundle is at most $a_0$, and any two bundles together are more than $a_0$. If there are at most three bundles, let $ns$ be their number. If there are at least four, we put $ns = 4$, keep the three largest bundles, and join all others to a fourth block, the *rest*.
* $m_1$ is the number of large jobs. These are the first $m_1$ big jobs. The other big jobs are the medium jobs.
* $op = 0$ if the medium jobs total less than $p$, and $op = 1$ otherwise.

The *class* of $Q$ is $(B, S, m_1, op, ns)$. So $Q$ is split into *parts*: the big jobs, the jobs of $S$, the bundles, and the rest if $ns = 4$. Each part is a job or a set of jobs that we move together. Let $z_1 \ge z_2 \ge \dots$ be the big jobs, $t_1 \ge t_2 \ge \dots$ the jobs of $S$, and $s_1 \ge s_2 \ge \dots$ the bundles that we keep, followed by the rest. The sizes of the parts satisfy the following inequalities.

* (c1) $z_i > D$, and $z_i$ lies in its level, and $z_{i-1} \ge z_i$.
* (c2) $t_i \le D$, and $t_i$ lies in its level, and $t_{i-1} \ge t_i$.
* (c3) $s_i > 0$ for all bundles and for the rest.
* (c4) $s_1 \le a_0$, and $s_{i-1} \ge s_i$ for the bundles (not for the rest).
* (c5) If we keep at least two bundles, the two smallest of them total more than $a_0$.
* (c6) All parts together total at most $1 + D$.
* (c7) The large jobs are at least $p$, and the medium jobs are less than $p$.
* (c8) If $op = 0$, the large jobs total at least $h$. If $op = 1$, the medium jobs total at least $p$, and all big jobs except the largest medium job total at least $h$.

Here (c8) is Lemma 3. Lemma 3 also shows that there is a big job, that $m_1 \ge 1$ if $op = 0$, and that there are at least two medium jobs if $op = 1$.

### 5.3 Inequalities from exchanges

Let $Q$ and $c$ be two different ordinary columns. We move parts between the columns $P$, $Q$, $c$ and $T$, or only between $P$, $Q$ and $T$. The parts of $P$ are $H$ and $p$. The set $H$ is moved as one part, also if it has two jobs. By Lemma 2 the sum of squared loads cannot become smaller. This gives inequalities for the sizes. Loads that occur both before and after the move can be ignored.

**(E1) Two loads change.** Let the loads $a$ and $b$ be replaced by $a - \delta$ and $b + \delta$, and let $E = a - b$. The sum of squares changes by $2\delta(\delta - E)$. So $\delta(\delta - E) \ge 0$. This means that one of two cases holds: $\delta \le 0$ and $\delta \le E$, or $\delta \ge 0$ and $\delta \ge E$. In each case both inequalities are linear.

**(E2) Any number of loads.** Let $n_1, n_2, \dots$ be the new and $o_1, o_2, \dots$ the old loads. Suppose we know numbers with $g_i \le n_i \le g_i'$. Then $n_i^2 \le (g_i + g_i') n_i - g_i g_i'$. For every number $v_i$ we have $o_i^2 \ge 2 v_i o_i - v_i^2$. So

$$\sum_i \bigl( (g_i + g_i') n_i - g_i g_i' \bigr) - \sum_i \bigl( 2 v_i o_i - v_i^2 \bigr) \ge 0 .$$

This is a linear inequality.

### 5.4 Families and boxes

We start with a step function $F_0$ with constant $K_0$, the *first function*, for which the peak has weight more than $K_0$. Each bin has weight at most $K_0$. So not all ordinary columns can have weight $K_0$ or more. **Hence some ordinary column has $F_0$-weight less than $K_0$.** Its class with respect to $F_0$ is called a *family*. There are finitely many families.

For a column of a given family we take as coordinates two numbers that determine $p$ and $D$, and the sizes of the parts of the column. For each family there is a *root box*. It is a product of intervals that contains the coordinates of every column of this family. The certificate cuts each root box into finitely many smaller boxes. In all boxes the intervals are open on the left and closed on the right.

**When a column fits into a box.** Let $G$ be a box of a family. The *rows* of $G$ are the linear inequalities listed in section 6.2. They say that the coordinates lie in the box. They also contain (5) and the inequalities (c1) to (c8) for the family, *including the exact levels of $F_0$ with their open and closed ends*. (For the files of kind 1 in section 5.5 the list is a little shorter.) We say that an ordinary column $Q$ *fits into* $G$ if its jobs can be divided into parts, one for each coordinate of the family, such that all rows of $G$ hold. The big jobs must be single jobs in decreasing order, and so must the jobs of $S$. The bundles may be any sets of jobs of size at most $D$. They need not come from the joining process in 5.2.

There are two types of boxes, E and L. The certificate lists all boxes of all families in one fixed order.

* **Type E (exchange).** The rows of the box and some inequalities (E1), (E2) for the columns $P$, $Q$, $T$ contradict each other. So no ordinary column $Q$ fits into the box.
* **Type L (one more column).** The box comes with a step function $f$ with constant $K$. For every column $Q$ that fits into the box, $f$ gives $P$ and $Q$ together a weight of more than $2K$. Every bin has weight at most $K$, so all jobs together have weight at most $mK$. Suppose $Q$ fits into the box. Then the other $m - 2$ columns have total weight less than $(m-2)K$. If $m = 2$, this is a contradiction. Otherwise there is an ordinary column $c \ne Q$ of $f$-weight less than $K$. For every class that $c$ can have with respect to $f$, the certificate shows a contradiction. It uses the rows of the box, the inequalities (c1) to (c8) for $c$ and $f$, inequalities (E1), (E2) for the columns $P$, $Q$, $c$, $T$, and **the fact that $c$ does not fit into any box of type L that stands earlier in the list.**

**Lemma 4 (order of elimination).** If all boxes are of these two types, no ordinary column fits into any box.

*Proof.* We go through the list in its order. Consider a box $G$, and suppose that no ordinary column fits into an earlier box. If $G$ has type E, then no ordinary column fits into it. If $G$ has type L and $Q$ fits into it, then there is a column $c$ as described. By assumption $c$ does not fit into an earlier box. So we have a contradiction. ∎

The pair $(p, D)$ is the same for all columns of the instance. So the statement that $c$ does not fit into an earlier box is about the same pair $(p, D)$.

**What an earlier box excludes.** We know only that $c$ does not satisfy *all* rows of $G$. Suppose the sizes of $c$ lie in the intervals of $G$, but one of them lies outside the level of $F_0$ that the family of $G$ assumes. Then $G$ does *not* exclude $c$. This is also true if the size is exactly an end of the level that does not belong to the level.

Lemma 4 contradicts the existence of a column of $F_0$-weight less than $K_0$, because such a column lies in the root box of its family and so fits into one of the boxes. So a peak with $D > D_0$ and $p_0 < p \le p_1$ is impossible.

### 5.5 The first functions

There are two kinds of certificate files. We call them kind 1 and kind 5, and their file names begin with `c1` and `c4`. These numbers are only names. There are no other kinds.

**Files of kind 1.** Here $p_0 = 1/3$ and $p_1 = 389376/983040 = 0.39609\dots$. The function $F_0$ has weight 1 for $1/3 < s \le 2/3$ and weight 2 for $2/3 < s \le 1$, and $K_0 = 2$. A set of total size at most 1 has at most two jobs above $1/3$, and if one of them is above $2/3$, it is the only one. So its weight is at most 2. The job $p$ has weight at least 1. We have $\lambda = p - D < p_1 - D_0 < 1/3$, so $h > 2/3$. If $H$ is one job, it has weight 2. If $H$ has two jobs, each is larger than $1/3$, and together they weigh at least 2. So the peak weighs at least 3.

An ordinary column $Q$ of weight at most 1 has at most one job above $1/3$ and none above $2/3$. Every large job is above $1/3$, so $m_1 \le 1$. If $op = 0$, then by Lemma 3 the only large job is at least $h > 2/3$, which is impossible. So $op = 1$. If $m_1 = 1$, all medium jobs are at most $1/3$. If $m_1 = 0$, all medium jobs except one largest are at most $1/3$. Let $m_2 \ge 2$ be the number of medium jobs. The load is at most $1 + D$, and each medium job is more than $D$. So $m_1 p + (m_2 - 1) D < 1$, and hence $m_1 p_0 + (m_2 - 1) D_0 < 1$. The jobs of $Q$ of size at most $D$ are taken together as one part. So a family is given by three numbers $(m_1, m_2, r)$. Here $r = 1$ if there are jobs of size at most $D$, and $r = 0$ if not. For $D_0 = 204544/983040$ there are 14 families.

**Files of kind 5.** Here $p_0 \ge 2/5$, so the peak has two jobs by (6). The function $F_0$ has $K_0 = 5$ and the levels

| level | sizes | weight |
|---|---|---|
| 0 | $1/6 < s \le 1/3$ | 1 |
| 1 | $1/3 < s \le 1/2$ | 2 |
| 2 | $1/2 < s < 2/3$ | 3 |
| 3 | $2/3 \le s < 5/6$ | 4 |
| 4 | $5/6 \le s \le 1$ | 5 |

So the left ends of the last two levels are closed. A job of weight $u$ is at least $u/6$, and it is more than $u/6$ if $u \le 3$. Two jobs of weight at least 4 have total size above 1. So a set of weight at least 6 has total size above 1. The program checks this, and it checks that the peak weighs at least 6. It also finds the families: it lists all classes of weight at most 4 in the way described in section 7.

## 6. The certificates

There are five certificates. They are text files, compressed with xz, about 38.9 MB together. They are attached to [release v1.2](https://github.com/snaildev99/least-squares-schedules/releases/tag/v1.2). Their SHA-256 sums are in [`big-jobs/RELEASE_FILES.txt`](big-jobs/RELEASE_FILES.txt). We put $N = 983040$.

| file | jobs on the peak | range of $p$ | excluded | families | boxes | classes |
|---|---|---|---|---|---|---|
| `c1_0.txt.xz` | 2 | $327680/N < p \le 389376/N$ | $D > 204544/N$ | 14 | 160 | 109600 |
| `c1_1.txt.xz` | 3 | $327680/N < p \le 389376/N$ | $D > 204544/N$ | 14 | 166 | 105445 |
| `c4_409088.txt.xz` | 2 | $409088/N < p \le 440000/N$ | $D > 209664/N$ | 115 | 124 | 2320 |
| `c4_496000.txt.xz` | 2 | $496000/N < p \le 512000/N$ | $D > 204544/N$ | 75 | 205 | 99025 |
| `c4_512000.txt.xz` | 2 | $512000/N < p \le 532000/N$ | $D > 204544/N$ | 75 | 112 | 36555 |

The last column counts the classes of the column $c$, over all boxes of type L. The first two files have kind 1, the other three have kind 5.

### 6.1 The lines of a file

All entries are integers, except for the letters and words at the beginning of lines, the types of the boxes, and the moves in 6.3. They are separated by spaces. Levels, rows, coordinates and boxes are counted from 0.

* **`HEAD kind three D0 D1 p0 p1`** is the first line. `kind` is 1 or 5. `three` is 1 if the peak has three jobs and 0 if it has two. The other numbers are in units of $1/N$. `D1` is an upper bound for $D$. It follows from (5): we have $D \le 1 - 2p < 1 - 2p_0$ in kind 1, and $D \le p/2 \le p_1/2$ in kind 5.
* **`ROOT ...`** is the second line in files of kind 5. It contains $F_0$, written like a line `F` of kind 5 but with the word `ROOT`. Its ends have no moving parts.
* Then come the boxes, in the order of Lemma 4. Each box is a line `BOX`, followed by the lines that belong to it.
* **`END`** is the last line.

**Coordinates.** The first two coordinates are $x_0 = p$, $x_1 = D$ in kind 1, and $x_0 = D$, $x_1 = \lambda$ in kind 5. So $\lambda = x_0 - x_1$ in kind 1, and $p = x_0 + x_1$ in kind 5. Always $h = 1 - \lambda$. The coordinates $x_2, x_3, \dots$ are the sizes of the parts of the column $Q$: first the big jobs in decreasing order, then the jobs of $S$ in decreasing order, then the bundles in decreasing order, then the rest. In kind 1 there is no list $S$, and all jobs of size at most $D$ are one part. In the trees of a box of type L there are more variables: the coordinates of the box are followed by the parts of the column $c$, in the same order.

**The line `BOX`.**

* Kind 1: `BOX type m1 m2 r lo hi lo hi ...`.
* Kind 5: `BOX type nb nt m1 op ns B... S... lo hi lo hi ...`. Here `nb` and `nt` are the lengths of the lists $B$ and $S$ of the family, and `B...` and `S...` are these two lists of levels of $F_0$.

`type` is `E` or `L`. There is one pair `lo hi` for each coordinate, in units of $1/N$. It means that the coordinate is more than `lo` and at most `hi`.

**A box of type E** is followed by one proof tree (section 6.3).

**A box of type L** is followed by these lines.

* **`F K n ...`** is the step function $f$ with $n$ levels. In kind 1 there are three numbers `a b u` for each level: left end, right end, weight. The ends are in units of $1/960$, and all left ends are open. In kind 5 there are six numbers `a ta b tb u cl` for each level. The left end is $a/960$ plus a moving part given by `ta`. The right end is $b/960$ plus a moving part given by `tb`. The weight is `u`. The left end is closed if `cl` is 1 and open if it is 0. The moving part is $0, \lambda, p, D$ for the values 0, 1, 2, 3, and $-\lambda, -p, -D$ for the values $-1, -2, -3$.
* Then there are lines that bound the weight of $P$ and $Q$ from below. In kind 1 these are the line `T`, one line for each coordinate of the box, and a last line for $h$. Each of them, except `T`, contains two multiplier lists. The first list proves a lower bound for this number and the second one an upper bound. In kind 5 there is one line `W i list` for each of the numbers $h$, $p$, the big jobs of $Q$, and the jobs of $S$, in this order. The list proves that the job is at least the left end of level $i$ of $f$, and more than it if the left end is open. If nothing is claimed about the job, the line is `W -1`.
* For each class of $c$ there is a line **`K nb nt m1 op ns B... S...`**, followed by one proof tree. The levels are those of $f$.

**Multiplier lists.** A list is written as `k i1 y1 i2 y2 ... ik yk`. The numbers `i1`, ..., `ik` are numbers of rows, and the numbers `y1`, ..., `yk` are integers that are not negative. The rows are numbered in the order of 6.2, followed by the rows that were added on the path in the proof tree.

### 6.2 The rows and their order

Every row is a linear inequality. A row is *strict* if it has the sign $>$ or $<$. We write a row as $R \ge 0$ or $R > 0$, where $R$ is the larger side minus the smaller side.

**Rows of a box, kind 1.** Let $b_1, \dots, b_k$ with $k = m_1 + m_2$ be the big jobs.

* (a1) For each coordinate of the box two rows: first that it is more than `lo`, then that it is at most `hi`.
* (a2) $1 + D \ge 2p$. This is $h \ge p$.
* (a3) $1 - 2p \ge D$.
* (a4) Only if `three` is 1: $1 + D \ge 3p$.
* (a5) $1 + D$ is at least the sum of all coordinates of the box except $x_0$ and $x_1$.
* (a6) $b_1 \ge b_2$, then $b_2 \ge b_3$, and so on.
* (a7) $b_k > D$.
* (a8) If $m_1 = 1$: $b_1 \ge p$. Then, in all cases: the largest medium job is less than $p$.
* (a9) The medium jobs total at least $p$.
* (a10) All big jobs except the largest medium job total at least $h$.

**Rows of a box, kind 5.**

* (b1) For each coordinate of the box two rows: first that it is more than `lo`, then that it is at most `hi`.
* (b2) $p > p_0$, then $p \le p_1$.
* (b3) $1 + D \ge 2p$.
* (b4) $p \ge 2D$.
* Then the rows (c1) to (c8) for the column $Q$, its family and $F_0$.

**Rows (c1) to (c8).** These are the inequalities of 5.2 in the following order.

* (c1) For each big job $z_i$, in decreasing order: First $z_i > D$. Then its level. For a level $j \ge 0$ these are two rows, $z_i > a_j$ (or $z_i \ge a_j$ if the left end is closed) and $z_i \le b_j$ (or $z_i < b_j$ if the left end of level $j+1$ is closed). For level $-1$ it is one row, $z_i \le a_0$. Then, if $i > 1$, $z_{i-1} \ge z_i$.
* (c2) For each job $t_i$ of $S$, in decreasing order: First $t_i \le D$. Then the two rows of its level. Then, if $i > 1$, $t_{i-1} \ge t_i$.
* (c3) For each bundle and for the rest: $s_i > 0$.
* (c4) If $ns \ge 1$: $s_1 \le a_0$. If $ns \ge 2$: $s_1 \ge s_2$. If $ns \ge 3$: $s_2 \ge s_3$.
* (c5) If $ns = 2$: $s_1 + s_2 > a_0$. If $ns \ge 3$: $s_2 + s_3 > a_0$.
* (c6) $1 + D$ is at least the sum of all parts of the column.
* (c7) If there is a large job: the smallest large job is at least $p$. Then, if there is a medium job: the largest medium job is less than $p$.
* (c8) If $op = 0$, one row: the large jobs total at least $h$. If $op = 1$, two rows: first, the medium jobs total at least $p$; second, all big jobs except the largest medium job total at least $h$.

**In the proof tree for a class of $c$** the rows are first all rows of the box and then the rows (c1) to (c8) for $c$, its class and $f$. This holds for both kinds.

### 6.3 Proof trees

A tree is written from the root, with one line for each node. Each node stands before its subtrees. At each node we have a list of rows. At the root it is the list of 6.2. A node may add rows at the end of the list for its subtrees. The tree shows that the rows at the root contradict each other.

A *move* is written as a word of digits, one for each part. The parts are, in this order: $H$, $p$, the parts of $Q$, the parts of $c$ (if there is a $c$), and the job of size 1 on $T$. The digit says where the part goes: 0 for $P$, 1 for $Q$, 2 for $c$. The column $T$ has the digit 3 if there is a $c$ and the digit 2 if not. The new loads are compared with the old loads in the order of the digits. If a new load is the same linear form as an old load that was not used yet, both are removed. What remains are the changed new loads and the changed old loads, both in the order of the digits.

**`X list`** is a leaf. The sum of the rows in the list, multiplied by their multipliers, is a contradiction.

**`D move flag`** is (E1). Exactly two loads must change. Let $o_1, o_2$ be the old and $n_1, n_2$ the new ones. Put $\delta = o_1 - n_1$ and $E = o_1 - o_2$. If the flag is 1, both are replaced by their negatives. Two subtrees follow. In the first one the rows $-\delta \ge 0$ and $E - \delta \ge 0$ are added, in this order. In the second one the rows $\delta \ge 0$ and $\delta - E \ge 0$ are added. So the flag only exchanges the two cases.

**`C move ...`** is (E2). After the move there is a group `lo hi list list` for each changed new load. The numbers `lo` and `hi` are in units of $2^{-34}$. The first list proves that the load is at least `lo`, and the second one that it is at most `hi`. Then there is one number `v` for each changed old load, also in units of $2^{-34}$. One subtree follows. In it the inequality of (E2) is added as one row.

**`S a0 a1 ... an v`** is a case distinction. Here $n$ is the number of variables. Put $g = a_0 x_0 + \dots + a_{n-1} x_{n-1} + a_n - 2^{-34} v$. Two subtrees follow. In the first one the row $g \ge 0$ is added, in the second one the row $-g \ge 0$.

**`E e`** (kind 1) or **`E r e`** (kind 5) is the use of an earlier box. It is allowed only in the trees for a class of $c$.

*Which box.* Consider all earlier boxes of type L whose family has the same number of large jobs as the class of $c$, the same number of medium jobs and the same $op$, and which match $r$ as follows. In kind 1 the third number of the family is $r$. In kind 5 the list $S$ of the family is empty and its $ns$ is $r$, where $r \le 3$. So families with $ns = 4$ are never used. These boxes are counted from 0 in the order of the file. The box $G$ is number $e$ in this list. Let $R$ be the number of parts of $c$ of size at most $D$. These are the jobs of its list $S$, its bundles and its rest.

* In kind 1, the class of $c$ must have $op = 1$, and $r$ is 1 if $R \ge 1$ and 0 if $R = 0$.
* In kind 5, $r$ is given. Either $r = 1$ and $R \ge 1$, or $r = R \le 3$ and $ns \le 3$.

*Which coordinates.* The coordinates of $G$ are compared with $x_0$, $x_1$, the big jobs of $c$, and the parts of $c$ of size at most $D$. If $r = 1$, these last parts are taken together as one block. Otherwise each of them is one block, in their order.

*The effective interval.* For $x_0$, $x_1$ and for the blocks it is the interval of the box $G$. For a big job it is the intersection of the interval of $G$ with the level of $F_0$ that the family of $G$ assumes, with the exact open and closed ends. In kind 1 the rows of a box contain no levels of $F_0$, so there it is the interval of the box.

*The faces.* For each coordinate of $G$, in this order, there is an upper face and then a lower face. The upper face is the condition that the coordinate lies above the effective interval. The lower face is the condition that it lies below. Let $u$ be the upper and $w$ the lower end of the effective interval.

* The upper face is $x > u$ if $u$ belongs to the interval, and $x \ge u$ if not.
* The lower face is $x < w$ if $w$ belongs to the interval, and $x \le w$ if not.
* If $r \ge 2$, there is one more face at the end: the last two blocks together are at most the first cut of $F_0$.

*The subtrees.* For each face, in this order, there is one subtree, unless the face is omitted by the rule below. In the subtree the condition of the face is added as a row. For all later faces of this node the opposite condition is added as a row instead. An omitted face adds no row. No subtree is written for the case that no face occurs. In this case $c$ fits into $G$, which is impossible.

**The rule for omitted faces.** A face is omitted exactly if it is impossible by one of the following simple reasons. Let $lo_j, hi_j$ be the ends of the *present* box, that is, the box whose tree we are in. Define bounds $p_{lo} < p \le p_{hi}$ and $D_{lo} < D \le D_{hi}$ on the present box as follows.

* Kind 1: $p_{lo} = \max(p_0, lo_0)$, $p_{hi} = \min(p_1, hi_0)$, $D_{lo} = \max(D_0, lo_1)$, $D_{hi} = \min(D_1, hi_1)$.
* Kind 5: $p_{lo} = \max(p_0, lo_0 + lo_1)$, $p_{hi} = \min(p_1, hi_0 + hi_1)$ and $D_{lo} = \max(D_0, lo_0)$. Further, $D_{hi}$ is the smallest of $D_1$, $hi_0$, and $p_{hi}/2$ rounded up to a multiple of $1/N$.

For a big job of $c$ let $a$ be the smallest value of the left end of its level of $f$ and $b$ the largest value of the right end, over the four corners of the present box in the coordinates $x_0, x_1$. For level $-1$ put $a = 0$, and let $b$ be the largest value of the first cut.

* For $x_0$ and $x_1$ the upper face is omitted if $hi_j \le u$, and the lower face is omitted if $lo_j \ge w$.
* For a big job the upper face is omitted in three cases. (i) $b < u$. (ii) $b = u$, and $u$ belongs to the effective interval or the right end does not belong to the level of $f$. (iii) The job is medium and $p_{hi} \le u$.
* For a big job the lower face is omitted in four cases. (i) $D_{lo} \ge w$. (ii) The job is large and $p_{lo} \ge w$. (iii) $a > w$. (iv) $a = w$, and $w$ belongs to the effective interval or the left end of the level of $f$ is open.
* For a block the upper face is never omitted. The lower face is omitted if $w = 0$.
* The last face for $r \ge 2$ is never omitted.

In each case the face cannot occur. For example, a big job is larger than $D > D_{lo}$, and a medium job is less than $p \le p_{hi}$.

### 6.4 An example

The file `c1_0.txt.xz` begins with

```
HEAD 1 0 204544 327680 327680 389376
BOX E 0 2 0 327680 389376 204544 327680 204544 389376 204544 327680
X 4 7 232354146751 1 232354146751 2 232354146751 15 232354146751
```

The box belongs to the family with two medium jobs $b_1 \ge b_2$ and no other jobs. Its coordinates are $p, D, b_1, b_2$. The rows 0 to 7 are (a1). The rows 8 to 15 are (a2), (a3), (a5), (a6), (a7), (a8), (a9), (a10), one row each. The tree is a single leaf. It adds four rows with equal multipliers:

* row 7: $b_2 \le 327680/N = 1/3$;
* row 1: $p \le 389376/N$;
* row 2: $D > 204544/N$;
* row 15: $b_2 \ge h = 1 - p + D$.

Together they give $1 \le b_2 + p - D < (327680 + 389376 - 204544)/N = 512512/N$, which is false.

## 7. What the program checks, and why this is enough

The program is [`big-jobs/check_big_jobs.py`](big-jobs/check_big_jobs.py). It uses only integers. It makes all rows itself from 6.2. If only some files are given, it also lists the parts that were not checked.

**The header.** The program checks $D_0 > 0$ and $p_0 \ge 1/3$. In kind 1 it checks $p_1 \le 2/5$, $D_1 \ge 1 - 2p_0$ and $p_1 - D_0 \le 1/3$. In kind 5 it checks $p_0 \ge 2/5$, $D_1 \ge p_1/2$ and that the peak has two jobs. So (a3) and (b4) are correct by (5).

**Multiplier lists.** All variables are positive and less than 2. Indeed $p$, $D$ and $\lambda$ are less than 2, the other variables are sizes of sets of jobs of one column, and all loads are at most $1 + D < 2$. Let a list have the rows $R_i$ and the multipliers $y_i \ge 0$.

* *A leaf `X`.* The program forms $R = \sum y_i R_i$. The rows say $R \ge 0$. The program accepts in two cases. In the first case the constant of $R$ plus twice the sum of its positive coefficients is negative. Then $R < 0$ for all possible values of the variables, a contradiction. In the second case no coefficient of $R$ is positive, the constant is not positive either, and in addition one of these numbers is negative or a strict row occurs with a positive multiplier. Then $R \le 0$. If a coefficient or the constant is negative, we even have $R < 0$. If a strict row occurs, the rows say $R > 0$. Both are contradictions.
* *A bound for a linear form* $g$. The program forms $g + 2^{-40} \sum y_i R_i$. This is at least $g$. So the constant of this form plus twice the sum of its positive coefficients is an upper bound for $g$. For a lower bound it does the same with $-g$.

**Step functions.** For every line `F` and for `ROOT` the program checks the conditions of 5.1. It checks the order of the ends at the four corners of the box in the coordinates $x_0, x_1$. All ends are linear in $x_0, x_1$, so the order then holds in the whole box. It also checks that every closed left end is above $1/2$ at the corners. For the weight of bins it computes, at each corner, the smallest sum of left ends of a collection of levels with total weight at least $K + 1$. Repetitions are allowed. This sum must be at least 1.

*Why this is enough.* Take a set of jobs of weight at least $K + 1$. The sum of the left ends of their levels is linear in $x_0, x_1$. It is at least 1 at the corners, so it is at least 1 in the whole box. Every weight is at most $K$, so at least two jobs have positive weight. If one of them has a level with an open left end, the total size is more than the sum of the left ends, so it is above 1. Otherwise all of them are in levels with closed left ends. These ends are above $1/2$, so the total is again above 1.

**The weight of $P$ and $Q$.** In kind 5 each line `W` is a bound as above. If the left end is open, the program requires in addition that the bound is strict. The weights do not decrease from level to level. So a job that is at least the left end of level $i$ (more, if it is open) has weight at least $u_i$. In kind 1 the lines after `T` give bounds for all coordinates and for $h$. For each of the jobs $p$ and $b_1, b_2, \dots$ the program takes the smallest weight of a level that is compatible with the lower bound and with the lower end of the interval of the box. If the peak has two jobs, it does the same with $h$ and its lower bound. If the peak has three jobs, $H$ consists of two jobs that are at least $p$ and have sum $h$. Then the program takes the smallest sum of weights of two levels that are compatible with this and with the bounds for $p$ and $h$. In all cases the sum of all these weights must be more than $2K$.

**All classes of $c$.** The program makes its own list of all classes of weight less than $K$. It goes through all lists $B$ (not empty) and $S$ of levels in decreasing order, all $m_1$, both values of $op$, and $ns = 0, \dots, 4$. It uses the bounds $p_{lo}, p_{hi}, D_{lo}, D_{hi}$ of 6.3 and the smallest left ends and largest right ends over the corners. It leaves out a class only if one of these holds:

* $op = 0$ and there is no large job, or $op = 1$ and there are fewer than two medium jobs;
* a big job has a level with right end at most $D_{lo}$, or a large job has a level with right end at most $p_{lo}$, or a medium job has a level with left end at least $p_{hi}$;
* a job of $S$ has a level with left end above $D_{hi}$, or with an open left end equal to $D_{hi}$;
* the sum of the smallest possible sizes of the jobs in $B$ and $S$ is above $1 + D_{hi}$, or equal to it although not all these sizes can be attained. Here the smallest possible size of a big job is the larger one of its left end and $D_{lo}$. It can be attained only if it is a closed left end larger than $D_{lo}$. The smallest possible size of a job of $S$ is its left end. It can be attained only if it is closed.

No column has such a class. For every class that is not left out, the file must contain a line `K` with an accepted tree.

**Trees.** The program follows each tree as described in 6.3. It computes the loads and the changed loads itself. For a node `E` it takes only boxes that stand earlier in the file. It computes the effective intervals with their open and closed ends, and it applies the rule for omitted faces itself. So it knows which subtrees must follow.

*Why a node `E` is correct.* Suppose that no face occurs. We check that all rows of $G$ hold for $c$.

* The coordinates of $c$ lie in the intervals of $G$, and its big jobs lie in the levels that the family of $G$ assumes. So (a1), (b1) and the levels in (c1) hold.
* The rows (a2) to (a4) and (b2) to (b4) are about $p$ and $D$ only. They hold for the instance.
* The class of $c$ has the same number of large jobs, the same number of medium jobs and the same $op$ as the family. So (a5) to (a10), the other parts of (c1), and (c6) to (c8) hold.
* The list $S$ of the family is empty. So (c2) contains nothing.
* The blocks are not empty. This is (c3).
* The blocks are in decreasing order. Indeed the jobs of the list $S$ of $c$ are at least the first cut of $f$, and the bundles of $c$ are at most the first cut of $f$. The first block is at most the first cut of $F_0$, because the root box has this bound. So (c4) holds.
* Row (c5) is the opposite of the last face.

So $c$ fits into $G$.

**Families and root boxes in kind 1.** The families are those of 5.5. The root box has the following intervals, all open on the left and closed on the right.

* $p$: from $p_0$ to $p_1$. $D$: from $D_0$ to $D_1$.
* A large job: from $p_0$ to $2/3$.
* A medium job: from $D_0$ to $1/3$. If $m_1 = 0$, the interval of the first medium job goes from $D_0$ to $p_1$.
* The part with the jobs of size at most $D$: from 0 to $p_1$. This is correct by Lemma 3 (a).

**Families and root boxes in kind 5.** The program first checks the weight of the peak. We have $p > p_0$, $h \ge p$ and $h = 1 - \lambda > 1 - (p_1 - D_0)$. The smallest weights of $p$ and $h$ that are compatible with these bounds must have a sum above $K_0$. The root intervals of $D$ and $\lambda$ are

$$D_0 < D \le \min \left( D_1,\ \frac{p_1}{2} \right) \qquad \text{and} \qquad \frac{p_0}{2} < \lambda \le p_1 - D_0 ,$$

where $p_1/2$ is rounded up and $p_0/2$ is rounded down to a multiple of $1/N$. They are correct because $D \le p/2$, $\lambda = p - D \ge p/2 > p_0/2$ and $\lambda = p - D < p_1 - D_0$. The bounds $p_{lo}, p_{hi}, D_{hi}$ of 6.3 are computed from these two intervals. The families are all classes for $F_0$ and $K_0$ in the list described above. For a level $i$ of $F_0$ let $a_i$ and $b_i$ be its ends. The intervals of the parts are as follows.

* A large job at level $i$: from the larger one of $a_i$ and $p_{lo}$ to $b_i$.
* A medium job at level $i$: from the larger one of $a_i$ and $D_0$ to the smaller one of $b_i$ and $p_{hi}$.
* A job of $S$ at level $i$: from $a_i$ to the smaller one of $b_i$ and $D_{hi}$.
* If the left end of level $i$ is closed, $a_i$ is replaced here by $a_i - 1/N$, so that the size $a_i$ is not lost. For level $-1$ the lower end $a_i$ is 0, and $b_i$ is the first cut.
* A bundle: from 0 to the first cut. The rest: from 0 to $p_1$. This is again correct by Lemma 3 (a).

If one of these intervals is empty, no column has this family.

**Covering.** For every family the program checks that its boxes lie in the root box, that no two of them overlap, and that the sum of their volumes is the volume of the root box. All intervals are open on the left and closed on the right. So every point of the root box lies in exactly one of the boxes.

**Claim.** Suppose the program accepts a certificate. Then there is no instance with $C = 1$ and no least-squares schedule with a peak $P$ that has the given number of jobs, a smallest job $p$ with $p_0 < p \le p_1$, and load $1 + D$ with $D > D_0$.

*Proof.* Suppose there is one. By 5.4 and 5.5 some ordinary column $Q$ has $F_0$-weight less than $K_0$. We divide it into parts as in 5.2 (in kind 1 as in 5.5). Then it belongs to one of the families, and its coordinates lie in the root box. So they lie in one of the boxes, and $Q$ fits into this box. By the checks above every box is of type E or L in the sense of 5.4. So Lemma 4 says that $Q$ fits into no box. This is a contradiction. ∎

## 8. Proof of Theorems B2, B3 and B4

If $X = 1$, there is nothing to prove. Let $X = 1 + D$ with $D > 0$. Recall $N = 983040$. We have

$$\frac{204544}{N} = \frac{799}{3840}, \qquad \frac{204800}{N} = \frac{5}{24}, \qquad \frac{209664}{N} = \frac{273}{1280} .$$

**Theorem B2.** Let $1/3 < p < 5/12$. By (6) the peak has two or three jobs.

* If $p \le 389376/N$, the files `c1_0.txt.xz` and `c1_1.txt.xz` show $D \le 204544/N$.
* If $389376/N < p \le 2/5$, then $D \le 1 - 2p < 204288/N$ by Theorem B1.
* If $2/5 < p \le 409088/N$, then $D \le p/2 \le 204544/N$ by Theorem B1.
* If $409088/N < p < 5/12$, then $D \le p/2 < 5/24$ by Theorem B1.

In the first three cases $X \le 1 + 799/3840 = 4639/3840$. This is less than $29/24 = 4640/3840$. In the last case $X < 29/24$. As $409088/N = 799/1920$, this proves the theorem. ∎

**Theorem B3.** We have $775/1536 = 496000/N$ and $3325/6144 = 532000/N$. So $p > 2/5$, and the peak has two jobs by (6). The file `c4_496000.txt.xz` covers $496000/N < p \le 512000/N$, and the file `c4_512000.txt.xz` covers $512000/N < p \le 532000/N$. Both show $D \le 204544/N$. ∎

**Theorem B4.** We have $799/1920 = 409088/N$ and $1375/3072 = 440000/N$. Again $p > 2/5$, and the peak has two jobs. The file `c4_409088.txt.xz` shows $D \le 209664/N$. So $X \le 1 + 273/1280 = 1553/1280$. ∎

## 9. Running the program

Download the five files from [release v1.2](https://github.com/snaildev99/least-squares-schedules/releases/tag/v1.2) into the folder [`big-jobs`](big-jobs). Then run in the folder `big-jobs`:

```
python -I check_big_jobs.py
```

It needs Python 3.8 or later and only the standard library. It reads the compressed files directly. It uses all processors. The option `-j 4` limits it to 4 processes. File names can be given as arguments to check only some of the files. For each file the program prints `ACCEPTED` and the statement that it proves. The last line should be `All five certificates accepted.` With 8 processes on a desktop computer this took about 20 seconds.

## 10. What was checked, and how

**The certificates.** The program in the folder `big-jobs` accepts all five files. A second program, written separately in C++ by an AI referee, also accepts them, and it finds the same numbers of families and classes. It is not included here. The search programs that made the certificates used floating-point numbers. The proof does not depend on them.

**Open and closed ends.** The first function $F_0$ has closed ends at $2/3$ and $5/6$. The program uses the exact ends when it uses an earlier box. This matters for 834 faces, all in the two files for Theorem B3.

**Damaged certificates.** We changed or removed single parts of the files at random: classes, boxes, multipliers, rows, weights, cuts, closed ends, moves, bounds and the order of the boxes. The program rejected 735 of 758 damaged copies. In each of these tests it checked the covering and the damaged box. After a change of the order it checked the whole file. The C++ program also accepted the other 23 copies. This is possible because some changes do no harm, for example if a multiplier is not needed or a cut has some room. We also ran the program on nine damaged complete files, for example with a wider range for $p$, a smaller $D_0$, a missing box, a missing class or one changed bit. All nine were rejected.

**The written proofs.** AI referees re-derived Theorem B1, Lemmas 2 and 3, the use of the first functions and the order of elimination from the working notes on which this text is based. They also tested Lemma 3 on random configurations of three machines and found no violation. No human expert has checked any of this.

## 11. Credits

* Akaki Mamageishvili and Paolo Penna found the family with ratio tending to $7/6$ and proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). It is not used here.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) shows that rearrangements of a bounded number of machines cannot give $7/6$ in general. The proofs in this note compare $x$ only with schedules that differ from it on at most four machines. One of the four can be the extra machine of Lemma 2.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
