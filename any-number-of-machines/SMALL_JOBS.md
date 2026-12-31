# Least-squares schedules on any number of machines, part two: small jobs next to jobs of about 1/3

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. Nothing in this note is formally proved in Lean.

**The 7/6 question is still open.** This note proves bounds of about $6/5$ for some classes of instances, for every number of machines. It does not prove $7/6$ for any new class, and it gives no new bound for all instances.

This is a continuation of [PROOF.md](PROOF.md), which we call *the first note*. The question, its history and the definitions are explained there. We repeat only what is needed to read the statements. Theorem numbers and equation numbers continue those of the first note. So Theorems A, 1, 2 and Q, Lemma K and the facts (1) and (2) are in the first note, and Theorems 3, 4 and 5 are new.

## 1. The question and the main result

Put finitely many jobs on $m$ identical machines. The load of a machine is the total size of its jobs, and the makespan is the largest load. A *least-squares schedule* is a schedule whose sum of squared loads is as small as possible. How much larger than the best possible makespan $C$ can its makespan $X$ be? The conjecture is that $X \le 7C/6$ for every $m$.

**Theorem 3 (small jobs and jobs of at least a third).** If every job has size at most $2C/25$ or at least $C/3$, then for every $m$ every least-squares schedule has makespan

$$X < \tfrac{6}{5}\ C .$$

There is no restriction on the number of small jobs or on where they lie. An equivalent statement: if some least-squares schedule has $X \ge 6C/5$, then the instance has a job strictly between $2C/25$ and $C/3$.

**What is missing: jobs of medium size.** Theorem 3 says nothing about instances in which jobs of medium size, for example $0.15\ C$ or $0.2\ C$, are mixed with larger ones. Section 8 says more about this.

## 2. All results

### Definitions

These are the definitions of the first note. All job sizes are positive real numbers. We write a job and its size with the same letter. For a set $S$ of jobs, $\ell(S)$ is its total size.

* $m$ is the number of machines, and $C$ is the best makespan.
* $x$ is a least-squares schedule. If there are several, $x$ is any one of them.
* $X$ is the makespan of $x$.

Theorems 4 and 5 look at one machine of load $X$ in $x$ and at the smallest job $p$ *on this machine*. The instance may have many smaller jobs on other machines. If several machines have load $X$, we may take any of them.

### Statements

**Theorem 4 (a gap below the smallest job of the busiest machine).** Let $p$ be the smallest job on a machine of load $X$ in $x$. For every $m$:

* **(a)** If $\tfrac{29}{100} C \le p \le \tfrac{1}{3} C$ and no job has its size strictly between $\tfrac{2}{25} C$ and $p$, then $X < \tfrac{6}{5} C$.
* **(b)** If $\tfrac{7}{25} C \le p \le \tfrac{1}{3} C$ and no job has its size strictly between $\tfrac{1}{15} C$ and $p$, then $X < \tfrac{6}{5} C$.
* **(c)** If $\tfrac{27}{100} C \le p \le \tfrac{7}{25} C$ and no job has its size strictly between $\tfrac{9}{200} C$ and $p$, then $X < 1.2075\ C$.

There is no condition on jobs larger than $p$.

**Theorem 5 (little overload next to small jobs).** Let $p$ be the smallest job on a machine $P$ of load $X$ in $x$, let $\tfrac{7}{25} C \le p \le \tfrac{1}{3} C$, and let $\varepsilon \ge 0$. Suppose that every machine other than $P$ that contains a job smaller than $p$ has load at most $(1+\varepsilon) C$ in $x$. Then for every $m$

$$X \le (1.202 + \varepsilon)\ C .$$

Apart from the range of $p$, Theorem 5 has no condition on the job sizes. Its condition is about the schedule $x$. For example, if the other machines with jobs smaller than $p$ are not overloaded at all, then $X \le 1.202\ C$.

### Comparison with earlier bounds

**With Theorem Q of the first note.** Theorem Q assumes that no job is strictly between $\mu C$ and $tC$. For $t = 1/3$ this is the class of Theorem 3 with $\mu$ in place of $2/25$. There Theorem Q gives $X \le (7/6 + \tfrac{3}{2}(\mu + 7\mu^2))\ C$, but only for $\mu \le 1/42 = 0.0238\dots$, and at $\mu = 1/42$ its bound is $29/24$.

* Theorem 3 allows small jobs up to $\mu = 2/25 = 0.08$, more than three times as large.
* For $\mu = 1/50$ Theorem Q gives $1.2009$, and Theorem 3 gives $6/5$.
* For $\mu \le 1/52$ the bound of Theorem Q is below $6/5$. So there Theorem Q is better, and its bound tends to $7/6$ as $\mu$ tends to 0. Theorem 3 does not improve when the small jobs get smaller.
* Theorem Q also covers some values of $t$ below $1/3$, whatever the smallest job on the busiest machine is. Theorem 4 needs this job $p$ in a fixed range. In return it allows larger small jobs, and it only needs a gap that ends at $p$.

**With the bound 29/24.** An anonymous, computer-assisted preprint that is not peer reviewed ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)) gives $X \le \tfrac{29}{24} C$ for all instances and all $m$. We do not use it. We have $29/24 = 1.20833\dots$, so the numbers $1.2$ and $1.2075$ are smaller. But they hold only under the conditions of Theorems 3 and 4, while the bound $29/24$ is stated for all instances. Theorem 5 gives a number below $29/24$ only if $\varepsilon < 19/3000 = 0.00633\dots$.

**With Theorem 1 of the first note.** If $p$ is a smallest job of the whole instance, Theorem 1 gives $7C/6$ for $3C/10 \le p \le C/3$. The theorems here are for the case that smaller jobs exist elsewhere.

## 3. Facts used in all proofs

From now on $C = 1$. This is only a choice of the unit. We fix a schedule of all jobs with all loads at most 1 and call its machines *bins*. The machines of $x$ are called *columns*. We identify a bin or a column with the set of its jobs. Write $X = 1 + D$. In all proofs we suppose that $D$ is at least some positive number and derive a contradiction.

**Cost and level.** For a number $c$, the *cost at level* $c$ of a schedule is the sum of $(\text{load} - 1 - c)^2$ over all $m$ machines. The number of machines and the total size of the jobs do not change when we rearrange jobs. So a change of $c$ adds the same constant to the cost of every schedule. A least-squares schedule has the least cost at every level. We call load minus 1 the *deviation* of a column.

**The column** $P$. Let $P$ be a column of load $X = 1 + D$ with $D > 0$, let $p$ be its smallest job, and let $H$ be the set of its other jobs. $H$ is not empty, because no single job is larger than 1. Put

$$h = \ell(H) = 1 + D - p, \qquad \lambda = p - D, \qquad \text{so} \quad h = 1 - \lambda .$$

By fact (2) of the first note, removing a job from a column leaves less than 1. For the job $p$ of $P$ this says $h < 1$, so $\lambda > 0$ and $D < p$.

Let $T$ be a column other than $P$, with load $1 + e$, and let $S$ be a subset of $T$, possibly empty. Then

$$\ell(T) \ge h , \quad \text{that is,} \quad e \ge -\lambda ; \tag{22}$$

$$\text{if } \ell(S) < p , \text{ then } \ell(S) \le \ell(T) - h = \lambda + e ; \tag{23}$$

$$\text{if } \ell(S) < h , \text{ then } \ell(S) \le \ell(T) - p ; \tag{24}$$

$$\text{every job of } T \text{ is larger than } e . \tag{25}$$

*Proof.* Fact (1) of the first note says: if a part of one column is larger than a part of another column, then what is left of the second column is at least what is left of the first. For the parts $\lbrace p \rbrace$ of $P$ and $S$ of $T$ this is (23), and $S = \emptyset$ gives (22). For the parts $H$ and $S$ it is (24). Statement (25) is fact (2) of the first note for the column $T$. ∎

Letters other than $C, D, X, P, H, p, h, \lambda, m, \ell$ keep their meaning only within one section, unless we say otherwise.

## 4. Proof of Theorem 3

The proof uses Theorem 4(a) in one place, for $p = 1/3$. The proof of Theorem 4 in sections 5 and 6 does not use Theorem 3.

Let $\mu = 2/25$, let every job be at most $\mu$ or at least $1/3$, and suppose $D \ge 1/5$. In this section the jobs of size at least $1/3$ are called *cores* and the others *small*.

We have $p > D \ge 1/5 > \mu$, so $p \ge 1/3$. If $p = 1/3$, no job is strictly between $2/25$ and $p$, and Theorem 4(a) gives $X < 6/5$, a contradiction. So let $p > 1/3$. Then all jobs of $P$ are larger than $1/3$. As $H$ contains a job, and $p$ is the smallest job of $P$, we have $h \ge p$.

### 4.1 The cores of the other columns

**(26)** *Let* $T$ *be a column other than* $P$, *and let* $S$ *be a set of jobs of* $T$ *with* $\ell(S) < p$. *Then* $S$ *together with all small jobs of* $T$ *has total size less than* $p$.

*Proof.* Suppose not. Add the small jobs of $T$ that are not in $S$ one at a time. At some moment a small job $f$ raises the total from a number below $p$ to a number that is at least $p$. By (23) the total before was at most $\lambda + e = p - D + e$. So $f \ge D - e$. By (25) $e < f \le \mu$. So $f > D - \mu \ge 3/25 > \mu$, a contradiction. ∎

Three consequences for a column $T$ other than $P$:

* **(J1)** $T$ has a core. Otherwise (26) with $S = \emptyset$ gives $\ell(T) < p \le h$, against (22).
* **(J2)** If $T$ has exactly one core $b$, then $b \ge h$. Suppose $b < h$. By (24) $\ell(T) - b \ge p$. But $T$ without $b$ consists of small jobs, so (26) with $S = \emptyset$ gives $\ell(T) - b < p$.
* **(J3)** If $T$ has exactly two cores $b_1 \ge b_2$ and $b_1 < h$, then $b_2 \ge p$. Suppose $b_2 < p$. By (24) $\ell(T) - b_1 \ge p$. But (26) with $S = \lbrace b_2 \rbrace$ gives $\ell(T) - b_1 < p$.

### 4.2 The case $h > 2/3$

Give weight 1 to jobs above $2/3$, weight $1/2$ to jobs above $1/3$ and at most $2/3$, weight $1/3$ to jobs of size exactly $1/3$, and weight 0 to small jobs.

*Every bin has weight at most 1.* If it has a job above $2/3$, it has no other core. Otherwise it has at most three cores. If it has three, all of them are equal to $1/3$ and the weight is 1. Two cores weigh at most $1/2 + 1/2$, and one core weighs at most $1/2$.

So the total weight is at most $m$. The column $P$ has weight at least $3/2$: the job $p > 1/3$ weighs at least $1/2$. The set $H$ weighs at least 1, because it contains a job above $2/3$, or it has at least two jobs, all above $1/3$. So the other $m - 1$ columns have total weight at most $m - 3/2$, and one of them, $T$, has weight below 1.

By (J1) $T$ has a core. It has no job above $2/3$, and it has at most two cores, because three cores weigh at least 1. If it has one core $b$, then $b \le 2/3 < h$, against (J2). If it has two cores $b_1 \ge b_2$, then $b_2 = 1/3$, because two jobs above $1/3$ weigh at least 1. Also $b_1 \le 2/3 < h$. So (J3) gives $b_2 \ge p > 1/3$, a contradiction.

### 4.3 The case $h \le 2/3$: two special columns

Now $p = 1 + D - h \ge 1/3 + D \ge 8/15$. So $H$ is a single job: every job of $H$ is at least $p$, and two of them would have total size at least $16/15 > h$. We write $h$ for this job, too. As $h \ge p$ and $h + p = 1 + D$, we have

$$h \ge \tfrac{1+D}{2} \ge \tfrac{3}{5}, \qquad \tfrac{1}{3} \le 1 - h \le \tfrac{2}{5} < p \le h \le \tfrac{2}{3}, \qquad D \le \tfrac{1}{3} .$$

**The first column.** Give weight 1 to jobs of size at least $h$, weight $1/2$ to jobs above $1-h$ and below $h$, and weight 0 to all other jobs. A job of size at least $h$ excludes another job above $1-h$, and a bin has at most two jobs above $1 - h$, because $1 - h \ge 1/3$. So every bin has weight at most 1. The column $P$ has weight at least $3/2$, because $p > 1-h$. So some other column $T_1$ has weight below 1. It has no job of size at least $h$ and at most one job above $1-h$.

* $T_1$ has at least three cores. By (J1) and (J2) it has at least two. If it had exactly two, both would be at least $p > 1 - h$ by (J3), a contradiction.
* $T_1$ has at most three cores. Suppose it has at least four, and let $b$ be one of them. Then $\ell(T_1) - b \ge 3 \cdot \tfrac{1}{3} = 1$. But by (25) $\ell(T_1) - b < 1$.
* $T_1$ has no small job $f$. Otherwise $\ell(T_1) - f \ge 3 \cdot \tfrac{1}{3} = 1$, against (25) again.

So $T_1 = \lbrace b, b', b'' \rbrace$ with $\tfrac{1}{3} \le b \le b' \le b''$, and $b' \le 1 - h$, and $b'' < h$. Its load is $1 + e$ with $e = b + b' + b'' - 1 \ge 0$.

**The second column.** Give weight $1/3$ to cores of size at most $1-h$, weight $1/2$ to jobs above $1-h$ and below $h$, weight $2/3$ to jobs from $h$ to $2/3$, weight 1 to jobs above $2/3$, and weight 0 to small jobs.

*Every bin has weight at most 1.* If it has three cores, all are equal to $1/3$ and weigh $1/3$ each. If it has two cores, none is above $2/3$. If one of them is at least $h$, the other is at most $1-h$ and the weight is $2/3 + 1/3$. Otherwise it is at most $1/2 + 1/2$. One core weighs at most 1.

The column $P$ has weight at least $2/3 + 1/2 > 1$. So some other column $T_2$ has weight below 1. It has at most two cores, because three cores weigh at least 1. It does not have exactly two cores $b_1 \ge b_2$: if $b_1 \ge h$, the weight would be at least $2/3 + 1/3$. If $b_1 < h$, then (J3) gives $b_2 \ge p > 1-h$, and the weight would be at least $1/2 + 1/2$. So by (J1) and (J2) $T_2$ has exactly one core $g$, and $g \ge h$. As the weight is below 1,

$$h \le g \le \tfrac{2}{3} .$$

Let $R$ be the set of small jobs of $T_2$. It may be empty. Let $1 + e_2$ be the load of $T_2$. Then $e_2 < \mu$. This follows from (25) if $R$ is not empty, and otherwise $e_2 = g - 1 < 0$.

$T_1$ has three cores and $T_2$ has one, so $T_1$ and $T_2$ are different columns.

### 4.4 The case $h \le 2/3$: the exchange

Replace the three columns $P = \lbrace h, p \rbrace$, $T_1$ and $T_2$ by columns with the cores

$$\lbrace h, b \rbrace, \qquad \lbrace p, b'' \rbrace, \qquad \lbrace g, b' \rbrace .$$

Then put the jobs of $R$ one after the other on a column that has the least load among these three at that moment. We show that the cost at level 0 drops. This contradicts the choice of $x$. Put

$$d_1 = h + b - 1, \qquad t = p + b'' - 1, \qquad d_3 = g + b' - 1, \qquad \eta = h - b'' > 0, \qquad q = e + \eta .$$

The numbers $d_1$, $t$ and $d_3$ are the deviations of the three columns before the jobs of $R$ are added. We use the following.

* $-\tfrac{1}{15} \le d_1 \le 0$, because $h \ge \tfrac{3}{5}$ and $\tfrac{1}{3} \le b \le 1-h$.
* $-\tfrac{1}{15} \le d_3 \le \tfrac{1}{15}$, because $g \ge \tfrac{3}{5}$ and $b' \ge \tfrac{1}{3}$, and $g + b' \le \tfrac{2}{3} + \tfrac{2}{5}$.
* $t = D - \eta$, because $p + h = 1 + D$. Also $t \ge \tfrac{8}{15} + \tfrac{1}{3} - 1 = -\tfrac{2}{15}$.
* $q = b + b' + h - 1$. As $b$ and $b'$ are between $\tfrac{1}{3}$ and $1 - h$, this gives $h - \tfrac{1}{3} \le q \le 1 - h$. So $q \ge \tfrac{1}{6} + \tfrac{D}{2}$ and $\tfrac{4}{15} \le q \le \tfrac{2}{5}$.
* $e \ge 2q - \tfrac{2}{3}$. Indeed $e \ge b + 2b' - 1$, and $b + 2b' - 1 - (2q - h) = 1 - b - h \ge 0$. So $e \ge 2q - h \ge 2q - \tfrac{2}{3}$.

Let $\delta$ be the least deviation of the three columns at the end. A column that received a job of $R$ had the least deviation just before its last job. The least deviation never drops. So a column that received a job has final deviation at most $\delta + \mu$. In other words, *a column with final deviation above* $\delta + \mu$ *received no job*.

The old cost of the three columns is $D^2 + e^2 + e_2^2$. The three final deviations add up to $D + e + e_2$. We also use this: if $n$ numbers lie in an interval of length $\mu$, the sum of their squared distances from their mean is at most the sum of their squared distances from the middle of the interval, so it is at most $n\mu^2/4$.

**Sub-case 1: all three final deviations are at most** $\delta + \mu$. The new cost is at most $(D + e + e_2)^2/3 + 3\mu^2/4$. We have

$$\tfrac{1}{3}(D+e+e_2)^2 - (D^2 + e^2 + e_2^2) = -\tfrac{1}{3}\left((D-e)^2 + (e-e_2)^2 + (D-e_2)^2\right) \le -\tfrac{1}{2}(D-e_2)^2 ,$$

because $(D-e)^2 + (e-e_2)^2 \ge \tfrac{1}{2}(D-e_2)^2$. As $D - e_2 > \tfrac{1}{5} - \tfrac{2}{25} = \tfrac{3}{25}$, the cost changes by less than $-0.0072 + 0.0048 < 0$.

**Sub-case 2: the column with** $p$ **and** $b''$ **ends above** $\delta + \mu$, **and the other two do not.** Then this column received no job, and its final deviation is $t = D - \eta$. The other two final deviations add up to $D + e + e_2 - t = q + e_2$. Both are at most $\delta + \mu < t$, and they lie in an interval of length $\mu$. So the cost changes by at most

$$t^2 - D^2 + \tfrac{1}{2}(q+e_2)^2 + \tfrac{1}{2}\mu^2 - e^2 - e_2^2 = -\eta\left(2D - \tfrac{\eta}{2} - q - e_2\right) - \tfrac{1}{2}(e-e_2)^2 + \tfrac{1}{2}\mu^2 .$$

To check this equation, insert $q = e + \eta$ on the left. Then

$$\tfrac{1}{2}(e+e_2+\eta)^2 - e^2 - e_2^2 = -\tfrac{1}{2}(e-e_2)^2 + \eta(e+e_2) + \tfrac{1}{2}\eta^2 , \qquad t^2 - D^2 = -2D\eta + \eta^2 ,$$

and $\eta(e+e_2) + \tfrac{3}{2}\eta^2 - 2D\eta = -\eta(2D - \tfrac{\eta}{2} - q - e_2)$, because $e = q - \eta$.

The mean $(q+e_2)/2$ of the other two is below $t = D - \eta$. This has two consequences. First, $2D - q - e_2 > 2\eta$, so the first term on the right is negative. Second, $\eta < D - (q+e_2)/2$, so

$$e - e_2 = q - \eta - e_2 > \tfrac{3}{2} q - D - \tfrac{1}{2} e_2 > \tfrac{3}{2}\left(\tfrac{1}{6} + \tfrac{D}{2}\right) - D - \tfrac{1}{25} = \tfrac{1}{4} - \tfrac{D}{4} - \tfrac{1}{25} > 0.126 ,$$

where the last step uses $D \le 1/3$. So the cost changes by less than $-\tfrac{1}{2}(0.126)^2 + \tfrac{1}{2}\mu^2 < -0.0079 + 0.0032 < 0$.

**Sub-case 3: the column with** $g$ **and** $b'$ **ends above** $\delta + \mu$. Then it received no job, and its deviation is $d_3 \le \tfrac{1}{15}$. So $\delta + \mu < \tfrac{1}{15}$. The column with $h$ and $b$ ends with deviation $d_1$, or it received a job and ends between $d_1$ and $\delta + \mu$. So both these columns end with deviations between $-\tfrac{1}{15}$ and $\tfrac{1}{15}$. The column with $p$ and $b''$ ends at $t$, or it received a job and ends between $t \ge -\tfrac{2}{15}$ and $\tfrac{1}{15}$.

If its final deviation is at most $\tfrac{2}{15}$, the new cost is at most $\tfrac{1+1+4}{225} = \tfrac{6}{225} < \tfrac{1}{25} \le D^2$, and the cost drops.

Otherwise it received no job, and its final deviation is $t = D - \eta > \tfrac{2}{15}$. The old cost minus the new cost is at least

$$D^2 - t^2 + e^2 - \tfrac{2}{225} = q(2D - q) + 2e(q - D) - \tfrac{2}{225} . \tag{27}$$

Here we inserted $\eta = q - e$. For fixed $q$ and $e$ the right side has derivative $2q - 2e = 2\eta > 0$ in $D$. So it is at least its value at $D = \tfrac{1}{5}$, which is $q(\tfrac{2}{5} - q) + 2e(q - \tfrac{1}{5}) - \tfrac{2}{225}$. We know $\tfrac{4}{15} \le q \le \tfrac{2}{5}$ for every $D \ge \tfrac{1}{5}$, so a larger $D$ does not lead outside this range of $q$. The factor $q - \tfrac{1}{5}$ is positive.

* If $q \le \tfrac{1}{3}$, we use $e \ge 0$. The function $q(\tfrac{2}{5} - q)$ is concave. At $q = \tfrac{4}{15}$ it is $\tfrac{8}{225}$, and at $q = \tfrac{1}{3}$ it is $\tfrac{5}{225}$. So (27) is at least $\tfrac{3}{225}$.
* If $q \ge \tfrac{1}{3}$, we use $e \ge 2q - \tfrac{2}{3}$. Then (27) is at least $3q^2 - \tfrac{26}{15} q + \tfrac{4}{15} - \tfrac{2}{225}$. This increases for $q \ge \tfrac{1}{3}$, and at $q = \tfrac{1}{3}$ it is $\tfrac{3}{225}$.

So the cost drops.

**Sub-case 4: the column with** $h$ **and** $b$ **ends above** $\delta + \mu$. Then it received no job, and its deviation is $d_1 \le 0$. So $\delta < -\mu = -\tfrac{2}{25}$. This column and the column with $g$ and $b'$ end at $d_1$ or higher and at $d_3$ or higher. So both end at $-\tfrac{1}{15}$ or higher, and $-\tfrac{1}{15} > -\tfrac{2}{25}$. Hence the least deviation $\delta$ belongs to the column with $p$ and $b''$, and it is at least $t \ge -\tfrac{2}{15}$. The column with $g$ and $b'$ ends at $d_3 \le \tfrac{1}{15}$, or it received a job and ends at $\delta + \mu < 0$ or lower. So no column ends above $\tfrac{1}{15}$. The new cost is at most $\tfrac{1+1+4}{225} = \tfrac{6}{225} < \tfrac{1}{25} \le D^2$, and the cost drops.

At least one of the four sub-cases always holds. So $x$ was not a least-squares schedule, a contradiction. This proves Theorem 3. ∎

## 5. The chain

This section prepares the proofs of Theorems 4 and 5. It extends the idea of the proof of Lemma K of the first note to columns that contain small jobs.

In sections 5, 6 and 7 let $1/4 < p \le 1/3$ and $D > 0$. The jobs of size at least $p$ are called *cores*, and the jobs smaller than $p$ are called *small*. All jobs of $P$ are cores.

We look at the schedule $x$ without the job $p$. Its $m$ columns are $H$ and the columns of $x$ other than $P$. For such a column $T$ let

* $1 + e_T$ be its load,
* $V_T$ be the total size of its small jobs,
* $\alpha_T$ be 1 minus the total size of its cores.

So $V_T = \alpha_T + e_T$. For the column $H$ we have $e_H = -\lambda$, $V_H = 0$ and $\alpha_H = \lambda$. We leave out the index when it is clear.

**Lemma C (chain).** Suppose that the following condition holds:

**(28)** *In every column of* $x$ *other than* $P$ *that has at most two cores, all smaller than* $h$, *the small jobs have total size less than* $p$.

Then $x$ without $p$ has a column $T_0$ with exactly two cores $a_1 \ge a_2$, both at most $1/2$. For $i = 1$ and for $i = 2$ there is a finite list of columns, called the *rows* of *branch* $i$, with the following properties. Let $N \ge 0$ be the number of rows of the branch, and let $u_0 = a_i$.

* Row $j$ has exactly two cores $u_j$ and $v_j$, for $1 \le j \le N$.
* $u_0 > u_1 > \dots > u_N$, and $u_N \le 1 - 2p$. If $N \ge 1$, then $u_{N-1} > 1 - 2p$.
* $v_j \le 1 - u_{j-1}$ for $1 \le j \le N$.
* The column $T_0$ and the rows of both branches are all different.
* The *step* $s_j = u_{j-1} - u_j$ of row $j$ satisfies $0 < s_j \le \alpha_j \le \lambda$, where $\alpha_j$ belongs to row $j$. The column $T_0$ has $0 \le \alpha \le \lambda$. All these columns have $V \le \lambda + e$.

The column $H$ may be $T_0$, or it may be a row, or neither.

*Proof.* **Core loads.** Let $T$ be a column of $x$ without $p$ that has at most two cores, all smaller than $h$. We claim that $V_T \le \lambda + e_T$, that $\alpha_T \le \lambda$, and that the cores of $T$ have total size at least $h$. For $T \ne H$ the first claim is (28) with (23). For $T = H$ both sides are 0. The second claim follows from $\alpha_T = V_T - e_T$, and the third is the same as the second, because $h = 1 - \lambda$. Note that $h = 1 + D - p > 1 - p$.

**Weights.** Let $1 - 2p < \theta \le 1/2$. As $p \le 1/3$, we have $p \le 1-2p < \theta$. Small jobs have weight 0. A core of size $a$ has weight

* $1/3$ if $a < \theta$;
* $1/2$ if $\theta \le a \le 1 - \theta$;
* $2/3$ if $1 - \theta < a \le 1 - p$;
* $1$ if $a > 1 - p$.

*Every bin has weight at most 1.* It has at most three cores, because $4p > 1$. If it has three, each is at most $1 - 2p < \theta$, and the weight is 1. If it has two, none is above $1-p$. If one of them is above $1 - \theta$, the other is below $\theta$, and the weight is $2/3 + 1/3$. Otherwise the weight is at most $1/2 + 1/2$. One core weighs at most 1.

So all jobs together weigh at most $m$. The job $p$ weighs $1/3$. So the $m$ columns of $x$ without $p$ have total weight at most $m - 1/3$. Call 1 minus the weight of a column its *deficit*, and call a column *deficient* if its deficit is positive. The deficits add up to at least $1/3$.

*A deficient column has exactly two cores, both smaller than* $h$. *One of them is below* $\theta$, *and the other is at most* $1 - \theta$. *The deficit is* $1/3$ *if both are below* $\theta$, *and* $1/6$ *otherwise.* Indeed, three cores weigh at least 1, and a core of size at least $h > 1-p$ weighs 1. So a deficient column has at most two cores, all smaller than $h$. By the first paragraph their total size is at least $h$. So there are two cores and not one or none. One of them is below $\theta$, since otherwise the weight would be at least $1/2 + 1/2$. The other one is at most $1 - \theta$, since otherwise the weight would be at least $1/3 + 2/3$. The deficit is then as claimed.

**Start.** Take $\theta = 1/2$. There is a deficient column. So there are columns with exactly two cores, both at most $1/2$. Among all such columns let $T_0$ be one whose larger core is as small as possible. Let $a_1 \ge a_2$ be its cores. We now call these two jobs *loose*, and we call $T_0$ *used*.

**Steps.** At each moment there are two loose jobs $z_1 \ge z_2$, both at most $1/2$. If $z_1 \le 1 - 2p$, we stop. Otherwise we take $\theta = z_1$. The larger loose job never grows, as we will see, so $z_1 \le a_1$. By the choice of $T_0$, no column has exactly two cores that are both smaller than $z_1$. So every deficit is at most $1/6$, and at least two columns are deficient.

*There is an unused deficient column.* We show that at most one used column is deficient. When a row was used, one of its cores, $u$, became loose. Its other core was at least the larger loose job of that moment, as we will see, so it is at least $z_1 = \theta$. For $T_0$ the core $a_1$ is at least $z_1$. So a used column can be deficient only if its other core, $u$ or $a_2$, is smaller than $z_1$. This core became loose when the column was used. If it is not loose any more, it was replaced at a moment when it was the larger loose job, so it is at least the present $z_1$. So in a deficient used column this core is still loose, and it is smaller than $z_1$. Then it is the job $z_2$, and only one column contains this job in $x$.

Let $T$ be an unused deficient column. Its cores are $u < z_1$ and $v \le 1 - z_1$. By the choice of $T_0$ they are not both smaller than $z_1$, so $v \ge z_1$. We use $T$ as the next row of the branch to which $z_1$ belongs: $z_1$ is replaced by $u$ as loose job. Both loose jobs are again at most $1/2$, and the larger loose job has not grown.

Every step uses a new column, so the process stops. If we follow each of the two loose jobs separately, we get the two branches. A loose job is replaced only while it is above $1 - 2p$, and at the end both are at most $1-2p$.

**The numbers.** Row $j$ has cores $u_j$ and $v_j \le 1 - u_{j-1}$. So $\alpha_j = 1 - u_j - v_j \ge u_{j-1} - u_j = s_j > 0$. The column $T_0$ has $\alpha = 1 - a_1 - a_2 \ge 0$. The rows were deficient, so their cores are smaller than $h$. The cores of $T_0$ are at most $1/2 < 1 - p < h$. So the first paragraph gives $\alpha \le \lambda$ and $V \le \lambda + e$ for all these columns. ∎

### Rearranging along the chain

We use Lemma C as follows. The jobs $a_1$ and $a_2$ are taken off their machine. They are *loose*. Let $u_i$ be the present loose job of a branch, and let $j > i$. *Giving* $u_i$ *to row* $j$ means: the cores of this row become $u_i$ and $v_j$, and $u_j$ is now the loose job of this branch. The core load of the row minus 1 becomes

$$u_i + v_j - 1 = (u_i - u_j) - \alpha_j \le u_i - u_{j-1} . \tag{29}$$

The rows $i+1, \dots, j-1$ of the branch are skipped. They stay as they were in $x$. The two branches use different columns, so we can move along each of them independently and stop at any time.

At the end let $z_1$ and $z_2$ be the two loose jobs. We put $\lbrace p, z_1, z_2 \rbrace$ on one machine. We call this column the *triple*. Its core load is $1 + q$ with

$$q = p + z_1 + z_2 - 1 .$$

The machines are used as follows. If $T_0 \ne H$, the set $H$ stays alone on the machine of $P$, and the triple goes on the machine of $T_0$. If $H$ is a row and is used, its cores change on the machine of $P$ as described above. If $T_0 = H$, the triple goes on the machine of $P$, and there is no separate column $H$ any more. So the number of machines does not change.

Before the first move $q = p - \alpha$ with the $\alpha$ of $T_0$, so $q \ge p - \lambda = D$. Giving $u_i$ to row $j$ lowers $q$ by $u_i - u_j$. As soon as both loose jobs are at most $1 - 2p$,

$$q \le 1 - 3p . \tag{30}$$

The small jobs of all these columns must also be placed. We say in each proof where they go.

## 6. Proof of Theorem 4

### 6.1 Four lines of numbers

We prove the following. *Let* $p$ *be in the range of one of the lines of the table, and let no job have its size strictly between* $\mu$ *and* $p$. *Then* $D < D_0$.

| Line | range of $p$ | $D_0$ | $\mu$ | $c$ | $b_0$ | $q_0$ | $k_0$ |
|---|---|---|---|---|---|---|---|
| (i) | $3/10 \le p \le 1/3$ | $1/5$ | $2/25$ | $1/50$ | $1/4 - p/2$ | $1/4 - p/2$ | 3 |
| (ii) | $29/100 \le p \le 3/10$ | $1/5$ | $2/25$ | $1/50$ | $2p - 1/2$ | $1 - 3p$ | 2 |
| (iii) | $7/25 \le p \le 3/10$ | $1/5$ | $1/15$ | $1/100$ | $2p - 1/2$ | $1 - 3p$ | 2 |
| (iv) | $27/100 \le p \le 7/25$ | $0.2075$ | $9/200$ | $1/100$ | $2p - 1/2$ | $1 - 3p$ | 2 |

Lines (i) and (ii) give Theorem 4(a). Lines (i) and (iii) give Theorem 4(b), because an instance without jobs strictly between $1/15$ and $p$ has no jobs strictly between $2/25$ and $p$. Line (iv) gives Theorem 4(c).

The meaning of the numbers will become clear below. We compare costs at level $c$. We stop when $q \le q_0$. At most $k_0$ rows are "counted", and $b_0$ bounds the core deviations of these rows.

We fix a line and **suppose** $D \ge D_0$. Then $\lambda = p - D \le p - D_0$. We use the following simple inequalities.

$$2\mu < D_0, \qquad q_0 < D_0, \qquad b_0 \le q_0, \qquad b_0 - c \ge \tfrac{1}{100}, \qquad \mu \ge \tfrac{1}{100}, \tag{31}$$

$$q_0 - \lambda \ge c - \mu, \qquad q_0 - 2c + \mu - \lambda \ge -\tfrac{1}{100}, \qquad \tfrac{\lambda}{2} \le \mu, \qquad 1 - 3p \le q_0 . \tag{32}$$

A smaller $\lambda$ only helps in (32), so we may insert $\lambda = p - D_0$. Then both sides of each inequality are linear in $p$, and it is enough to check them at the ends of the range of $p$.

**Lemma C applies.** Let $T \ne P$ be a column. Suppose its small jobs have total size at least $p$. Add them one at a time. Before some small job $f$ the total is below $p$, and with $f$ it is at least $p$. By (23) the total before is at most $\lambda + e$, and by (25) $e < f \le \mu$. So the total with $f$ is less than $\lambda + 2\mu < \lambda + D = p$, a contradiction. So (28) holds.

By *chain columns* we mean $T_0$ and all rows of both branches.

$$\text{Every chain column has } e < \mu . \tag{33}$$

This follows from (25) if the column has a small job. Otherwise it consists of its cores, and $e = -\alpha \le 0$.

### 6.2 Free rows

Costs are compared at level $c$. We call row $j$ *free* if

$$s_j + 2e_j \le 2c .$$

Suppose a free row receives the loose job $u_{j-1}$ directly before it and keeps its small jobs. Then its load grows by $s_j$, and its cost changes by $(e_j + s_j - c)^2 - (e_j - c)^2 = s_j(s_j + 2e_j - 2c) \le 0$.

If $H$ is a row, it is free, because $s \le \lambda$ and $e = -\lambda$. A row that is not free has $e_j > c - s_j/2$. As $\alpha_j \ge s_j$,

$$V_j = \alpha_j + e_j > c + \tfrac{s_j}{2} . \tag{34}$$

### 6.3 The path

We move along the branches as in section 5. Let $z_1$ and $z_2$ be the present loose jobs of branch 1 and branch 2. (From now on $z_1$ need not be the larger one.) At the start $q \ge D > q_0$. **We stop as soon as** $q \le q_0$. While $q > q_0$, we have $q > 1 - 3p$. So by (30) some loose job is above $1 - 2p$, and its branch has a next row.

*Rule for line (i).* Work on branch 1 as long as $z_1 > 1 - 2p$, and after that on branch 2. Let $u_i$ be the present loose job of the branch on which we work.

* If row $i+1$ is free, give $u_i$ to row $i+1$. The small jobs of this row stay.
* If row $i+1$ is not free, let $j_1$ be the first $j > i$ with $u_j \le \max(u_i - b_0, 1 - 2p)$. It exists, because the last job $u_N$ of the branch is at most $1-2p$. Let $j_2$ be the last row that is not free among the rows $i+1, \dots, j_1$. Give $u_i$ to row $j_2$. We call row $j_2$ a *counted* row. What happens to its small jobs is said in 6.4.

After a counted row $j_2$, the rows $j_2 + 1, \dots, j_1$ are free. The rule uses them next, unless we stop. So before the next counted row on the same branch the loose job is at most $\max(u_i - b_0, 1-2p)$.

*Rule for lines (ii) to (iv).* Work on any branch whose loose job $u_i$ is above $1-2p$. If row $i+1$ is free, give $u_i$ to row $i+1$, and its small jobs stay. Otherwise let $j_2$ be the last row of the whole branch that is not free, and give $u_i$ to row $j_2$. Again we call row $j_2$ a counted row. All rows after it are free.

**(35)** *There are at most* $k_0$ *counted rows.*

*Proof.* For lines (ii) to (iv) there is at most one counted row on each branch. For line (i), $b_0 = 1/4 - p/2$, so $1/2 - 2b_0 = p \le 1 - 2p$. The first loose job of a branch is at most $1/2$. So on branch 1, after two counted rows and the free rows that follow them, the loose job is at most $\max(1/2 - 2b_0, 1-2p) = 1-2p$, and branch 1 is finished. So branch 1 has at most two counted rows. We come to branch 2 when $z_1 \le 1 - 2p$. After the first counted row of branch 2 and the free rows that follow it, $z_2 \le \max(1/2 - b_0, 1 - 2p)$ and

$$q \le p + (1 - 2p) + \max(\tfrac{1}{2} - b_0, 1 - 2p) - 1 = \max(\tfrac{1}{2} - p - b_0, 1 - 3p) = \max(b_0, 1-3p) = q_0 ,$$

so we stop. (We used $1/2 - p = 2b_0$ and $1 - 3p \le q_0 = b_0$.) So branch 2 has at most one counted row. ∎

**Counted rows.** Let a counted row $w$ receive the loose job $u_i$. Put $\sigma_w = u_i - u_w$, where $u_w$ is the core that becomes loose, and let $\gamma_w = \sigma_w - \alpha_w$. By (29) $\gamma_w$ is the deviation of the row without small jobs. Let $u'$ be the job directly before $u_w$ in the list $u_0, u_1, \dots$ of the branch, so $u' - u_w = s_w$. Then

$$u_i - u' < b_0, \qquad \sigma_w < b_0 + s_w, \qquad \gamma_w \le u_i - u' < b_0 . \tag{36}$$

*Proof.* The first inequality is clear if $u' = u_i$, because $b_0 > 0$. Otherwise, in line (i), $u'$ is the core of a row before $j_1$, so $u' > u_i - b_0$ by the choice of $j_1$. In lines (ii) to (iv), $u_i \le 1/2$, and $u' > 1 - 2p$ because $u'$ is not the last job of the list. So $u_i - u' < 2p - 1/2 = b_0$. The other two inequalities follow from $\sigma_w = (u_i - u') + s_w$ and from (29). ∎

**The final value of** $q$. At least one move was made, because $q > q_0$ at the start. Let $q'$ be the value of $q$ before the last move. So $q' > q_0 \ge q$.

* If the last move used a free row, then $q \ge q' - \lambda > q_0 - \lambda \ge c - \mu$, because a step is at most $\lambda$.
* **(37)** If the last move used a counted row $w$, then $q = q' - \sigma_w > q_0 - b_0 - s_w \ge -s_w$.

### 6.4 Placing the small jobs

First consider the rows other than $H$. The free rows among them that were used are finished. They cost at most as much as before. The skipped rows and all others that were not used are unchanged. The *pool* consists of the columns

* $H$, if $T_0 \ne H$,
* the triple,
* the counted rows. There are at most $k_0$ of them.

If $H$ was used as a free row, its deviation is now $-\lambda + s \le 0$ with its step $s$, and otherwise it is $-\lambda$. It has no small jobs. Let $n$ be the number of pool columns. The *old columns* of the pool are $P$, the column $T_0$ if $T_0 \ne H$, and the counted rows as they were in $x$. These are also $n$ columns. Number the old columns other than $P$ by $1, \dots, n-1$, and let $1 + e_i$ be their loads in $x$. The old cost of the pool is

$$(D-c)^2 + \sum_{i=1}^{n-1} (e_i - c)^2 \ge (D - c)^2 \ge (D_0 - c)^2 . \tag{38}$$

The small jobs of $T_0$ and of the counted rows must be placed on the pool columns so that the pool costs less than before.

The *hole* of a column is $c$ minus its deviation. We collect jobs in a *pile*. "Put jobs on a column as long as they fit" means: go through the jobs one after the other. Put a job on the column if the deviation stays at most $c$. Otherwise put the job on the pile, or leave it there. Suppose some job $f$ did not fit. Then the hole was smaller than $f$ at that moment. Jobs that are added later can only make the hole smaller, and it stays at least 0. So the final hole is at least 0 and smaller than $f$, and $f$ is on the pile. We then say that the column has *failed*.

**Step 1. This step is done only if** $q < c - \mu$. Then the last move used a counted row $w$, by 6.3. Put the small jobs of $w$ on the triple as long as they fit. The row $w$ keeps only its cores.

* If all of them fit, the hole of the triple is at least 0, and by (37) and (34) it is $c - q - V_w < c + s_w - c - s_w/2 = s_w/2 \le \lambda/2$.
* Otherwise the triple has failed.

In step 1 we also have $\sigma_w = q' - q > q_0 - c + \mu$. So $\gamma_w \ge \sigma_w - \lambda > q_0 - c + \mu - \lambda \ge c - \tfrac{1}{100}$ by (32). With (36) and $b_0 - c \ge \tfrac{1}{100}$ this gives

$$|\gamma_w - c| < b_0 - c . \tag{39}$$

**Step 2.** Take every counted row $j$ that was not treated in step 1.

* If $\gamma_j \le c$, put its own small jobs back on it as long as they fit. Not all of them fit. Otherwise its deviation would be $\gamma_j + V_j = \sigma_j + e_j > s_j + c - s_j/2 > c$, because $\sigma_j \ge s_j$. So this row has failed.
* If $\gamma_j > c$, put all its small jobs on the pile. By (34) their total size is more than $c$.

If $T_0 \ne H$, put the small jobs of $T_0$ on the pile.

**Step 3.** If $T_0 \ne H$, take the jobs of the pile and put them on $H$ as long as they fit.

Put $A = \lambda + c$. The hole of $H$ before step 3 is at most $A$. Let

$$\tau = \max(q_0 - c, \mu), \qquad \rho = \max(b_0 - c, \mu) .$$

### 6.5 Case I: $T_0 \ne H$, and the whole pile fits on $H$

Let $v$ be the number of rows with $\gamma_j > c$ treated in step 2. Let $Y$ be the sum of the holes of all failed columns. For each failed column there was a job on the pile that is larger than its hole. These jobs are different, and they do not come from the $v$ rows. So the pile had total size at least $Y + vc$. So the final hole of $H$ is at least 0 and at most $A - vc - Y$. In particular $0 \le Y \le A - vc$. So $H$ and the failed columns together cost at most

$$(A - vc - Y)^2 + Y^2 \le (A - vc)^2 .$$

A row with $\gamma_j > c$ treated in step 2 costs $(\gamma_j - c)^2 < (b_0 - c)^2$. Now there are two possibilities. Put $A_0 = p - D_0 + c$. Then $0 \le A - vc \le A_0 - vc$.

*Step 1 was not done.* Then $c - \mu \le q \le q_0$, so the triple costs at most $\tau^2$. The pool costs at most

$$(A_0 - vc)^2 + v(b_0 - c)^2 + \tau^2, \qquad 0 \le v \le k_0 . \tag{40}$$

*Step 1 was done.* Then the row $w$ costs at most $(b_0 - c)^2$ by (39). The triple is a failed column, or it costs at most $(\lambda/2)^2$. The row $w$ is not among the $v$ rows. So the pool costs at most

$$(A_0 - vc)^2 + (v+1)(b_0 - c)^2 + \left(\tfrac{p - D_0}{2}\right)^2, \qquad 0 \le v \le k_0 - 1 . \tag{41}$$

By 6.7 all these numbers are smaller than $(D_0 - c)^2$. By (38) the pool costs less than before, a contradiction.

### 6.6 Case II: $T_0 = H$, or some job of the pile does not fit on $H$

**All pool columns now have deviation at least** $c - \mu$.

* If $H$ is a pool column, it has failed, so its hole is less than $\mu$.
* Every other failed column has a hole of less than $\mu$.
* If the triple has not failed, then $q \ge c - \mu$, or its hole is at most $\lambda/2 \le \mu$ by (32).
* The rows with $\gamma_j > c$ in step 2 have a negative hole.
* The row $w$ of step 1 has a hole of less than $\tfrac{1}{100} \le \mu$.

Also, the deviation of the triple is at most $q_0$, and the deviations of the other pool columns are at most $b_0$. Here we use $c < b_0 \le q_0$.

If $n = 1$, then $T_0 = H$ and there are no counted rows. Then the triple is the only pool column, and there are no small jobs to place. So the pool costs at most $\tau^2$. This is less than $(D_0 - c)^2$ by (42) below, a contradiction. So let $n \ge 2$.

**Last step.** Put the remaining jobs of the pile one after the other on a pool column that has the least load at that moment. Now all jobs are placed. Let $\delta$ be the least deviation in the pool at the end. Then $\delta \ge c - \mu$. As in 4.4, a column that received a job in this last step ends with deviation at most $\delta + \mu$. The others are unchanged. We distinguish three cases.

**II.1:** $\delta \le c$. The triple ends between $c - \mu$ and $\max(q_0, c + \mu)$, so it costs at most $\tau^2$. The other pool columns end between $c - \mu$ and $\max(b_0, c + \mu)$, so each of them costs at most $\rho^2$. There are at most $k_0 + 1$ of them. So the pool costs at most $\tau^2 + (k_0+1)\rho^2$, and by 6.7

$$\tau^2 + (k_0 + 1)\rho^2 < (D_0 - c)^2 . \tag{42}$$

**II.2:** $\delta > c$, **and the triple ends with deviation at most** $\max(b_0, \delta + \mu)$. Then all $n$ final deviations lie between $\delta$ and $\max(b_0, \delta + \mu)$. This interval has length at most $\rho$. Let $M$ be the mean of these deviations. As in 4.4, the sum of the squared distances from $M$ is at most $n\rho^2/4$. So the new cost is at most $n(M-c)^2 + n\rho^2/4$.

The total load of all machines has not changed. The used free rows other than $H$ have gained a total load of $\varphi \ge 0$, namely the sum of their steps. (If $H$ was used, its step is not counted in $\varphi$, because $H$ is a pool column.) So

$$n(M - c) = W - \varphi, \qquad W = (D - c) + \sum_{i=1}^{n-1} (e_i - c) . \tag{43}$$

As $M \ge \delta > c$, we have $0 < n(M-c) \le W$. So the new cost minus the old cost is at most

$$\frac{W^2}{n} - (D-c)^2 - \sum_{i=1}^{n-1} (e_i - c)^2 + \frac{n\rho^2}{4} .$$

The first three terms are minus the sum of the squared distances of the $n$ numbers $D, e_1, \dots, e_{n-1}$ from their mean. Let $E$ be the mean of $e_1, \dots, e_{n-1}$. If we replace each $e_i$ by $E$, this sum of squared distances does not grow, and it becomes $\tfrac{n-1}{n}(D - E)^2$. By (33) $E < \mu < D_0 \le D$. So the cost changes by at most $-\tfrac{n-1}{n}(D_0-\mu)^2 + \tfrac{n}{4}\rho^2$, and by 6.7

$$-\frac{n-1}{n}(D_0 - \mu)^2 + \frac{n\rho^2}{4} < 0, \qquad 2 \le n \le k_0 + 2 . \tag{44}$$

**II.3:** $\delta > c$, **and the triple ends with deviation** $t > \max(b_0, \delta + \mu)$. Then the triple received no job in the last step, so $t \le q_0$. In line (i) this is impossible, because there $q_0 = b_0$. So we have one of the lines (ii) to (iv).

Let $n_1 = n - 1$. So $1 \le n_1 \le k_0 + 1 = 3$. Let $d = D - t$. Then $d \ge D_0 - q_0 > 0$. Let $W_1$ be the sum of $e_i - c$ over $i = 1, \dots, n_1$. By (33) $W_1 \le n_1(\mu - c)$. By (43) the final deviations of the $n_1$ pool columns other than the triple, each minus $c$, have the sum

$$(D - c) + W_1 - \varphi - (t - c) = d + W_1 - \varphi .$$

This sum is positive, because each of these deviations is at least $\delta > c$. So it is between 0 and $d + W_1$. These deviations lie between $\delta$ and $\max(b_0, \delta + \mu)$, an interval of length at most $\rho$. So these columns cost at most $(d + W_1)^2/n_1 + n_1\rho^2/4$. In $x$ the old columns other than $P$ cost at least $W_1^2/n_1$, by Cauchy-Schwarz. So the new cost minus the old cost is at most

$$(t-c)^2 - (D-c)^2 + \frac{(d+W_1)^2 - W_1^2}{n_1} + \frac{n_1\rho^2}{4} .$$

We have $(t-c)^2 - (D-c)^2 = -d(2D - d - 2c)$. Also

$$\frac{(d+W_1)^2 - W_1^2}{n_1} = \frac{d^2}{n_1} + \frac{2dW_1}{n_1} \le \frac{d^2}{n_1} + 2d(\mu - c) .$$

So the cost changes by at most

$$-d\left(2D - 2\mu - \left(1 + \tfrac{1}{n_1}\right)d\right) + \frac{n_1\rho^2}{4} = -\Phi(D, t) + \frac{n_1\rho^2}{4}, \tag{45}$$

where, after inserting $d = D - t$,

$$\Phi(D, t) = (D - t)\left(\left(1 - \tfrac{1}{n_1}\right)D - 2\mu + \left(1 + \tfrac{1}{n_1}\right)t\right) .$$

We know $c + \mu < t \le q_0$, because $\delta > c$.

*For fixed* $t$ *the number* $\Phi(D, t)$ *does not decrease when* $D \ge D_0$ *grows.* The first factor is positive, because $t \le q_0 < D_0 \le D$, and it grows with $D$. The second factor does not decrease with $D$. It is positive: with $D > 2\mu$ and $t > c + \mu$ it is more than

$$\left(1 - \tfrac{1}{n_1}\right)2\mu - 2\mu + \left(1 + \tfrac{1}{n_1}\right)(c + \mu) = \left(1 - \tfrac{1}{n_1}\right)\mu + \left(1 + \tfrac{1}{n_1}\right)c > 0 .$$

So $\Phi(D,t) \ge \Phi(D_0,t)$. The function $\Phi(D_0, t)$ is concave in $t$, because the coefficient of $t^2$ is $-(1 + 1/n_1)$. So for $t$ between $c + \mu$ and $q_0$ it is at least the smaller one of its values at these two ends. So it is enough that

$$\Phi(D_0, c + \mu) > \frac{n_1\rho^2}{4} \quad \text{and} \quad \Phi(D_0, q_0) > \frac{n_1\rho^2}{4}, \qquad 1 \le n_1 \le 3 . \tag{46}$$

This is checked in 6.7. So the cost drops, a contradiction.

### 6.7 The numbers

It remains to check that the numbers in (40) and (41) are smaller than $(D_0-c)^2$, and to check (42), (44) and (46). These conditions contain only $D_0$, not $D$. The numbers $b_0$ and $q_0$ are linear in $p$, and the other numbers in the table are constants. The numbers $\tau$ and $\rho$ are maxima of two positive numbers, so $\tau^2$ and $\rho^2$ are maxima of two squares, and we can check each condition for both choices. Then each condition says that **a polynomial in** $p$ **of degree at most 2 is negative on the range of** $p$. The largest value of such a polynomial on an interval is its value at an end of the interval, or at the vertex if the polynomial is concave and the vertex lies in the interval. So each condition is decided exactly, for the whole range of $p$, by at most three values. The program [`check_small_jobs.py`](check_small_jobs.py) does this with exact fractions. It also checks (31) and (32).

**Case I in line (i).** Here the margin is small, so we print the polynomials. We have $D_0 - c = 0.18$ and $(D_0 - c)^2 = 0.0324$. Also $A_0 = p - 0.18$ and $b_0 - c = q_0 - c = 0.23 - p/2 \le 0.08$, so $\tau = \rho = 0.08$. All seven polynomials are convex, so the maximum is at $p = 3/10$ or at $p = 1/3$. The maxima are rounded up. All of them are below $0.0324$.

| Number | $v$ | polynomial | maximum for $3/10 \le p \le 1/3$ |
|---|---|---|---|
| (40) | 0 | $p^2 - 0.36p + 0.0388$ | 0.02992 |
| (40) | 1 | $1.25p^2 - 0.63p + 0.0993$ | 0.02819 |
| (40) | 2 | $1.5p^2 - 0.9p + 0.1606$ | 0.02727 |
| (40) | 3 | $1.75p^2 - 1.17p + 0.2227$ | 0.02920 |
| (41) | 0 | $1.5p^2 - 0.69p + 0.0953$ | 0.03197 |
| (41) | 1 | $1.75p^2 - 0.96p + 0.1558$ | 0.03025 |
| (41) | 2 | $2p^2 - 1.23p + 0.2171$ | 0.02933 |

In line (i) condition (42) is $5 \cdot 0.0064 = 0.032 < 0.0324$. The left side of (44) is $-0.0040$, $-0.0048$, $-0.0044$ and $-0.00352$ for $n = 2, 3, 4, 5$.

**All conditions.** The next table gives the smallest margin of each condition. For (40) and (41) this is $(D_0 - c)^2$ minus the number. For the others it is the larger side minus the smaller side. The smallest margin is taken over the range of $p$ and over all values of $v$, $n$ and $n_1$. The margins are rounded down.

| Line | (40) | (41) | (42) | (44) | (46) |
|---|---|---|---|---|---|
| (i) | 0.0024 | 0.0004 | 0.0004 | 0.0035 | not needed |
| (ii) | 0.0068 | 0.0071 | 0.0011 | 0.0040 | 0.0024 |
| (iii) | 0.0037 | 0.0074 | 0.0002 | 0.0048 | 0.0004 |
| (iv) | 0.0013 | 0.0274 | 0.0005 | 0.0119 | 0.0024 |

All margins are positive. So $D \ge D_0$ is impossible, and Theorem 4 is proved. ∎

**Remark (where the gap is used).** The proof uses the assumption on the job sizes only for columns other than $P$ that have at most two jobs of size at least $p$, all of them smaller than $h = X - p$. Jobs strictly between $\mu$ and $p$ in other columns do no harm. So, for example, if $29C/100 \le p \le C/3$ and $X \ge 6C/5$, then some column of this kind contains a job strictly between $2C/25$ and $p$.

## 7. Proof of Theorem 5

Let $7/25 \le p \le 1/3$ and $\varepsilon \ge 0$. Let every column other than $P$ that contains a job smaller than $p$ have load at most $1 + \varepsilon$. Put $B_0 = 0.202$ and

$$B = D - \varepsilon, \qquad A = \lambda + \varepsilon = p - B, \qquad r = 1 - 3p .$$

**Suppose** $B > B_0$. We derive a contradiction. We have $D \ge B > 0$ and $A \ge \lambda > 0$. Also $0 \le r \le 0.16 < B_0 < B$, and $A < p - B_0 < 0.132 < B$, and $2A < 0.264 < p$.

**Lemma C applies.** Let $T \ne P$ be a column with a small job. Then $e_T \le \varepsilon$. So by (23) every set of jobs of $T$ with total size below $p$ has total size at most $\lambda + e_T \le A$. Every small job alone is such a set. Now add the small jobs of $T$ one at a time. If the total is at most $A$, then with the next job it is at most $2A < p$, so it is again at most $A$. So the total of all small jobs of $T$ is at most $A < p$, and (28) holds.

### 7.1 Numbers at level $\varepsilon$

We compare costs at level $\varepsilon$. For the chain columns, that is, for $T_0$ and the rows, put

$$f_j = e_j - \varepsilon, \qquad \beta_j = \alpha_j + \varepsilon , \qquad \text{so} \quad V_j = \beta_j + f_j .$$

The index 0 belongs to $T_0$. If $H$ is a chain column, its numbers are $f = -A$, $\beta = A$ and $V = 0$.

* $f_j \le 0$. This is the assumption if the column has small jobs. If it has none, its load is $1 - \alpha_j \le 1$.
* $0 \le \beta_0 \le A$ and $0 < s_j \le \beta_j \le A$, by Lemma C.
* $0 \le V_j \le \lambda + e_j = A + f_j \le A$, also by Lemma C.

We use the rows of both branches one by one, without skipping any row. The order of the two branches does not matter. When row $j$ receives the loose job directly before it, its core load minus 1 is $s_j - \alpha_j$ by (29).

At some moment let $\Sigma$ be the sum of the steps of all rows used so far, let $\Sigma_2$ be the sum of the squares of these steps, and let

$$g = q - \varepsilon, \qquad u = g + \beta_0 .$$

So $g$ is the deviation of the triple, without small jobs, minus $\varepsilon$. As $q = p - \alpha_0 - \Sigma$, we have $u = p - \Sigma$.

### 7.2 The case $T_0 = H$

Then $\alpha_0 = \lambda$ and $q = D - \Sigma$. Without any move we have $q = D > r$. So by (30) some loose job is above $1-2p$, and its branch has a first row $j$, with some step $s$. We use only this row. Its small jobs stay. The column $H = T_0$ has no small jobs. So the triple on the machine of $P$ has $g = B - s$, and the deviation of the row minus $\varepsilon$ changes from $f_j$ to $f_j + s$. As $f_j \le 0$ and $0 < s \le A < B$, the cost changes by

$$(B - s)^2 - B^2 + (f_j + s)^2 - f_j^2 \le -2Bs + 2s^2 = -2s(B - s) < 0 ,$$

a contradiction. From now on $T_0 \ne H$. So $H$ is a separate column, and perhaps a row.

### 7.3 Two ways to place the small jobs

Suppose at least one row has been used.

**Option 0.** The small jobs of all rows stay in their rows. The small jobs of $T_0$ go to $H$. Then the cost changes by at most

$$A^2 - \beta_0^2 + g^2 + \Sigma_2 - B^2 . \tag{47}$$

*Proof.* The triple costs $g^2$, and the old cost of $P$ is $B^2$. A used row other than $H$ changes its cost by $(f_j + s_j)^2 - f_j^2 \le s_j^2$, because $f_j \le 0$. The old cost of $T_0$ is $f_0^2 = (\beta_0 - V_0)^2$.

If $H$ is not a used row, it now costs $(A - V_0)^2$. We have $(A - V_0)^2 - (\beta_0 - V_0)^2 = A^2 - \beta_0^2 - 2V_0(A - \beta_0) \le A^2 - \beta_0^2$. Together this is (47).

If $H$ is a used row with step $s$, it now costs $(A - V_0 - s)^2 \le (A - V_0)^2 + s^2$, because $V_0 \le A$. It has no old cost of its own, because it was part of $P$. So (47) holds again. ∎

**Option M.** Let $u \ge 0$. Let $k$ be a used row whose step $s_k$ is the largest among all used rows. The small jobs of $T_0$ go to the triple. If $k$ is not $H$, the small jobs of row $k$ go to $H$. All other small jobs stay in their rows. Then the cost changes by at most

$$A^2 + u^2 + \tfrac{1}{8}(p - u)^2 - B^2 . \tag{48}$$

*Proof.* The triple costs $(g + V_0)^2 = (u + f_0)^2 \le u^2 + f_0^2$, because $u \ge 0 \ge f_0$. The old cost of $T_0$ is $f_0^2$. So together they contribute at most $u^2$.

First let $k$ be different from $H$, and let $H$ not be a used row. Row $k$ now costs $(\beta_k - s_k)^2$, and its old cost is $(\beta_k - V_k)^2$. The column $H$ now costs $(A - V_k)^2$. As before $(A - V_k)^2 - (\beta_k - V_k)^2 \le A^2 - \beta_k^2$. So row $k$ and $H$ contribute at most

$$(\beta_k - s_k)^2 + A^2 - \beta_k^2 = A^2 - 2s_k\beta_k + s_k^2 \le A^2 - s_k^2 .$$

The other used rows contribute at most the squares of their steps.

If $H$ is a used row with step $s$ and $k$ is not $H$, then $H$ costs $(A - V_k - s)^2 \le (A - V_k)^2 + s^2$, because $V_k \le A$. So the additional contribution is the square of its step again.

If $k$ is $H$, then $H$ costs $(A - s_k)^2 \le A^2 - s_k^2$, because $s_k \le A$. The other used rows contribute at most the squares of their steps.

In all cases the cost changes by at most $u^2 + A^2 - s_k^2 + (\Sigma_2 - s_k^2) - B^2$. As $\Sigma_2 \le s_k\Sigma = s_k(p - u)$ and $s_k(p-u) - 2s_k^2 \le (p-u)^2/8$, this is at most (48). ∎

### 7.4 When to stop

At the start $u = p$ and $g = p - \beta_0 \ge p - A = B > r$. Also $g > A - \beta_0$, because $p > A$. When all rows of both branches have been used, $q \le r$ by (30), so $g \le r$. Every move lowers $g$ and $u$ by a step, which is at most $A$.

**Case 1:** $r \le A - \beta_0$. Stop at the first moment when $g \le A - \beta_0$. At least one row has been used. Before the last move $g$ was above $A - \beta_0$. So now $g > -\beta_0$, that is, $0 < u \le A$. We use Option M. The bound (48) is convex in $u$. So it is at most the larger one of its values at $u = 0$ and $u = A$. As $p - A = B$, these are

$$A^2 + \tfrac{1}{8}p^2 - B^2 \qquad \text{and} \qquad 2A^2 - \tfrac{7}{8}B^2 .$$

**Case 2:** $r > A - \beta_0$. Stop at the first moment when $g \le r$. At least one row has been used, and before the last move $g$ was above $r$. So now $g > r - A$, and $u > r - A + \beta_0 > 0$. Put

$$\omega = \tfrac{9}{50} - \tfrac{9}{10}\left(p - \tfrac{7}{25}\right) .$$

We have $r < \omega < p$ on the whole range of $p$.

*If* $u \le \omega$, use Option M. By convexity (48) is at most the larger one of its values at $u = 0$ and $u = \omega$. The first value appeared in Case 1. The second is

$$A^2 + \omega^2 + \tfrac{1}{8}(p-\omega)^2 - B^2 .$$

*If* $u > \omega$, use Option 0. As every step is at most $A$, we have $\Sigma_2 \le A\Sigma = A(p-u)$. We insert $\beta_0 = u - g$ in (47). As $u > 0$ and $g \le r$, the bound (47) is at most

$$A^2 - (u-g)^2 + g^2 + A(p-u) - B^2 = A^2 - u^2 + 2ug + A(p-u) - B^2 \le A^2 - u^2 + 2ur + A(p-u) - B^2 .$$

The last expression has derivative $-2u + 2r - A$ in $u$. This is negative for $u \ge \omega > r$. So the expression is at most its value at $u = \omega$, which is

$$A^2 - \omega^2 + 2\omega r + A(p - \omega) - B^2 .$$

### 7.5 The numbers

It remains to show that four numbers are negative. We have $A = p - B$ with $B > B_0$. If we replace $B$ by $B_0$ and $A$ by $A_0 = p - B_0$, all four numbers grow, because $A > 0$ and $p > \omega$. So it is enough that the following four polynomials in $p$ of degree at most 2 are negative for $7/25 \le p \le 1/3$:

$$A_0^2 + \tfrac{1}{8}p^2 - B_0^2 , \tag{E1}$$

$$2A_0^2 - \tfrac{7}{8}B_0^2 , \tag{E2}$$

$$A_0^2 + \omega^2 + \tfrac{1}{8}(p - \omega)^2 - B_0^2 , \tag{E3}$$

$$A_0^2 - \omega^2 + 2\omega r + A_0(p - \omega) - B_0^2 . \tag{E4}$$

As in 6.7, the largest value of each of them on the interval is taken at an end or at the vertex. The exact maxima, rounded up, are $-0.0096$, $-0.0012$, $-0.0010$ and $-0.0017$. The program [`check_small_jobs.py`](check_small_jobs.py) computes them with exact fractions. It also checks $r < \omega < p$ and the simple inequalities at the beginning of this section.

So the cost drops in all cases, a contradiction. Hence $B \le B_0$, that is, $X = 1 + D \le 1.202 + \varepsilon$. ∎

## 8. What is missing

* **Jobs of medium size.** This is the main gap. Theorem 3 needs every job to be at most $2C/25$ or at least $C/3$. Theorem 4 needs a gap from $2C/25$, $C/15$ or $9C/200$ up to $p$. The methods of this note give no such bound for instances with arbitrary jobs strictly inside these gaps. (The companion note [PEAKS.md](PEAKS.md) gives $X \le 6C/5$ without any gap condition if the busiest machine has at least four jobs. That is computer-assisted and not used here.) The proofs of Theorems 3 and 4 use that small jobs can be spread evenly enough over a few columns. The estimates do not cover a job of size $0.15\ C$ or $0.2\ C$. Theorem 5 allows such jobs, but only if the machines that contain them have little overload in $x$, and we cannot guarantee this.
* **Other values of** $p$. Theorems 4 and 5 say nothing if the smallest job on the busiest machine is above $C/3$ or below $27C/100$ (for Theorem 5: below $7C/25$).
* **The constants.** We do not claim that $2/25$, $1/15$, $9/200$, $6/5$, $1.2075$ or $1.202$ are best possible.
* **The conjecture.** Nothing here gives $7/6$ for a new class, and nothing here gives a bound below $29/24$ for all instances. The 7/6 question is open.

## 9. What was checked, and how

**Numbers.** Run `python -I check_small_jobs.py`. It needs only the Python standard library and takes a few seconds at most. It checks the numerical inequalities used in sections 4, 6 and 7 with exact fractions and over the whole intervals, not at sample points. The last line should be `All 176 inequalities verified.` The program checks only the numbers. It does not check the arguments that lead to them.

**Arguments.** AI referees re-derived the arguments line by line from the working notes on which this text is based. They also ran the rearrangements of all three theorems on millions of random inputs, and the cost dropped every time. Most of these inputs were random chains or random triples of machines, not complete instances. Such tests support the constructions but do not prove them. In the working notes, line (i) and lines (ii) to (iv) of section 6 had two separate proofs. This text joins them into one. No human expert has checked the proofs, and nothing here is proved in Lean.

## 10. Credits

* Akaki Mamageishvili and Paolo Penna found the family with ratio tending to $7/6$ and proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). It is not used here.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) explains why rearrangements of a bounded number of machines cannot give $7/6$ in general. The chains in section 5 have no bound on the number of machines.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
