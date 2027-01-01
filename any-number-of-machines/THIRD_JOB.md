# Least-squares schedules: two jobs on the busiest machine, the smaller one a third or just below

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. Theorem Z1 is proved by hand. Theorems Z2 and Z3 are proved by hand up to a short list of inequalities in two variables, which a small exact program proves. Nothing in this note is formally proved in Lean.

**The 7/6 question is still open.** This note proves $7/6$ for some busiest machines with exactly two jobs, for every number of machines. It does not prove $7/6$ for all instances, and it gives no new bound for all instances.

This is a sequel to [PROOF.md](PROOF.md), which we call *the first note*. The question, its history and the definitions are explained there. We also use the chain of [SMALL_JOBS.md](SMALL_JOBS.md), two results of [TWO_JOBS.md](TWO_JOBS.md) and one lemma of [BIG_JOBS.md](BIG_JOBS.md). They are stated again in sections 2, 3 and 4.1. The companion note [TWO_JOBS_MORE.md](TWO_JOBS_MORE.md) also treats a busiest machine with two jobs, with a condition on a best schedule. The later note [NEAR_THIRD.md](NEAR_THIRD.md) extends Theorem Z1 from a smaller job of size exactly $C/3$ to all sizes between $3C/10$ and $C/3$, with a computer-assisted proof.

## 1. Results

Finitely many jobs are put on $m$ identical machines. The *load* of a machine is the total size of its jobs, and the *makespan* of a schedule is its largest load. $C$ is the best (smallest possible) makespan. $x$ is a *least-squares schedule*, that is, a schedule whose sum of squared loads is as small as possible. $X$ is the makespan of $x$. The conjecture is $X \le 7C/6$.

All results hold for every number $m$ of machines and for all positive real job sizes.

### The easiest statement

**Theorem Z1.** Suppose that a machine of load $X$ in $x$ has exactly two jobs, that the smaller one has size exactly $C/3$, and that some machine has load at most $11C/12$ in $x$. Then $X \le 7C/6$.

There is no condition on any other job. The other machines may have any number of jobs of any sizes. The simplest argument gives only $X \le 5C/4$ under these conditions: moving the job $C/3$ to a machine of least load does not help, so $X - C/3 \le 11C/12$.

### Why a third is the interesting size, and what Theorem Z1 does not reach

Mamageishvili and Penna found a family of instances whose ratio $X/C$ tends to $7/6$ (section 2 of the first note). There $C = 3k$ for an odd number $k \ge 3$. The busiest machine has exactly two jobs, and the smaller one is $k$, which is *exactly* $C/3$. So the value $7/6$ cannot be lowered for busiest machines of this kind.

But this family mostly does **not** satisfy the load condition of Theorem Z1. All machines other than the busiest one have load $3k - 1 = C - 1$. This is at most $11C/12$ only if $k \le 4$, so only for $k = 3$, where the ratio is $10/9$. For $k \ge 5$ all loads are above $11C/12$, and Theorem Z1 says nothing.

What Theorem Z1 does say is this. If the ratio is above $7/6$ and a busiest machine has exactly two jobs, the smaller one exactly $C/3$, then **every** machine has load above $11C/12$.

The family itself is covered by the next theorem, because it has no job smaller than $C/3$. (It was already covered by Theorem 1 of the first note.)

### A condition on job sizes instead of loads

Let $P$ be a machine of load $X$ in $x$ with exactly two jobs, and let $p$ be the smaller one. We call a machine of $x$ other than $P$ *exposed* if it has at most two jobs of size at least $p$, and all of these are smaller than $X - p$. (Here "at most two" includes "none".)

**Theorem Z2.** Let $P$ have exactly two jobs, and let the smaller one be $p = C/3$. If no exposed machine contains a job strictly between $C/12$ and $C/3$, then $X \le 7C/6$.

In particular: if the smaller one of the two jobs is $C/3$, and the instance has no job strictly between $C/12$ and $C/3$, then $X \le 7C/6$. There is no condition on the number of small jobs, on their total size or on the loads.

**Theorem Z3.** For $3/10 \le c \le 1/3$ put

$$\Lambda(c) = \frac{c}{2} + \frac{(1-3c)^2}{2c}, \qquad \omega(c) = c - \Lambda(c) = \frac{(4c-1)(1-2c)}{2c} .$$

Let $P$ have exactly two jobs, let $p$ be the smaller one, let $c = p/C$, and let $3/10 \le c \le 1/3$. If no exposed machine contains a job strictly between $\tfrac14\ \omega(c)\ C$ and $p$, then

$$X \le (1 + \Lambda(c))\ C \le \tfrac{7}{6}\ C .$$

The number $\omega(c)$ increases from $2/15$ at $c = 3/10$ to $1/6$ at $c = 1/3$. So the allowed size $\tfrac14\ \omega(c)\ C$ of small jobs increases from $C/30$ to $C/24$. The inequality $\Lambda(c) \le 1/6$ holds because $\Lambda$ is convex and equal to $1/6$ at both ends.

### What is left if the smaller job is a third

Theorems Z1 and Z2 together give the following. Suppose $X > 7C/6$, and a machine $P$ of load $X$ has exactly two jobs, the smaller one of size $C/3$. Then

* every machine has load above $11C/12$, and
* some exposed machine has a job strictly between $C/12$ and $C/3$.

We cannot exclude this.

### What is new, and what is not

* *With Theorem H of [TWO_JOBS.md](TWO_JOBS.md).* Theorem H gives $7/6$ for two jobs with $p \le C/3$ and some load at most $11C/12$, but only if some best schedule has no machine with three jobs of size at least $p$. Theorem Z1 drops this last condition. In return it needs $p = C/3$ exactly. (Theorem U1 of TWO_JOBS_MORE.md extends Theorem H to a load of at most $23C/24$, with the same condition on a best schedule.)
* *With Theorem 6 of [SHARP_SMALL_JOBS.md](SHARP_SMALL_JOBS.md).* Theorem 6 gives the same bound $(1 + \Lambda(c))\ C$ for the same range of $p$ if no exposed machine has a job strictly between $C/30$ and $p$. Theorems Z2 and Z3 allow larger small jobs if $p > 3C/10$. (For $p = 3C/10$ the limit is $C/30$ in both.) But they need exactly two jobs on the busiest machine, while Theorem 6 allows any number, and the proof of Theorem 6 does not depend on a program.
* *With Theorem 7 of SHARP_SMALL_JOBS.md.* Theorem 7 has no condition on job sizes, but it needs a bound on the overload of exposed machines with small jobs. Here there is no such condition.
* *With Theorem 4 of SMALL_JOBS.md.* Theorem 4(a) gives $X < 6C/5$ if no job is strictly between $2C/25$ and $p$, for $29C/100 \le p \le C/3$. For two jobs and $p = C/3$, Theorem Z2 is better in both respects: $C/12 > 2C/25$ and $7/6 < 6/5$.
* *With Theorem Y of [MEDIUM_JOBS.md](MEDIUM_JOBS.md).* Theorem Y gives $X < 1.205\ C$ for two jobs with $2C/7 < p \le C/3$ and no other condition. The number is weaker than $7/6$, but there is no condition on the loads or on the other jobs.
* *With the anonymous preprint.* An anonymous, computer-assisted preprint that is not peer reviewed ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)) gives $X \le 29C/24 = 1.20833\dots C$ for all instances. We have not checked it and do not use it. Our number $7/6 = 1.1666\dots$ is smaller, but it holds only under our conditions.

### What is not proved

* Theorem Z1 is about the single value $p = C/3$. It says nothing for $p < C/3$.
* Nothing here says anything about $p > C/3$ or $p < 3C/10$.
* We do not claim that the numbers $11/12$, $1/12$ and $\omega(c)/4$ are best possible. They are the limits of these proofs.

## 2. Notation and facts used

We write a job and its size with the same letter. For a set $S$ of jobs, $\ell(S)$ is its total size. The machines of $x$ are called *columns*. We identify a column with the set of its jobs. A schedule with makespan $C$ is fixed, and its machines are called *bins*.

We do not fix the unit of size yet. In section 4 we will have $C = 6$, and in section 5 another unit. So we keep the letter $C$. The *deviation* of a machine is its load minus $C$. The number of machines and the total size do not change when we rearrange jobs. So the sum of the squares of the deviations and the sum of the squares of the loads change by the same amount. We call this amount the *change* of a rearrangement. A rearrangement of $x$ never has a negative change.

We assume $X > C$, because otherwise there is nothing to prove. The following letters keep their meaning in the whole note.

* $P = \lbrace h, p \rbrace$ is a column of load $X$ with exactly two jobs $h \ge p$, and $p \le C/3$.
* $D = X - C > 0$, and $\lambda = p - D$. So $h = X - p = C - \lambda$.
* $C - d$ is the least load of $x$. The total size is at most $mC$ and one load is above $C$, so $d > 0$.

**Two facts about columns.** Let $T$ be a column other than $P$, let $e$ be its deviation, and let $S \subseteq T$. Then

$$\text{if } \ell(S) < p , \text{ then } \ell(S) \le \lambda + e , \text{ that is, } \ell(T) - \ell(S) \ge h ; \tag{101}$$

$$\text{every job of a column of deviation } e \text{ has size at least } e + d . \tag{102}$$

Fact (101) is (23) in section 3 of SMALL_JOBS.md, and fact (102) is (3) in section 2 of TWO_JOBS.md. Fact (102) also holds for $P$. It gives $p \ge D + d$, so $\lambda \ge d > 0$ and $h < C$.

**Pad Lemma.** Add one machine and one job of size $C$, and let the new job be alone on the new machine. If the old schedule is a least-squares schedule, then so is the new one.

This is Lemma 2 in section 4 of BIG_JOBS.md, with $C = 1$. That section assumes that the smallest job on the busiest machine is larger than $C/3$. But the proof of the lemma does not use this. It uses only that the total size of the old jobs is at most $mC$. So the lemma holds for every least-squares schedule, without any condition on $p$.

We call such a new machine a *pad*. Its deviation is 0. The best makespan is still $C$, so we may add as many pads as we like.

**Cores and small jobs.** Jobs of size at least $p$ are called *cores*, and jobs smaller than $p$ are called *small*. So a column other than $P$ is exposed if it has at most two cores, all smaller than $h$.

**How a change depends on D.** All our rearrangements are of the following kind. The job $h$ stays on its machine, the job $p$ goes to another machine, and some small jobs of total size $z$ are put on the machine of $h$. So the change is

$$(\text{a number that does not depend on } D) + (z + D - p)^2 - D^2 , \tag{103}$$

if we keep the sizes of all jobs except $h = C + D - p$ fixed. If $z < p$, this is strictly decreasing in $D$, because its derivative is $2(z - p)$. We use this as follows.

**(104)** Let $D_0 < D$ and $z < p$. Compute the change with $D_0$ in place of $D$. If the result is at most 0, then the true change is negative, which is impossible.

## 3. The chain

The next lemma is Lemma C of SMALL_JOBS.md (section 5 there) for a column $P$ with two jobs. Let $C/4 < p \le C/3$. The *hole* of a column is $C$ minus the total size of its cores. So if a column has hole $A$ and small jobs of total size $V$, its deviation is $V - A$.

**Chain Lemma.** Suppose that on every exposed column the small jobs have total size less than $p$. Then there is a column $T_0 \ne P$ with exactly two cores $a_1 \ge a_2$, both at most $C/2$. For $i = 1$ and for $i = 2$ there is a finite list of columns, called the *rows* of *branch* $i$, with the following properties. Let $N \ge 0$ be the number of rows of the branch, and let $u_0 = a_i$.

* Row $j$ has exactly two cores $u_j$ and $v_j$, for $1 \le j \le N$.
* We have $u_0 > u_1 > \dots > u_N$ and $u_N \le C - 2p$. If $N \ge 1$, then $u_{N-1} > C - 2p$.
* We have $v_j \le C - u_{j-1}$.
* The column $T_0$ and the rows of both branches are all different, and none of them is $P$.
* The *own step* $s_j = u_{j-1} - u_j$ and the hole $A_j$ of row $j$ satisfy $0 < s_j \le A_j \le \lambda$. The hole of $T_0$ is between 0 and $\lambda$.

In SMALL_JOBS.md the lemma is stated for the schedule $x$ without the job $p$. Then the rest $\lbrace h \rbrace$ of $P$ is also a column, and in general it could be $T_0$ or a row. This does not happen here, because $\lbrace h \rbrace$ has only one core.

In this note $T_0$ is always the start of the chain. (In TWO_JOBS.md the same symbol means a column of least load. Here we call such a column $L$.)

**The chain columns are exposed.** They have exactly two cores. The cores $a_1$, $a_2$ and $u_j$ are at most $C/2 < C - p < h$. Further $v_j \le C - u_{j-1} < 2p \le C - p < h$.

**Moving along the chain.** Take $p$ off $P$, and take the cores $a_1$ and $a_2$ off $T_0$. They are now *loose*. Let $u_i$ be the present loose job of a branch, and let $j > i$. *Giving* $u_i$ *to row* $j$ means: row $j$ receives $u_i$ and gives away its core $u_j$, which is now the loose job of this branch. We call this a *jump* of length $u_i - u_j$ onto row $j$. The rows between $i$ and $j$ are skipped and stay as they are. For $i = j - 1$ the length is the own step $s_j$. If all small jobs stay on row $j$, a jump of length $S$ raises its deviation by $S$.

The two branches use different columns, so we can move along each of them independently and stop at any time. At the end let $y_1$ and $y_2$ be the two loose jobs. We put $\lbrace p, y_1, y_2 \rbrace$ on the machine of $T_0$ and call this machine the *triple*. The small jobs of $T_0$ must be placed elsewhere. The triple has the deviation $q = p + y_1 + y_2 - C$. The job $h$ stays alone on its machine, which then has the deviation $-\lambda$. We call it *the machine of* $h$. Later we may put small jobs on it.

If all rows of both branches have been used, both loose jobs are at least $p$ and at most $C - 2p$. So

$$-(C - 3p) \le q \le C - 3p . \tag{105}$$

## 4. Proof of Theorem Z1

### 4.1 Setting and short bundles

We scale all sizes such that $C = 6$. So $p = 2$. We suppose $X > 7C/6 = 7$ and derive a contradiction. Now

$$D > 1, \qquad h = 4 + D > 5, \qquad \lambda = 2 - D < 1, \qquad d \ge \tfrac12 .$$

Small jobs are smaller than 2. Let $L$ be a column of least load. Its deviation is $-d$, and $L \ne P$.

**Theorem S of TWO_JOBS.md** applies, because $P$ has exactly two jobs, $p \le C/3$, $X > 7C/6$ and the least load is at most $11C/12$. With $\Delta = D + d > \tfrac32$ it says: $\Delta \le 2$, and for every column $T$ other than $P$

* (i) $T$ has at most one job of size at least $\Delta$ and below 2;
* (ii) $T$ has a job of size at least $h$ or at least two cores;
* (iii) if $T$ has a job $s$ with $2 - \Delta < s < 2$, then all its other jobs are at least $\Delta$.

As $2 - \Delta < \tfrac12 < \Delta$, statements (iii) and (i) give: *if the column has a small job of size at least* $\Delta$, *then it has no other small job.*

**The Chain Lemma applies.** Let $T$ be an exposed column. If it has a small job of size at least $\Delta$, this is its only small job, and it is smaller than 2. Otherwise all its small jobs are smaller than $\Delta$. Then they have total size less than $p = 2$ by Corollary E1 of TWO_JOBS.md, used with $U = \lbrace p \rbrace$ and $F = \emptyset$. So the condition of the Chain Lemma holds.

We call the set of all small jobs of a chain column its *bundle*. In this section a bundle is always moved as a whole, like one job. We use the same letter for a bundle and its size. Every bundle is smaller than 2.

**(106)** *A chain column with a nonempty bundle has a hole* $A$ *with* $\tfrac12 \le d \le A < 1$.

*Proof.* Let $e$ be the deviation and $r$ the size of the bundle. So $e = r - A$. By (102) some small job is at least $e + d$. So $r \ge e + d$, that is, $A \ge d$. The Chain Lemma gives $A \le \lambda < 1$. ∎

The *position* of a core of size $2 + t$ is the number $t$. So the loose jobs start at positions of at most 1. Each branch ends at position 0, because $C - 2p = 2 = p$.

**Lemma Z4 (short bundles).** The chain can be chosen such that, in addition, the following holds for every row. Let $t$ be the position of the core before it in its branch (the core $u_{j-1}$ for row $j$). Then the bundle of the row has size at most $\max(1, 2 - 2t)$.

*Proof.* We repeat the construction in the proof of Lemma C of SMALL_JOBS.md with other weights. Let $0 < t \le 1$, and put $\theta = 2 + t$ and $\rho = \max(1, 2 - 2t)$. Every job gets a weight that depends only on its size:

| job | weight |
|---|---|
| small, at most $\rho$ | 0 |
| small, above $\rho$ | 1 |
| core below $\theta$ | 2 |
| core from $\theta$ to $6 - \theta$ | 3 |
| core above $6 - \theta$, at most 4 | 4 |
| core above 4, at most 5 | 5 |
| core above 5 | 6 |

*Every bin has weight at most 6.* Its load is at most 6. We call a small job *counted* if it is larger than $\rho$. So counted jobs are larger than 1. Let $u$ be the largest core of the bin.

* $u > 5$: less than 1 is left. The weight is 6.
* $4 < u \le 5$: less than 2 is left. So there is no other core and at most one counted job. The weight is at most $5 + 1$.
* $4 - t < u \le 4$: less than $2 + t \le 3$ is left. If there is another core, it is smaller than $\theta$, and less than $t \le 1$ is left for small jobs. So none is counted, and the weight is $4 + 2$. If there is no other core, there are at most two counted jobs, and the weight is at most $4 + 2$.
* $2 + t \le u \le 4 - t$, and another core is at least $\theta$: at most $2 - 2t$ is left. So there is no third core and no counted job. The weight is $3 + 3$.
* $2 + t \le u \le 4 - t$, and there is another core, but no other one is at least $\theta$: at most $2 - t$ is left. So there is no third core and at most one counted job. The weight is at most $3 + 2 + 1$.
* $2 + t \le u \le 4 - t$, and there is no other core: less than 4 is left. So there are at most three counted jobs, and the weight is at most $3 + 3$.
* $u < \theta$: three cores fill the bin and are all equal to 2, and the weight is 6. With two cores at most 2 is left, so there is at most one counted job, and the weight is at most 5. With one core at most 4 is left, so there are at most three counted jobs, and the weight is at most 5.
* There is no core: at most five jobs are larger than 1, and the weight is at most 5.

So all jobs together weigh at most $6m$. The job $p$ weighs 2, and $h > 5$ weighs 6. Call 6 minus the weight of a column its *deficit*, and call a column *deficient* if its deficit is positive. The $m - 1$ columns other than $P$ have total weight at most $6m - 8$. So their deficits add up to at least 2.

*Which columns are deficient?* By (ii) a column other than $P$ has a job of size at least $h > 5$ or at least two cores. A job above 5 weighs 6, and so do three cores. So a deficient column has exactly two cores $u \le v$, both smaller than $h$. It is exposed, so its small jobs have total size less than $p$. By (101) for the set of its small jobs, $u + v \ge h$. If $u \ge \theta$, the cores weigh at least 6. If $v > 6 - \theta$, they weigh at least $2 + 4$. So $u < \theta$ and $v \le 6 - \theta$. If moreover $v \ge \theta$, the cores weigh 5. Then the column has no counted job, and its deficit is 1.

*Start.* Take $t = 1$, so $\theta = 3$. There is a deficient column, so there are columns other than $P$ with exactly two cores, both at most 3. Among all such columns let $T_0$ be one whose larger core is as small as possible. Let $a_1 \ge a_2$ be its cores. We call these two jobs *loose*, and we call $T_0$ *used*. The cores of $T_0$ are smaller than $h$, so (101) shows that its hole is at most $\lambda$.

*Steps.* Let $2 + t$ be the larger loose job of the present moment. If $t = 0$, we stop. Otherwise we take the weights for this $t$. The larger loose job never grows, as we will see. So by the choice of $T_0$ no column other than $P$ has exactly two cores that are both smaller than $\theta = 2 + t$. So every deficit is at most 1, and at least two columns are deficient.

*At most one used column is deficient.* When a row was used, one of its cores became loose. Its other core was at least the larger loose job of that moment, as we will see, so it is at least $\theta$. For $T_0$ the core $a_1$ is at least $\theta$. So a used column can be deficient only if the core that became loose (for $T_0$: the core $a_2$) is smaller than $\theta$. If this core is not loose any more, it was replaced at a moment when it was the larger loose job, so it is at least $\theta$. So it is still loose, and it is smaller than the larger loose job. So it is the smaller loose job. Only one column contains this job in $x$.

So there is an unused deficient column $T$. It has two cores $u < \theta \le v \le 6 - \theta$ and no counted job. We use $T$ as the next row of the branch to which the larger loose job belongs. This job is replaced by $u$. The larger loose job has not grown. The hole of $T$ is $6 - u - v \ge \theta - u$, and $\theta - u$ is the own step of $T$. By (101) this hole is at most $\lambda$. Every step uses a new column, so the process stops. At the end both loose jobs have position 0. So we get a chain as in the Chain Lemma.

*The bundle of the new row.* If $T$ has at most one small job, the bundle has size at most $\rho$, because no small job is counted. Suppose $T$ has at least two small jobs. Let $A$ be its hole, $r$ the size of its bundle and $e = r - A$. By (102) every small job is at least $e + d \ge e + \tfrac12$. So $r \ge 2e + 1 = 2r - 2A + 1$, that is, $r \le 2A - 1 < 1 \le \rho$. ∎

From now on we use such a chain. Consider a row whose core $u$ is at position $b$. The core before it is at a position $t > b$. So the bundle of the row has size at most $\max(1, 2 - 2b)$.

### 4.2 Costs

*All changes in sections 4.2 to 4.7 are computed with* $D = 1$. So the column $P$ has deviation 1, and the machine of $h$ has deviation $-1$ before small jobs are put on it. In each rearrangement at most one bundle goes to the machine of $h$. Its size is smaller than $2 = p$. So by (104) with $D_0 = 1$ it is enough to find in every case a rearrangement with change at most 0. If a weighted mean of the changes of some rearrangements is at most 0, then one of them has change at most 0. The facts that we use about the columns ($d \ge \tfrac12$, (106), $0 < s \le A < 1$ and Lemma Z4) hold for the true schedule, and they do not contain $D$.

**The first column.** We look at $T_0$. Let $z_1 \ge z_2 \ge 0$ be the positions of its cores. Let $a$ be its hole and $v \ge 0$ the size of its bundle. Put $g = 1 - a$. Then

$$z_1 \le 1, \qquad a = 2 - z_1 - z_2, \qquad z_1 + z_2 = 1 + g, \qquad 0 < g \le 1 .$$

If $v > 0$, then $a \ge \tfrac12$ and $g \le \tfrac12$ by (106). The deviation of $T_0$ is $v - a$.

The triple gets the deviation $y_1 + y_2$, where in this section $y_1$ and $y_2$ are the *positions* of the last loose jobs. We now list the change without the term $(y_1 + y_2)^2$ and without the rows. Taking $p$ off $P$ replaces the square $1^2$ by $(-1)^2$, so it costs nothing.

* If $v = 0$, the change is $-a^2$.
* If the bundle goes to the machine of $h$, it is $-(v-a)^2 + (v-1)^2 - 1 = -a^2 - 2vg$.
* If the bundle goes to $L$ (for $L \ne T_0$), it is $-(v-a)^2 + (v-d)^2 - d^2 \le v(2a-1) - a^2$, because $d \ge \tfrac12$.
* If the bundle goes to a pad, it is $-(v-a)^2 + v^2 = 2va - a^2$.

**Free rows.** A row without small jobs is called *free*. Giving the loose job directly before it to a free row with hole $A$ changes the sum of squares by $(s - A)^2 - A^2 = s^2 - 2sA \le -s^2 \le 0$, where $s \le A$ is its own step.

**The last heavy row.** A row with a nonempty bundle is called *heavy*. If branch $i$ has a heavy row, let $R_i$ be the last one. All rows after it are free. Let $b_i$ be the position of the core of $R_i$ that becomes loose, let $A_i$ be the hole of $R_i$, and let $r_i$ be its bundle. Put

$$w_i = 1 - A_i \in (0, \tfrac12], \qquad S_i = z_i - b_i \in (0, 1], \qquad Y_i = S_i^2 - 2 S_i A_i .$$

As $A_i \ge \tfrac12$, we have $Y_i \le S_i^2 - S_i \le 0$. *Running* branch $i$ means: jump from $z_i$ to $R_i$, and then use the free rows after $R_i$ one by one. The final position is 0. The jump changes the deviation $r_i - A_i$ of $R_i$ to $S_i - A_i + r_i$ or, if the bundle leaves, to $S_i - A_i$. So running the branch changes the sum of squares by at most

* $\kappa_i = Y_i + 2 S_i r_i$ if the bundle stays on $R_i$;
* $\eta_i = Y_i - 2 r_i w_i$ if the bundle goes to the machine of $h$, because $(S_i - A_i)^2 - (r_i - A_i)^2 + (r_i - 1)^2 - 1 = Y_i - 2 r_i (1 - A_i)$;
* $\mu_i = Y_i + r_i (1 - 2 w_i)$ if the bundle goes to $L$ and $L$ is not used in another way, because $(S_i - A_i)^2 - (r_i - A_i)^2 + (r_i - d)^2 - d^2 = Y_i + 2 r_i (A_i - d)$ and $d \ge \tfrac12$.

Always $\eta_i \le 0$. If branch $i$ has no heavy row, running it means using all its rows, and the change is at most 0.

**The light column on the way.** We call branch $i$ an *L-branch* if $L$ is one of its rows, and $L = R_i$ or $L$ comes after $R_i$ or the branch has no heavy row. Then there is another way to position 0: jump from $z_i$ directly onto $L$, leave the bundle of $L$ there, and then use the free rows after $L$. With $S = z_i - (\text{position of } L) \in (0, 1]$ this changes the sum of squares by at most

$$(S - d)^2 - d^2 = S^2 - 2Sd \le S^2 - S \le 0 .$$

If $L \ne T_0$ and no branch is an L-branch, then running the branches does not touch $L$. So $L$ can receive one bundle.

We drop the index $i$ when it is clear. The following cases are complete.

| section | case |
|---|---|
| 4.3 | $v = 0$ and $L \ne T_0$ |
| 4.4 | $v > 0$ and $L \ne T_0$, and some branch is an L-branch |
| 4.5 | $L = T_0$; or $L \ne T_0$ and $0 < v \le \tfrac12$, and there is no L-branch |
| 4.6 | $L \ne T_0$ and $\tfrac12 \le v \le \tfrac32$, and there is no L-branch |
| 4.7 | $L \ne T_0$ and $v \ge \tfrac32$, and there is no L-branch |

### 4.3 No bundle on the first column

Here $v = 0$ and $L \ne T_0$. Both branches go to position 0, so the triple has deviation 0. If one branch is an L-branch, it goes by way of $L$, and the other one runs and sends its bundle, if there is one, to the machine of $h$. The change is at most $-a^2 \le 0$. If some branch has no heavy row, both branches run, and the only bundle, if there is one, goes to the machine of $h$. The change is again at most $-a^2$.

Now let both branches have a heavy row, and let none be an L-branch. Put $m_i = \min(\kappa_i, \mu_i)$ and $M_i = \tfrac12(\eta_i + m_i)$. Consider two rearrangements with changes of at most $-a^2 + \eta_1 + m_2$ and $-a^2 + m_1 + \eta_2$. In each of them one bundle goes to the machine of $h$ and at most one to $L$. The mean of the two bounds is $-a^2 + M_1 + M_2$. Put $\alpha_i = 1 - z_i \ge 0$, so $\alpha_1 + \alpha_2 = a$. We show

$$M_i \le \alpha_i^2 . \tag{107}$$

Then the mean is at most $-(\alpha_1 + \alpha_2)^2 + \alpha_1^2 + \alpha_2^2 \le 0$.

*Proof of (107).* We have $S = 1 - \alpha - b$ with $b \ge 0$, and $\tfrac12 \le A \le 1$, and $0 \le r \le \max(1, 2 - 2b)$.

*First let* $S \ge \tfrac12$. Then $\alpha + b \le \tfrac12$, so $r \le 2 - 2b$. We use

$$\tfrac12(\eta + \mu) = S^2 - 2SA + r\left(2A - \tfrac32\right) .$$

This is linear in $A$ for fixed $r$, and linear in $r$ for fixed $A$. So on the rectangle $\tfrac12 \le A \le 1$, $0 \le r \le 2 - 2b$ its maximum is at a corner. For $r = 0$ it is at most 0. For $A = \tfrac12$ it is $S^2 - S - \tfrac12 r \le 0$. For $A = 1$ and $r = 2 - 2b$ it is $(1-S)^2 - b = (\alpha + b)^2 - b = \alpha^2 + b(2\alpha + b - 1) \le \alpha^2$, because $2\alpha + b \le 1$.

*Now let* $S \le \tfrac12$. We use

$$\tfrac12(\eta + \kappa) = S^2 - 2SA + r(S - 1 + A) .$$

Again the maximum is at a corner. For $r = 0$ it is at most 0. For $A = \tfrac12$ it is $S^2 - S - r(\tfrac12 - S) \le 0$. For $A = 1$ it is $S(S - 2 + r)$. If $r = 1$, this is at most 0. There remains the corner $r = 2 - 2b$ with $b \le \tfrac12$. There the value is $S(S - 2b) = S(3S - 2 + 2\alpha)$.

* If $\alpha \ge \tfrac12$, then $S \le 1 - \alpha$, so $3S - 2 + 2\alpha \le S$, and the value is at most $S^2 \le (1-\alpha)^2 \le \alpha^2$.
* If $\alpha < \tfrac12$, we use that the value is convex in $S$ on $[0, \tfrac12]$. At $S = 0$ it is 0. At $S = \tfrac12$ it is $\alpha - \tfrac14 \le \alpha^2$. ∎

### 4.4 A bundle on the first column, and the light column on the way

Here $v > 0$ and $L \ne T_0$. So $a \ge \tfrac12$ and $g \le \tfrac12$. Let $i$ be an L-branch and $j$ the other branch. Let $S = z_i - (\text{position of } L)$. As $z_i \ge S$, we have $z_j \le \min(1, 1 + g - S)$. We use two rearrangements.

* *First:* the bundle $v$ goes to the machine of $h$, branch $i$ goes by way of $L$ to 0, and branch $j$ does not move. The change is at most $S^2 - S + z_j^2 - a^2 - 2vg$.
* *Second:* branch $i$ goes by way of $L$ to 0, and $v$ goes to $L$, too. Branch $j$ runs and sends its bundle, if there is one, to the machine of $h$. The deviation of $L$ is now $S + v - d$. So the change is at most

$$(S + v - d)^2 - d^2 - (v - a)^2 \le S^2 - S + 2vS + v(1 - 2g) - a^2 .$$

Give the first one the weight $\gamma = (2S + 1 - 2g)/(2S+1)$ and the second one the weight $1 - \gamma = 2g/(2S+1)$. Both are at least 0. In the weighted mean the terms with $v$ cancel. So the mean is at most

$$\Psi = S^2 - S - (1-g)^2 + \gamma z_j^2 .$$

*Let* $S \le g$. We use $z_j \le 1$. Then

$$\Psi \le S^2 - g^2 + \frac{S(4g - 1 - 2S)}{2S+1} \le S^2 - g^2 + \frac{2S(g - S)}{2S+1} = (g - S)\left(\frac{2S}{2S+1} - g - S\right) \le 0 .$$

Here we used $4g - 1 \le 2g$ and $2S/(2S+1) \le 2S \le g + S$.

*Let* $S \ge 2g$. Then $z_j \le 1 - g = a$. The first rearrangement alone has a change of at most $S^2 - S \le 0$.

*Let* $g < S < 2g$. Put $S = g + \tau$, so $0 < \tau < g \le \tfrac12$ and $z_j \le 1 - \tau$. Then

$$\Psi \le F - \frac{2g(1-\tau)^2}{2S+1}, \qquad F = S^2 - S - (1-g)^2 + (1-\tau)^2 = g - 3\tau + 2g\tau + 2\tau^2 \le g - 2\tau + 2\tau^2 .$$

If $F \le 0$, then $\Psi \le 0$. Let $F > 0$. As $2S + 1 = 1 + 2g + 2\tau \le 2(1 + \tau)$,

$$(2S+1)\ \Psi \le 2(1+\tau)(g - 2\tau + 2\tau^2) - 2g(1-\tau)^2 = 2\tau\left(3g - 2 + 2\tau^2 - g\tau\right) .$$

Here $3g - 2 \le -\tfrac12$ and $2\tau^2 - g\tau \le \tau^2 \le \tfrac14$. So $\Psi < 0$.

### 4.5 A small bundle on the first column

Here $L = T_0$, or $L \ne T_0$ and $0 < v \le \tfrac12$ and there is no L-branch. Let $f$ be the change for $T_0$ when its bundle is placed as follows.

* If $L = T_0$, then $v - a = -d \le -\tfrac12$. So $a \ge \tfrac12$ and $2v \le 2a - 1$. If $v > 0$, put the bundle on a pad. Then $f = -a(a - 2v) \le -a(1-a)$. If $v = 0$, then $f = -a^2 \le -a(1-a)$.
* If $L \ne T_0$, then $a \ge \tfrac12 \ge v$. Put the bundle on $L$. Then $f \le v(2a-1) - a^2 = -a(1-a) - (2a-1)(a-v) \le -a(1-a)$.

So in both cases

$$f \le -g(1-g) \le 0 \qquad \text{and} \qquad g \le \tfrac12 . \tag{108}$$

The column $L$ is used for nothing else. If some branch has no heavy row, both branches run, and the only bundle, if there is one, goes to the machine of $h$. The change is at most $f \le 0$. So let both branches have a heavy row.

We let one branch $i$ run with its bundle to the machine of $h$. The other branch $j$ either does not move, which makes the deviation of the triple $z_j$, or it runs and keeps its bundle. So branch $j$ costs $\nu_j = \min(z_j^2, \kappa_j)$.

**(109)** *If* $z_i \le \tfrac34$, *then* $\eta_i + \nu_i \le 0$.

*Proof.* Suppose not. Then $\eta + \kappa > 0$ and $\eta + z^2 > 0$. Put $N = -Y = S(2 - S - 2w)$. Here $S \le z \le \tfrac34$ and $w \le \tfrac12$, so $N > 0$. We have $\tfrac12(\eta + \kappa) = -N + r(S - w)$. So $w < S$ and $r > N/(S-w)$. As $w > 0$,

$$z^2 > -\eta = N + 2rw > N + \frac{2wN}{S-w} = N\ \frac{S+w}{S-w} .$$

*Let* $S \le \tfrac35$. Then $N/(S-w) \ge 2 - S$, because $S(2 - S - 2w) - (2-S)(S-w) = w(2 - 3S) \ge 0$. So $r > 2 - S > 1$. By Lemma Z4 $r \le 2 - 2b$, so $b < S/2$ and $z = S + b < 3S/2$. Hence $\tfrac94 S^2 > z^2 > (2-S)(S+w) > (2-S)S$. So $S > \tfrac{8}{13} > \tfrac35$, a contradiction.

*Let* $\tfrac35 < S \le \tfrac34$. The function $S(2-S-2w)(S+w) - \tfrac{9}{16}(S-w)$ is concave in $w$. At $w = 0$ it is $S\left(S(2-S) - \tfrac{9}{16}\right) > 0$. At $w = \tfrac12$ it is $S(1-S)(S+\tfrac12) - \tfrac{9}{16}(S-\tfrac12) \ge \tfrac{3}{16} \cdot \tfrac{11}{10} - \tfrac{9}{64} > 0$. So it is positive for $0 \le w \le \tfrac12$, and $z^2 > N(S+w)/(S-w) > \tfrac{9}{16}$, a contradiction. ∎

*Let* $z_1 \le \tfrac34$. Then also $z_2 \le \tfrac34$. The mean of the two choices $i = 1$ and $i = 2$ is at most $f + \tfrac12(\eta_1 + \nu_1 + \eta_2 + \nu_2) \le 0$.

*Let* $z_1 > \tfrac34$. Then $z_2 = 1 + g - z_1 < \tfrac14 + g \le \tfrac34$, and $\eta_2 + \nu_2 \le 0$. Put

$$Q_1 = f + \eta_1 + z_2^2, \qquad Q_2 = f + \tfrac12(\eta_1 + \kappa_1) .$$

The number $Q_1$ bounds the change if branch 1 runs with its bundle to the machine of $h$ and branch 2 does not move. The number $Q_2$ bounds the mean of two changes: branch 1 costs $\eta_1$ and branch 2 costs $\nu_2$, or branch 1 costs $\kappa_1$ and branch 2 costs $\eta_2$. We show $Q_1 \le 0$ or $Q_2 \le 0$. We write $S, A, b, w, r, Y$ for the numbers of branch 1. So $\tfrac12(\eta_1 + \kappa_1) = Y + r(S - w)$.

* *If* $w \ge S$, then $Q_2 \le f + Y \le 0$.
* *Let* $w < S \le \tfrac12$. Then $b = z_1 - S > \tfrac34 - S$. If $r \le 1$, then $Y + r(S-w) \le S^2 - S - w(1 - 2S) \le 0$. Otherwise $r \le 2 - 2b < \tfrac12 + 2S$, and $Y + r(S-w) \le 3S^2 - \tfrac32 S - \tfrac12 w \le 0$. So $Q_2 \le 0$.
* *Let* $S > \tfrac12$. Then $w < S$. In $(S-w) Q_1 + 2w Q_2$ the terms with $r$ cancel, and with (108)

$$(S-w) Q_1 + 2w Q_2 = (S+w)(f + Y) + (S-w) z_2^2 \le (S-w) z_2^2 - (S+w)\left(g(1-g) + S(2-S) - 2Sw\right) .$$

The right side is convex in $w$. We show that it is at most 0 at $w = 0$ and at $w = \tfrac12$. As $S - w > 0$ and $w \ge 0$, this gives $Q_1 \le 0$ or $Q_2 \le 0$.

At $w = 0$ it is at most $S\left(z_2^2 - S(2-S)\right) < 0$, because $z_2^2 < \tfrac{9}{16} < \tfrac34 \le S(2-S)$.

At $w = \tfrac12$ we need $(S - \tfrac12) z_2^2 \le (S + \tfrac12)\left(g(1-g) + S(1-S)\right)$. If $S \le \tfrac34$, then $(S - \tfrac12)/(S + \tfrac12) \le \tfrac15$ and $\tfrac15 \cdot \tfrac{9}{16} < \tfrac{3}{16} \le S(1-S)$. If $S \ge \tfrac34$, put $\sigma = 1 - S \le \tfrac14$. As $z_1 \ge S$, we have $z_2 \le g + \sigma$. The quotient $(S - \tfrac12)/(S + \tfrac12)$ is at most $\tfrac13$. So it is enough that $\tfrac13 (g + \sigma)^2 \le \tfrac23(g^2 + \sigma^2) \le g(1-g) + \sigma(1-\sigma)$. This holds because $g \le \tfrac12$ and $\sigma \le \tfrac14$.

### 4.6 A middle bundle on the first column

Here $L \ne T_0$ and $\tfrac12 \le v \le \tfrac32$, and there is no L-branch. So $g \le \tfrac12$. Branch 2 does not move. As $z_2 \le z_1$, we have $z_2 \le \tfrac12(1+g)$. Branch 1 runs to 0. So the triple has deviation $z_2$. We write $S, A, w, r, Y, \kappa, \eta, \mu$ for the numbers of branch 1.

*Suppose branch 1 has a heavy row* $R_1$. We use four rearrangements. In the table we leave out the common term $z_2^2$.

| name | $v$ goes to | $r$ goes to | change at most |
|---|---|---|---|
| $E_1$ | machine of $h$ | stays | $-a^2 - 2vg + \kappa$ |
| $E_2$ | the row $R_1$ | machine of $h$ | $-a^2 + 2va + \eta - 2v(A - S)$ |
| $E_3$ | machine of $h$ | $L$ | $-a^2 - 2vg + \mu$ |
| $E_4$ | $L$ | machine of $h$ | $-a^2 + 2va - v + \eta$ |

For $E_2$: the row $R_1$ gets the deviation $S - A + v$, and $(S - A + v)^2 = (S-A)^2 - 2v(A-S) + v^2$. The other terms are as in section 4.2. The four bounds satisfy

$$E_2 - E_1 = 2(v - r)(w + S), \qquad E_4 - E_3 = v - r .$$

As functions of $r$ the bounds $E_1$ and $E_3$ do not decrease, and $E_2$ and $E_4$ do not increase. At $r = v$ we have $E_1 = E_2$ and $E_3 = E_4$. So, for every $r$, the smaller one of $E_1$ and $E_2$ is at most the value of $E_1$ at $r = v$, and the smaller one of $E_3$ and $E_4$ is at most the value of $E_3$ at $r = v$. So some rearrangement has a change of at most

$$-a^2 - 2vg + z_2^2 + G, \qquad G = S^2 - 2S(1-w) + v \min(2S, 1 - 2w) .$$

*If branch 1 has no heavy row*, send $v$ to the machine of $h$. The change is at most the same number with $G = 0$.

*Bounds for* $G$. We have $0 \le w \le \tfrac12$ and $0 < S \le 1$. For $w \le \tfrac12 - S$ the minimum is $2S$, and $G$ increases with $w$. For $w \ge \tfrac12 - S$ the minimum is $1 - 2w$, and $G$ has the slope $2(S - v)$ in $w$.

* *Let* $v \ge 1$. Then $S \le v$, and the maximum is at $w = \max(0, \tfrac12 - S)$. For $S \le \tfrac12$ it is $2Sv - S - S^2$. This is at most $v - \tfrac34$, because $v(2S - 1) \le 2S - 1$ and $S - S^2 \le \tfrac14$. For $S \ge \tfrac12$ it is $S^2 - 2S + v \le v - \tfrac34$. So $G \le v - \tfrac34$.
* *Let* $v \le 1$. If $S > v$, the maximum is at $w = \tfrac12$, and it is $S^2 - S \le 0$. Otherwise it is at $w = \max(0, \tfrac12 - S)$. For $S \le \tfrac12$ it is $S(2v-1) - S^2 \le (v - \tfrac12)^2$. For $S \ge \tfrac12$ it is at most $v - \tfrac34 \le (v - \tfrac12)^2$. So $G \le (v - \tfrac12)^2$.

*The total.* We have

$$-a^2 - 2vg + z_2^2 \le -(1-g)^2 - 2vg + \tfrac14(1+g)^2 = -\tfrac34 + \tfrac52 g - \tfrac34 g^2 - 2vg .$$

For $\tfrac12 \le v \le 1$ add $(v - \tfrac12)^2$. The sum is convex in $v$. At $v = \tfrac12$ it is $-\tfrac34(1-g)^2 < 0$. At $v = 1$ it is $-\tfrac12 + \tfrac12 g - \tfrac34 g^2 < 0$. For $1 \le v \le \tfrac32$ add $v - \tfrac34$. The sum is $v(1 - 2g) - \tfrac32 + \tfrac52 g - \tfrac34 g^2$. It does not decrease in $v$, and at $v = \tfrac32$ it is $-\tfrac12 g - \tfrac34 g^2 < 0$. The added numbers are at least 0, so these bounds also cover $G = 0$.

### 4.7 A large bundle on the first column

Here $L \ne T_0$ and $v \ge \tfrac32$, and there is no L-branch. So $g \le \tfrac12$. We always send $v$ to the machine of $h$. So the change for $T_0$ is

$$f = -a^2 - 2vg \le -(1-g)^2 - 3g = -1 - g - g^2 . \tag{110}$$

We go down only to positions of at most $\tfrac12$. If $z_i \le \tfrac12$, branch $i$ does not move, and we put $y_i = z_i$. Let $z_i > \tfrac12$. Let $J_i$ be the first row of the branch that gives away a core at a position of at most $\tfrac12$. It exists, because the branch ends at 0. Let $y_i \le \tfrac12$ be this position. For all rows up to and including $J_i$, the core before them is at a position above $\tfrac12$. So by Lemma Z4 *their bundles have size at most 1*. If there is a heavy row among them, let $U_i$ be the last one. The *way* of branch $i$ is: jump to $U_i$, then use the free rows one by one up to $J_i$. If there is no heavy row among them, the way uses all rows up to $J_i$, and it costs at most 0.

For a branch with $U_i$ let now $S_i = z_i - (\text{position of } U_i)$, and let $A_i$ and $r_i \le 1$ be the hole and the bundle of $U_i$. Put $A_i = \tfrac12 + \delta_i$ with $0 \le \delta_i \le \tfrac12$. As in section 4.2, the way costs at most $\kappa_i = S_i^2 - 2S_iA_i + 2S_ir_i$ if the bundle stays, and at most $\mu_i = S_i^2 - 2S_iA_i + r_i(2A_i - 1)$ if it goes to $L$. Both do not decrease in $r_i$. So we may insert $r_i = 1$:

$$\kappa \le S^2 + S(1 - 2\delta), \qquad \tfrac12(\kappa + \mu) \le S^2 + \delta(1 - 2S) .$$

Put $c_i = \min\left(\kappa_i, \tfrac12(\kappa_i + \mu_i)\right)$. Then

$$c_i \le S_i - S_i^2 \ \text{ if } S_i \le \tfrac12, \qquad c_i \le S_i^2 \ \text{ if } S_i \ge \tfrac12 . \tag{111}$$

For $S \ge \tfrac12$ this is clear from the second bound. For $S \le \tfrac12$ the first bound is at most $S - S^2$ if $\delta \ge S$, and the second one is at most $S - S^2$ if $\delta \le S$. For branches without $U_i$ put $\kappa_i = \mu_i = c_i = 0$.

**The light column is not on these ways.** Put $m_i = \min(\kappa_i, \mu_i)$. Take the mean of two rearrangements: branch 1 costs $\kappa_1$ and branch 2 costs $m_2$, or branch 1 costs $m_1$ and branch 2 costs $\kappa_2$. Each of them sends at most one bundle to $L$. As $\tfrac12(\kappa_i + m_i) = c_i$ and $(y_1 + y_2)^2 \le 2y_1^2 + 2y_2^2$, the mean is at most $f + (c_1 + 2y_1^2) + (c_2 + 2y_2^2)$. We show

$$c_i + 2y_i^2 \le z_i . \tag{112}$$

Then the mean is at most $f + 1 + g \le -g^2 \le 0$.

*Proof of (112).* If $z \le \tfrac12$, then $2z^2 \le z$. If $z > \tfrac12$ and there is no $U$, then $2y^2 \le \tfrac12 < z$. Let there be a $U$, and put $\zeta = z - \tfrac12 \in (0, \tfrac12]$.

* If $U$ is at a position of at least $\tfrac12$, then $S \le \zeta \le \tfrac12$. So $c + 2y^2 \le \zeta - \zeta^2 + \tfrac12 \le z$.
* Otherwise $U$ is the row $J$, and $y = \tfrac12 - \chi$ with $0 < \chi \le \tfrac12$ and $S = \zeta + \chi$. If $S \le \tfrac12$, then

$$S - S^2 + 2y^2 = \tfrac12 + \zeta - \chi + \chi^2 - \zeta^2 - 2\zeta \chi \le \tfrac12 + \zeta = z .$$

If $S \ge \tfrac12$, then $S^2 + 2y^2 = (\zeta + \chi)^2 + 2(\tfrac12 - \chi)^2$ is convex in $\chi$. At $\chi = 0$ it is $\zeta^2 + \tfrac12 \le z$, and at $\chi = \tfrac12$ it is $z^2 \le z$. ∎

**The light column is on the way of one branch.** Let this be branch $i$. So $z_i > \tfrac12$, and $L$ is $U_i$, or a free row that is used after $U_i$, or one of the used rows if there is no $U_i$. Let $j$ be the other branch.

*First rearrangement.* Branch $i$ jumps directly onto $L$, which keeps its bundle, and then uses the free rows up to $J_i$. As in section 4.2 this costs at most 0. Branch $j$ goes its way, and its bundle stays. So the change is at most $(y_i + y_j)^2 + \kappa_j + f$ with $y_i \le \tfrac12$.

* If $z_j \le \tfrac12$, or if there is no $U_j$, the change is at most $1 + f < 0$.
* Otherwise put $\zeta = z_j - \tfrac12$. As $z_i > \tfrac12$ and $z_i + z_j = 1 + g$, we have $0 < \zeta < g$. Write $S = S_j$. Then $\kappa_j \le S^2 + S$. If $U_j$ is at a position of at least $\tfrac12$, then $S \le \zeta$, and the change is at most $1 + \zeta + \zeta^2 + f < 0$. If $U_j$ is at the position $y_j = \tfrac12 - \chi$ with $\chi > 0$, then $S = \zeta + \chi$. If in addition $S \le \tfrac12$, the change is at most

$$(1-\chi)^2 + S + S^2 + f = 1 + \zeta + \zeta^2 - \chi + 2\chi^2 + 2\zeta \chi + f = 1 + \zeta + \zeta^2 + \chi(2S - 1) + f < 0 .$$

*Second rearrangement,* for the remaining case $S > \tfrac12$. Here $U_j = J_j$, because $S > \tfrac12 \ge \zeta$. Now branch $i$ does not move, and branch $j$ goes its way and sends its bundle to $L$. By $r_j \le 1$ and $A_j \le 1$ we have

$$\mu_j \le S^2 - 2SA_j + 2A_j - 1 = S^2 - 1 + 2A_j(1 - S) \le (1-S)^2 \le \tfrac14 .$$

The triple has the deviation $z_i + z_j - S = 1 + g - S < \tfrac12 + g$. So the change is at most $\tfrac14 + (\tfrac12 + g)^2 + f \le -\tfrac12 < 0$.

So in all cases there is a rearrangement with change at most 0 at $D = 1$. By (104) this is a contradiction. This proves Theorem Z1. ∎

## 5. Proof of Theorems Z2 and Z3

The idea is this. We run along the chain and choose the jumps such that they are cheap. This may cost a little. Then we send two, three or four single small jobs to the machine of $h$, which has room. Which jobs we send is decided *at random*, with suitable probabilities. We show that the expected change is at most 0. So some choice has a change of at most 0.

The letters of section 4 do not keep their meaning. Only the letters of sections 2 and 3 do.

### 5.1 The unit and the numbers

We prove both theorems together. Let $c = p/C$, where $c = 1/3$ for Theorem Z2. We choose the unit such that $\omega(c)\ C = 1$. Put

$$D_0 = \Lambda(c)\ C = p - 1, \qquad K = C - 3p \ge 0 .$$

From $\Lambda(c)\ C = \frac{p}{2} + \frac{K^2}{2p} = p - 1$ we get $p^2 - 2p = K^2$. So

$$p = 1 + \sqrt{1 + K^2} \ge 2, \qquad D_0^2 = 1 + K^2, \qquad D_0 \ge 1 . \tag{113}$$

We have $K = (1 - 3c)/\omega(c)$. This is 0 for $c = 1/3$ and $3/4$ for $c = 3/10$. It decreases in $c$, because $1 - 3c$ decreases and $\omega(c) = 3 - 4c - \frac{1}{2c}$ increases for these $c$. So $0 \le K \le \tfrac34$. For $c = 1/3$ the unit is $C/6$, and $C = 6$, $p = 2$, $D_0 = 1$.

We suppose $X > (1 + \Lambda(c))\ C$, that is, $D > D_0$, and derive a contradiction. Then $\lambda = p - D < 1$. Let $\rho$ be the largest size that is allowed for small jobs on exposed columns. We also fix three more numbers, which are used later.

| | $\rho$ | $\beta$ | $\theta = 2\rho/3$ | $\varepsilon = \rho/3$ |
|---|---|---|---|---|
| Theorem Z2 | $1/2$ | $1/2$ | $1/3$ | $1/6$ |
| Theorem Z3 | $1/4$ | $0.3819$ | $1/6$ | $1/12$ |

In Theorem Z2 this is right because $C/12 = \tfrac12 \cdot C/6$.

**The Chain Lemma applies.** Let $T$ be an exposed column of deviation $e$. Suppose its small jobs have total size at least $p$. Add them one at a time. Some job $r$ raises the total from a number below $p$ to a number of at least $p$. By (101) the total before is at most $\lambda + e$. So $r \ge p - \lambda - e = D - e$. By (102) $r > e$. So $2r > D > 1$, and $r > \tfrac12 \ge \rho$, a contradiction.

So we have a chain. All chain columns are exposed, so all their small jobs are at most $\rho$. All holes and all own steps are at most $\lambda < 1$.

*From now on all changes are computed with* $D_0$ *in place of* $D$. So the machine of $h$ has the deviation $D_0 - p = -1$ before small jobs are put on it. At most three jobs (Theorem Z2) or four jobs (Theorem Z3) will go to this machine. Their total size is at most $\tfrac32$ or at most 1, and this is smaller than $p$. So by (104) it is enough to find a rearrangement with change at most 0.

Taking $p$ off $P$ changes the sum of squares by $(-1)^2 - D_0^2 = -K^2$. The triple has the deviation $q$. We count these two parts together as $q^2 - K^2$. The old column $T_0$ and the rows are counted separately.

### 5.2 The cost of one step

**Lemma Z5.** A row with hole $A$ and at least one small job receives a loose job by a jump of length $S > 0$. Let $e$ be its old deviation and $r$ its largest small job. Then the small jobs of the row can be placed on the row and on pads such that the following holds, with two numbers $f$ and $y \le r$. The sum of squares of the row and the pads changes by $f$. If afterwards the job $r$ is moved to the machine of $h$, and jobs of total size $z$ were moved there before, then the sum of squares changes further by exactly

$$-2r(1 - r + y) + 2rz . \tag{114}$$

One of the following two cases holds.

* **(Keep)** We have $S + e \le r$ and $y = S + e$ and $f = S(2y - S)$.
* **(Pad)** We have $S + e > r$ and $y = r$ and $f \le B$, where $B = B(S, r)$ is given by the following table.

| | $S \le r$ | $S \ge r$ |
|---|---|---|
| any jump | $B = S(2r - S)$ | $B = S^2$ |
| own step, $S \le A$ | $B = S(2r - S)$ | $B = Sr + \tfrac14 r^2$ |

For an own step with $r < S < 2r$ we also have $f \le Sr + (S - r)(2r - S)$ in case (Pad).

Finally, let $S \ge r$. Then the number $S(2r - S)$ is at most $Sr$. So it is at most $B$, and for $r < S < 2r$ it is at most $Sr + (S-r)(2r-S)$. (We need this because case (Keep) is possible with $S \ge r$, if $e \le 0$.)

*Proof.* *Case (Keep).* All small jobs stay on the row. Its deviation changes from $e$ to $y = S + e$. So $f = y^2 - (y - S)^2 = S(2y - S)$. Moving $r$ away from the row later changes $y^2$ to $(y - r)^2$. On the machine of $h$ it changes $(z-1)^2$ to $(z - 1 + r)^2$. The sum of these two changes is $r^2 - 2ry + r^2 + 2r(z-1)$, which is (114).

*Case (Pad).* Here $S + e > r$. We put $r$ on a pad. So (114) holds with $y = r$: taking $r$ off the pad changes the sum of squares by $-r^2$, and on the machine of $h$ it changes it by $r^2 + 2r(z-1)$.

*Any jump.* Only $r$ goes to a pad. The row gets the deviation $S + e - r$. So

$$f = r^2 + (S + e - r)^2 - e^2 = S^2 + 2(r - e)(r - S) .$$

By (102) $e < r$. If $S \ge r$, then $f \le S^2$. If $S \le r$, we use $r - e < S$. Then $f \le S^2 + 2S(r - S) = S(2r - S)$.

*Own step, so* $S \le A$. Put the small jobs on separate pads, one at a time and always the largest one that is left, as long as this job is smaller than the present deviation of the row. Putting a job $r'$ on a pad while the row has the deviation $e' > r'$ changes the sum of squares by $(e' - r')^2 + r'^2 - e'^2 = 2r'(r' - e') < 0$. The first job is $r$, because $S + e > r$. So the change is at most the one that we computed for a jump. This proves the bound for $S \le r$.

Let $e''$ be the deviation of the row at the end. It is positive, because every moved job was smaller than the deviation. So some small job is left: without small jobs the deviation would be $S - A \le 0$. The process stopped, so the largest job that is left is at least $e''$. Hence $0 < e'' \le r$. The jobs on the pads have total size $S + e - e''$, and each is at most $r$. So

$$f \le r(S + e - e'') + e''^2 - e^2 = Sr + (e - e'')(r - e - e'') .$$

The last product is convex in $e''$. At $e'' = 0$ and at $e'' = r$ it is $e(r - e) \le \tfrac14 r^2$. So $f \le Sr + \tfrac14 r^2$.

*The sharper bound for an own step.* Let $S = r + w$ with $0 < w < r$. We have to show $f \le r^2 + 2rw - w^2$. After $r$ has been put on a pad, the row has the deviation $e + w > 0$. As above, a small job is left. Let $r_2$ be the largest one. So $e < r_2 \le r$.

If $r_2 \ge e + w$, the process stops. Then $f = r^2 + (e+w)^2 - e^2 = r^2 + w^2 + 2ew$ and $e \le r - w$. So $f \le r^2 + w^2 + 2w(r - w)$, as claimed.

If $r_2 < e + w$, then $r_2$ goes to a pad, too. Further pads only lower the cost. So

$$f \le r^2 + w^2 + 2ew + 2r_2(r_2 - e - w) .$$

The right side is convex in $r_2$, and $e < r_2 \le \min(r, e + w)$. At $r_2 = e$ it is $r^2 + w^2$, which is less than $r^2 + 2rw - w^2$. If $e \le r - w$, the other end is $r_2 = e + w$, and the value is $r^2 + w^2 + 2ew \le r^2 + 2rw - w^2$. If $e > r - w$, the other end is $r_2 = r$. The value is $3r^2 + w^2 - 2rw - 2e(r - w) \le 3r^2 + w^2 - 2rw - 2(r-w)^2 = r^2 + 2rw - w^2$.

*The last statement* is clear, because $Sr \le S^2$ for $S \ge r$. ∎

**Null steps.** If the row has no small job and receives its own step $S \le A$, then the change is $(S-A)^2 - A^2 \le 0$. If a row has small jobs and $f \le 0$, we will not send any job of it to the machine of $h$. In both cases we call the step a *null step* and put $f = r = y = 0$. So we replace a change that is at most 0 by 0. For all other steps $f > 0$. So in case (Keep) $y > S/2 > 0$.

**The first column.** We look at $T_0$. Let $a$ be its hole and $v$ the total size of its small jobs, and let $e = v - a$. Its small jobs go to separate pads. The change is $f = \sum r_i^2 - e^2$, where the $r_i$ are its small jobs. (The triple is counted elsewhere.) We count $T_0$ as a step of length $S = a$ with $y = r$, where $r$ is its largest small job. Then (114) holds as in case (Pad). If $T_0$ has no small job, or if $f \le 0$, it is a null step. Otherwise $f \le B$ with the bound $B$ for own steps, for these reasons.

* We have $f \le rv - e^2 = ra + e(r - e) \le ra + \tfrac14 r^2$.
* If $T_0$ has exactly one small job, then $f = r^2 - (r - a)^2 = a(2r - a)$. This is the bound for $a \le r$.
* If $T_0$ has at least two small jobs, one of them other than $r$ is larger than $e$, by (102). So $v > r + e$ and $a > r$.

### 5.3 The stop rule and the path

**Stop rule.** If all rows of both branches are used, $|q| \le K$ by (105). If then $q \ge 0$, we keep all rows. Otherwise we take away rows, always the last one of a branch, until $q \ge 0$ for the first time. This happens, because without any rows $q = p - a > 0$. Let $q_1 \ge 0$ be the value without the last row that we took away, and let $q_2 < 0$ be the value with it. So $-K \le q_2$. If $q_1 \le K$, we leave this row away, and $q = q_1$. If $q_1 > K$, we keep it, and $q = q_2$. In this last case the own step of the row is $q_1 - q_2 < 1$, so $|q_2| < 1 - K$.

So in all cases $q^2 \le K^2$. Each row lowers $q$ by its own step. So the own steps of all rows that are kept and the number $a$ have the sum $p - q$. It satisfies

$$p - q \ \le\ 1 + \sqrt{1 + K^2} + \max(0, \min(K, 1 - K)) . \tag{115}$$

For $K \le \tfrac12$ the right side is $1 + \sqrt{1+K^2} + K$, which increases in $K$. For $\tfrac12 \le K \le \tfrac34$ it is $2 + \sqrt{1 + K^2} - K$, which decreases. So it is at most its value at $K = \tfrac12$, which is $\tfrac12(3 + \sqrt5) = 2.61803\dots$ This is smaller than $1/0.3819 = 2.61848\dots$ In Theorem Z2 we have $K = 0$. So $q = 0$, and the sum is $p = 2$. So in both theorems:

$$p - q \le 1/\beta, \quad \text{and in Theorem Z2 } \ p - q = 1/\beta = 2 . \tag{116}$$

**Path.** Consider one branch with its rows $1, \dots, N$ that were kept. We decide which rows are used and by which jumps. We go *backwards*, from the last row. Suppose that row $j$ must be used. The possible starting points of a jump onto it are the cores $u_0, \dots, u_{j-1}$. The *distance* of $u_i$ is $u_i - u_j$. Let $r$ be the largest small job of row $j$. We call an own step of length $s$ *cheap* if the change $f$ of Lemma Z5 for this own step is at most $\theta s$. Null steps are cheap.

* **(a)** If the own step $s_j$ is cheap, or if $s_j \ge \theta$, use the own step. Continue with row $j - 1$.
* **(b)** Otherwise $f > \theta s_j$ and $s_j < \theta$. In all cases of Lemma Z5 $f \le 2r s_j$, so $r > \theta/2 = \varepsilon$. If some starting point $u_i$ has a distance between $r - \varepsilon$ and $r + \varepsilon$ (both included), jump from it. We call this a *window jump*. Continue with row $i$.
* **(c)** Otherwise $s_j$, which is the distance of $u_{j-1}$, is not between $r - \varepsilon$ and $r + \varepsilon$. As $s_j < \theta = 2\varepsilon < r + \varepsilon$, we have $s_j < r - \varepsilon$. Among all starting points with a distance below $r - \varepsilon$ take the one that is farthest away. Let it be $u_i$, and let $\tau$ be its distance. Jump from $u_i$. We call this a *short* jump. If $i = 0$, the branch is finished. If $i \ge 1$, then the distance of $u_{i-1}$ is above $r + \varepsilon$. So $s_i > r + \varepsilon - \tau > 2\varepsilon = \theta$. Then use the own step of row $i$, and continue with row $i - 1$. We call the two steps, of lengths $\tau$ and $s_i$, a *pair*.

*Why* $f \le 2rs$ *in (b).* In case (Keep) $f \le 2ys \le 2rs$. In case (Pad) $B \le 2rs$ if $s \le r$, and $sr + \tfrac14 r^2 \le \tfrac54 sr$ if $s \ge r$.

*Window jumps and short jumps are never null steps.* Let $e$ be the old deviation of row $j$. The jump has a length $S \ge s_j$. By the proof of Lemma Z5 it changes the sum of squares by $(S+e)^2 - e^2$ if $S + e \le r$, and by $r^2 + (S+e-r)^2 - e^2$ if $S + e \ge r$. This is continuous in $S$, and it increases as long as $S + e > 0$. Its value at $S = s_j$ is at least the change $f > 0$ of the own step. And $s_j + e > 0$, because $f > 0$ gives $s_j + e = y > s_j/2$ in case (Keep), and $s_j + e > r$ in case (Pad). So the jump has a positive change.

For own steps we place the small jobs as for own steps in Lemma Z5, and for window jumps and short jumps as for any jump. We also count $T_0$, as a step of length $a$. We call it cheap if $f \le \theta a$, and short if it is not cheap and $a < r - \varepsilon$.

Let $S_1, S_2, \dots$ be the lengths of all steps, in both branches and including $T_0$. Let $f_k$, $r_k$ and $y_k$ be the numbers of step $k$. We collect what we need.

**Lemma Z6 (the steps).**

* (a) We have $\sum S_k = p - q \le 1/\beta$, with equality in Theorem Z2. Every $S_k$ is at most 1, and $r_k \le \rho$.
* (b) At most three short steps are not in a pair: one in each branch and $T_0$. In every pair the own step has length $s > r + \varepsilon - \tau > \theta$, where $\tau$ is the length of the short jump and $r$ the largest small job of its row.
* (c) Every step that is neither cheap nor short has $S \ge r - \varepsilon$. Every window jump also has $S \le r + \varepsilon$ and $r > \varepsilon$. Every own step with $S \ge \theta$ has $S \ge r - \varepsilon$.
* (d) If no job is sent to the machine of $h$, the total change is at most $q^2 - K^2 + \sum f_k \le \sum f_k$. If the jobs $r_k$ of a set of different steps are sent there, the change is increased by

$$-\sum_k g_k + 2 \sum_{k < l} r_k r_l, \qquad g_k = 2 r_k (1 - r_k + y_k) ,$$

with the sums over this set.

*Proof.* (a) The jumps that are used in a branch cover exactly the way from $u_0$ to the last core, so their lengths add up to the sum of the own steps of the kept rows. Own steps and $a$ are at most $\lambda < 1$. Window jumps are at most $\rho + \varepsilon \le \tfrac23$, and short jumps are shorter than $\rho$. (b) follows from the rule. (c) Own steps that are not cheap have $S \ge \theta$. For $S \ge \theta$ we have $r - \varepsilon \le \rho - \varepsilon = 2\varepsilon = \theta \le S$. The rest follows from the rule. (d) is (114), used for one job after the other. ∎

### 5.4 Two remarks for the next sections

*Null steps.* For a null step $r_k = 0$ and $f_k = 0$. "Sending the job of a null step" means: do nothing. Then the formula in (d) stays correct.

*Inserting* $y = r$. In the next sections we bound a function of $S, r, y, f$ that increases in $f$. In case (Pad) $y = r$ and $f \le B$. In case (Keep) $y \le r$ and $f = S(2y - S)$. We will see that the function does not decrease if $y$ grows and $f = S(2y-S)$ grows with it. So we can go to $y = r$ and $f = S(2r - S)$. This is the bound $B$ for $S \le r$, and for $S \ge r$ it is at most $B$ by the last statement of Lemma Z5. So *in both cases we may insert* $y = r$ *and* $f = B$.

### 5.5 Theorem Z2, two random jobs

In this section $\rho = \tfrac12$, $\theta = \tfrac13$, $\varepsilon = \tfrac16$ and $\sum S_k = 2$. Put

$$\bar r = \tfrac12 \sum S_k r_k \le \tfrac12 .$$

We treat the case $\bar r \ge \tfrac25$. Number the steps such that $S_1$ is the longest one.

**The random choice.** We choose a random unordered pair of steps $\lbrace k, l \rbrace$. Usually $k \ne l$. We also allow the pair $\lbrace 1, 1 \rbrace$. Let $\pi_{kl} = \pi_{lk}$ be the probability of $\lbrace k, l \rbrace$.

**(117)** The probabilities can be chosen such that

* the expected number of times that $k$ is chosen is $S_k$ for every $k$, where $\lbrace 1, 1 \rbrace$ counts twice for $k = 1$;
* $\pi_{kl} \ge \tfrac12 S_k S_l$ for $k \ne l$;
* $\pi_{11} \le \tfrac14 S_1^2$, and $\pi_{kk} = 0$ for $k \ne 1$.

*Proof.* Start with $\pi_{kl} = \tfrac12 S_k S_l$ for $k \ne l$. Then $k$ is chosen $\tfrac12 S_k (2 - S_k) = S_k - \xi_k$ times on average, with $\xi_k = \tfrac12 S_k^2$. So $\xi_k$ is missing. Let $\xi$ be the sum of all $\xi_k$.

*Let* $\xi_1 \le \tfrac12 \xi$. Take a circle of circumference $\xi$ and divide it into arcs of lengths $\xi_1, \xi_2, \dots$ For $k \ne l$ add to $\pi_{kl}$ the total length of the points of arc $k$ whose antipodal points lie in arc $l$. This is symmetric in $k$ and $l$. Each arc is at most half of the circle. So, except for end points, no arc contains two antipodal points. So $k$ gets exactly $\xi_k$ more.

*Let* $\xi_1 > \tfrac12 \xi$. Add $\xi_l$ to $\pi_{1l}$ for every $l \ne 1$, and put $\pi_{11} = \tfrac12(\xi_1 - (\xi - \xi_1)) \le \tfrac12 \xi_1 = \tfrac14 S_1^2$. The pair $\lbrace 1, 1 \rbrace$ counts twice for the step 1. So every $k$ gets $\xi_k$ more.

The expected numbers add up to $\sum S_k = 2$. So the probabilities add up to 1. ∎

**The expected product.** Let $E_0$ be the expected value of $2 r_k r_l$, where the pair $\lbrace 1, 1 \rbrace$ gives $2r_1^2$. We claim $E_0 \le 2\bar r^2$. Let $M_{kl} = \tfrac12 S_k S_l - \pi_{kl}$ for $k \ne l$, and $M_{kk} = \tfrac12 S_k^2 - 2\pi_{kk}$. Every row of this symmetric matrix has the sum $\tfrac12 S_k \cdot 2 - S_k = 0$, and the entries with $k \ne l$ are at most 0. So

$$2 \bar r^2 - E_0 = \sum_{k,l} M_{kl} r_k r_l = -\tfrac12 \sum_{k \ne l} M_{kl} (r_k - r_l)^2 \ge 0 .$$

**The expected change.** Send the jobs of the two chosen steps to the machine of $h$. If $\lbrace 1, 1 \rbrace$ is chosen, send only the job of step 1. By Lemma Z6 (d) the change for $k \ne l$ is at most $\sum f_i - g_k - g_l + 2 r_k r_l$. For $\lbrace 1, 1 \rbrace$ it is at most $\sum f_i - g_1$. This is larger than $\sum f_i - 2g_1 + 2r_1^2$ by $g_1 - 2r_1^2 = 2r_1(1 - 2r_1 + y_1) \le 2r_1(1 - r_1) \le \tfrac12$. So the expected change is at most

$$\sum f_k - \sum S_k g_k + 2\bar r^2 + \tfrac12 \pi_{11} \ =\ \sum G_k - 2\bar r(1 - \bar r) + \tfrac12 \pi_{11}, \qquad G_k = f_k - S_k g_k + S_k r_k . \tag{118}$$

**(119)** Every step that is not short has $G_k \le \tfrac16 S_k$. Every short step has $G_k \le \tfrac16 S_k + \tfrac{1}{36}$. For the two steps of a pair, the sum of the two numbers $G_k$ is at most $\tfrac16$ of the sum of their lengths.

*Proof.* We have $G = f - 2Sr(1 - r + y) + Sr$. In case (Keep), with $f = S(2y - S)$, the derivative in $y$ is $2S - 2Sr \ge 0$. So by section 5.4 we may insert $y = r$ and $f = B$. Then $G = B - Sr$.

* *Any step with* $r - \tfrac16 \le S \le r$: $G \le S(r - S) \le \tfrac16 S$.
* *Own step or* $T_0$ *with* $S \ge r$: $G \le \tfrac14 r^2 \le \tfrac18 S$.
* *Window jump with* $S \ge r$: $G \le S(S - r) \le \tfrac16 S$.
* *Short step:* $G \le S(r - S) \le S(\tfrac12 - S) = \tfrac16 S + S(\tfrac13 - S) \le \tfrac16 S + \tfrac{1}{36}$.
* *Null step:* $G = 0$.
* *Cheap step with* $S < r - \tfrac16$: Here we do not insert $y = r$. Put $y_0 = \tfrac12(\tfrac13 + S)$. As $r > \tfrac16$ and $S < r - \tfrac16$, we have $y_0 < \tfrac12(r + \tfrac16) < r$. In case (Keep) $S(2y - S) = f \le \tfrac13 S$ gives $y \le y_0$. So we can raise $y$ to $y_0$ and $f$ to $\tfrac13 S$. In case (Pad) $y = r > y_0$. For fixed $f$ the number $G$ decreases in $y$, so we can lower $y$ to $y_0$ and raise $f$ to $\tfrac13 S$. In both cases

$$G \le \tfrac13 S - Sr(1 - 2r + 2y_0) = S\left(\tfrac13 - \tfrac43 r + 2r^2 - rS\right) \le \tfrac16 S .$$

The last inequality holds because $2r^2 - \tfrac43 r + \tfrac16 = 2(r - \tfrac16)(r - \tfrac12) \le 0$.

*Pairs.* Let the short jump have length $\tau$ and job $r$, and let the own step have length $s$ and job $r'$. Put $\chi = r - \tfrac16 - \tau > 0$. Then $\tau + \chi = r - \tfrac16 \le \tfrac13$, and $s > r + \tfrac16 - \tau = \tfrac13 + \chi$. The short step has $G \le \tau(r - \tau) = \tfrac16 \tau + \tau \chi$. So we have to show that the own step has $G \le \tfrac16 s - \tau \chi$. We have $\tau \chi \le \chi(\tfrac13 - \chi) \le \tfrac{1}{36}$.

* If the own step is a null step, this holds, because $\tfrac16 s > \tfrac{1}{18}$.
* If $s \le r'$, then $G - \tfrac16 s \le s(\tfrac12 - s) - \tfrac16 s = -s(s - \tfrac13) \le -(\tfrac13 + \chi)\chi \le -\tau \chi$.
* Let $s > r'$. We claim $G \le \min(\tfrac18 s^2, \tfrac{1}{16})$. The bound $\tfrac1{16}$ follows from $G \le \tfrac14 r'^2$. If $s \ge 2r'$, then also $\tfrac14 r'^2 \le \tfrac{1}{16} s^2$. If $r' < s < 2r'$, put $w = s - r'$. The sharper bound in Lemma Z5 also holds after inserting $y = r'$ in case (Keep), by the last statement of this lemma. So $G \le w(r' - w) = w(s - 2w) \le \tfrac18 s^2$. This proves the claim. It remains to show $\min(\tfrac18 s^2, \tfrac1{16}) - \tfrac16 s + \tau \chi \le 0$.
  * If $s \le \tfrac12$, then $\chi < s - \tfrac13 \le \tfrac16$, and $\tau \chi \le \chi(\tfrac13 - \chi) \le (s - \tfrac13)(\tfrac23 - s)$. And $\tfrac18 s^2 - \tfrac16 s + (s - \tfrac13)(\tfrac23 - s) = -\tfrac78 s^2 + \tfrac56 s - \tfrac29$ is negative for all $s$.
  * If $\tfrac12 \le s \le \tfrac23$, we use $\tau \chi \le \tfrac1{36}$. The function $\tfrac18 s^2 - \tfrac16 s + \tfrac{1}{36}$ is convex and negative at $\tfrac12$ and at $\tfrac23$.
  * If $s \ge \tfrac23$, then $\tfrac{1}{16} - \tfrac16 s + \tfrac{1}{36} < 0$. ∎

**The sum.** By Lemma Z6 (b) at most three short steps are not in a pair. So (119) gives $\sum G_k \le \tfrac16 \cdot 2 + \tfrac{3}{36} = \tfrac{5}{12}$. We show

$$\sum G_k + \tfrac12 \pi_{11} \le 0.48 . \tag{120}$$

* If $S_1 \le 0.711$, then $\tfrac12 \pi_{11} \le \tfrac18 S_1^2 \le 0.0633$, and $\tfrac{5}{12} + 0.0633 < 0.48$.
* Let $S_1 > 0.711$. Window jumps are at most $\tfrac23$ and short jumps are below $\tfrac12$. So step 1 is an own step or $T_0$. As $S_1 > \tfrac12 \ge r_1$, we have $G_1 \le \tfrac14 r_1^2 \le \tfrac{1}{16}$. So $G_1 + \tfrac12 \pi_{11} - \tfrac16 S_1 \le \tfrac1{16} - \tfrac16 S_1 + \tfrac18 S_1^2$. This is convex in $S_1$, and at $0.711$ and at $1$ it is at most $0.0209$. If step 1 is not in a pair, the sum in (120) is at most $\tfrac{5}{12} + 0.0209$. If step 1 is in a pair, we do not use the bound for the pair. For the short step of this pair we use its own bound, with the excess $\tfrac1{36}$. Then the sum is at most $\tfrac{5}{12} + \tfrac{1}{36} + 0.0209 < 0.466$.

For $\tfrac25 \le \bar r \le \tfrac12$ we have $2\bar r(1 - \bar r) \ge 2 \cdot \tfrac25 \cdot \tfrac35 = 0.48$. So by (118) and (120) the expected change is at most 0. This settles Theorem Z2 if $\bar r \ge \tfrac25$.

### 5.6 Three or four random jobs

Now we treat Theorem Z2 with $\bar r \le \tfrac25$, and Theorem Z3. Put

$$\bar r = \beta \sum S_k r_k .$$

(For Theorem Z2 this is the same number as in section 5.5.) By Lemma Z6 (a) $\beta \sum S_k \le 1$, so $\bar r \le \rho$.

**The random choice.** Let $n$ be 3 or 4. We draw $n$ times, independently. In each draw we get the step $k$ with probability $\beta S_k$, and nothing with the remaining probability. Then we send the jobs of all *different* steps that we got to the machine of $h$.

**The expected change.** If all draws give different steps, the change is at most $\sum f_k + \Phi$, where $\Phi$ is the sum of $-g_k$ over the $n$ draws plus the sum of $2 r_k r_l$ over the pairs of draws. (A draw that gives nothing counts with $r = g = 0$.) The expected value of $\Phi$ is

$$-n\beta \sum S_k g_k + n(n-1)\ \bar r^2 .$$

If a step is drawn more than once, $\Phi$ is not right, and we need a correction. Put $b_k = g_k - 2r_k^2 = 2r_k(1 - 2r_k + y_k) \ge 0$.

*The correction for* $n = 3$. If $k$ is drawn twice and the third draw gives $l \ne k$ (or nothing), the true number is $-g_k - g_l + 2r_k r_l$, and $\Phi = -2g_k - g_l + 2r_k^2 + 4r_k r_l$. The difference is $b_k - 2r_k r_l$. If $k$ is drawn three times, the difference is $-g_k - (-3g_k + 6r_k^2) = 2g_k - 6r_k^2 = 3(b_k - 2r_k^2) + (6r_k^2 - g_k)$. Let $\varphi_k = \beta S_k$. The expected correction for the step $k$ is

$$3\varphi_k^2 \sum_{l \ne k} \varphi_l (b_k - 2r_k r_l) + \varphi_k^3 \left(3(b_k - 2r_k^2) + 6r_k^2 - g_k\right) .$$

Here "nothing" is included in the sum, with $r_l = 0$. The first part of the last bracket is exactly what is missing for $l = k$ in the sum. So the correction is $3\varphi_k^2(b_k - 2r_k \bar r) + \varphi_k^3(6r_k^2 - g_k)$.

*The correction for* $n = 4$. Suppose $k$ is drawn $j_k$ times. Then the true number minus $\Phi$ is at most $\sum_k \left((j_k - 1) g_k - j_k(j_k - 1) r_k^2\right)$ over the steps with $j_k \ge 1$. (The products $r_k r_l$ with $k \ne l$ occur in $\Phi$ at least as often as in the true number.) For $j_k \ge 2$ the $k$-th term is $(j_k - 1)(g_k - j_k r_k^2) \le (j_k - 1) b_k \le \tfrac12 j_k(j_k - 1)\ b_k$. The expected value of $\tfrac12 j_k(j_k - 1)$, the number of pairs of draws that both give $k$, is $6\varphi_k^2$.

So the expected change is at most $\sum E_k + n(n-1)\ \bar r^2$ with

$$E = f - 3\beta S g + 3\beta^2 S^2 (b - 2r\bar r) + \beta^3 S^3 \max(0, 6r^2 - g) \qquad (n = 3), \tag{121}$$

$$E = f - 4\beta S g + 6\beta^2 S^2 b \qquad (n = 4), \tag{122}$$

where $g = 2r(1 - r + y)$ and $b = g - 2r^2$.

**The table.** In each line the numbers $n, r_0, \alpha, \eta, \sigma$ are used if $\bar r$ lies in the given range.

| line | theorem | range of $\bar r$ | $n$ | $r_0$ | $\alpha$ | $\eta$ | $\sigma$ |
|---|---|---|---|---|---|---|---|
| P1 | Z2 | $0$ to $1/6$ | 3 | $0$ | $0$ | $-1/2$ | $0$ |
| P2 | Z2 | $1/6$ to $9/25$ | 3 | $1/6$ | $7/50$ | $-3/2$ | $1/200$ |
| P3 | Z2 | $9/25$ to $2/5$ | 3 | $1/4$ | $37/200$ | $-17/10$ | $9/1000$ |
| Q1 | Z3 | $0$ to $0.067$ | 3 | $0$ | $0$ | $-0.157$ | $0$ |
| Q2 | Z3 | $0.067$ to $0.0963$ | 4 | not used | $0.0148$ | $-0.6$ | $0.00005$ |
| Q3 | Z3 | $0.0963$ to $1/4$ | 3 | $0.0963$ | $0.0605$ | $-0.88$ | $0.0024$ |

**Lemma Z7.** Let $\bar r$ lie in the range of a line of the table. Then

* every short step satisfies $E \le \alpha S + \eta S r + \sigma$;
* every own step of a row with $S \ge \theta$ satisfies $E \le \alpha S + \eta S r - \sigma$;
* every other step satisfies $E \le \alpha S + \eta S r$.

*End of the proof of the theorems.* In a pair the excess $\sigma$ of the short step and $-\sigma$ of the own step cancel. At most three short steps are not in a pair. With $\sum S_k \le 1/\beta$, $\alpha \ge 0$ and $\sum S_k r_k = \bar r/\beta$ the expected change is at most

$$\frac{\alpha}{\beta} + 3\sigma + \frac{\eta\ \bar r}{\beta} + n(n-1)\ \bar r^2 . \tag{123}$$

This is convex in $\bar r$. At both ends of the range it is at most 0, as the next table shows. So some choice has a change of at most 0, a contradiction. The ranges cover $0 \le \bar r \le \tfrac25$ for Theorem Z2 and $0 \le \bar r \le \tfrac14$ for Theorem Z3. Together with section 5.5 this proves both theorems, except that Lemma Z7 is still to be proved.

| line | (123) at the lower end | (123) at the upper end |
|---|---|---|
| P1 | $0$ | $0$ |
| P2 | $-0.0383\dots$ | $-0.0074$ |
| P3 | $-0.0494$ | $-0.0030$ |
| Q1 | $0$ | $-0.00060\dots$ |
| Q2 | $-0.0124\dots$ | $-0.00110\dots$ |
| Q3 | $-0.00064\dots$ | $-0.0354\dots$ |

The margins in the lines Q1 to Q3 are small. So the numbers of the table must be taken exactly as they are printed.

### 5.7 Proof of Lemma Z7

**Monotonicity.** We have $r \le \rho$ and $S \le 1$ and $\beta \le \tfrac12$.

* *The number* $E$ *does not increase in* $\bar r$. So we may replace $\bar r$ by $r_0$, which is at most the lower end of the range.
* *For fixed* $f$ *it does not increase in* $y$. The derivatives of $g$ and $b$ in $y$ are both $2r$. So for $n = 3$ the derivative of $E$ is at most $-6\beta Sr(1 - \beta S) \le 0$. For $n = 4$ it is $-4\beta S r(2 - 3\beta S) \le 0$, because $3\beta < 1.2$ there.
* *In case (Keep) it does not decrease if* $y$ *grows and* $f = S(2y-S)$ *with it.* Now the derivative is larger by $2S$. For $n = 3$ it is at least $2S - 6\beta S r + 6\beta^2S^2r - 2\beta^3S^3r \ge 2S(1 - 3\beta r) > 0$, because $\beta S \le 1$ and $\beta r \le \tfrac14$. For $n = 4$ it is at least $2S(1 - 4\beta r) > 0$, because $\beta r < 0.1$.

**Reduction to two variables.**

*Cheap steps with* $S < r - \varepsilon$. Put $y_0 = \tfrac12(\theta + S)$. As $\theta = 2\varepsilon$ and $r > \varepsilon$, we have $y_0 < \tfrac12(r + \varepsilon) < r$. In case (Keep) $f = S(2y - S) \le \theta S$ gives $y \le y_0$, and we raise $y$ to $y_0$ and $f$ to $\theta S$. In case (Pad) $y = r > y_0$, and we lower $y$ to $y_0$ and raise $f$ to $\theta S$. In both cases $E$ does not decrease. So it is enough to look at $y = y_0$ and $f = \theta S$.

*All other steps that are not null steps.* By section 5.4 we insert $y = r$ and $f = B$.

*Null steps.* Here $E = 0$ and $r = 0$. The claims hold because $\alpha \ge 0$, $\sigma \ge 0$ and $\alpha\theta \ge \sigma$ in every line.

So Lemma Z7 follows from the following inequalities for $0 \le S \le 1$ and $0 \le r \le \rho$, where $E$ is taken with $r_0$ in place of $\bar r$.

| step | domain | $y$ | $f$ | claim |
|---|---|---|---|---|
| cheap | $\tfrac12(\theta + S) \le r$ | $\tfrac12(\theta + S)$ | $\theta S$ | $E \le \alpha S + \eta Sr$ |
| any | $r - \varepsilon \le S \le r$ | $r$ | $S(2r - S)$ | $E \le \alpha S + \eta Sr$ |
| own step or $T_0$ | $S \ge r$ | $r$ | $Sr + \tfrac14r^2$ | $E \le \alpha S + \eta Sr$ |
| window jump | $r \le S \le r + \varepsilon$ and $r \ge \varepsilon$ | $r$ | $S^2$ | $E \le \alpha S + \eta Sr$ |
| short | $S \le r - \varepsilon$ | $r$ | $S(2r - S)$ | $E \le \alpha S + \eta Sr + \sigma$ |
| long own step | $\theta \le S \le r$ | $r$ | $S(2r-S)$ | $E \le \alpha S + \eta Sr - \sigma$ |
| long own step | $S \ge \theta$ and $S \ge r$ | $r$ | $Sr + \tfrac14r^2$ | $E \le \alpha S + \eta Sr - \sigma$ |

Every step that is not a null step is in one of these domains, by Lemma Z6 (c).

**The program proves these inequalities.** In (121) the maximum of 0 and $6r^2 - g$ gives two cases, without and with the last term. So each claim says that one or two polynomials in $S$ and $r$ are at most 0 on a convex polygon. The program [`check_third_job.py`](check_third_job.py) cuts the polygon into triangles. On a triangle with the corners $Q_1, Q_2, Q_3$ every point is $t_1Q_1 + t_2Q_2 + t_3Q_3$ with $t_i \ge 0$ and $t_1 + t_2 + t_3 = 1$. A polynomial of degree at most $k$ can be written there as

$$\sum_{i_1 + i_2 + i_3 = k} c_{i_1 i_2 i_3}\ \frac{k!}{i_1!\ i_2!\ i_3!}\ t_1^{i_1} t_2^{i_2} t_3^{i_3} .$$

The factors after the numbers $c_{i_1 i_2 i_3}$ (the Bernstein coefficients) are at least 0 and add up to $(t_1 + t_2 + t_3)^k = 1$. So the polynomial is at most the largest coefficient. If this number is at most 0, the triangle is done. Otherwise the program divides the triangle and goes on. All numbers are fractions of integers. At most 21 triangles are needed for each claim in each of the lines P1 to Q3. This proves Lemma Z7 and Theorems Z2 and Z3. ∎

## 6. What is missing

* **High loads on all machines.** Suppose $X > 7C/6$ and all loads are above $11C/12$. This is the main gap for $p = C/3$. Then some exposed machine has a job between $C/12$ and $C/3$, by Theorem Z2. Our proof of Theorem Z1 needs $d \ge C/12$ in several places: for Theorem S of TWO_JOBS.md, for $S^2 - 2Sd \le 0$ for jumps of length up to $C/6$, and in Lemma Z4.
* **Other values of the smaller job.** The proof of Theorem Z1 uses that the chain ends exactly at $C/3$. We have no such proof for $p < C/3$.
* **All instances.** Nothing here gives a bound below $29/24$ for all instances. The 7/6 question is open.

## 7. What was checked, and how

**The program.** Run

```sh
python -I check_third_job.py
```

It needs Python 3.8 or newer and only the standard library. It computes with exact fractions and takes less than a minute. The last line should be `All checks passed.`

* *Part 1 is a part of the proofs of Theorems Z2 and Z3.* It proves the inequalities of section 5.7, and it checks the values of (123), the inequality $\tfrac12(3 + \sqrt5) \le 1/\beta$ and the numbers in section 5.5.
* *Part 2 is only a test of Theorem Z1.* It builds 20,000 random chains that have the properties used in section 4, carries out the rearrangements of sections 4.3 to 4.7 with the true loads at $D = 1$, and checks that the best one has a change of at most 0.
* *Part 3 is only a test of Theorems Z2 and Z3.* It builds 2,000 random chains with single small jobs, follows the rules of section 5 and computes the exact expected change. It is never positive.

The chains in parts 2 and 3 are abstract. They are not parts of least-squares schedules that were solved. So these parts test the rearrangements and not the theorems. The tests can fail. We changed the program in three ways: without the bound of Lemma Z4, with $d = C/24$ in place of $d \ge C/12$, and with small jobs that are larger by half in Theorem Z2. Each time it found a chain for which the best change, or the expected change, is positive. In part 1, slightly stronger numbers in the table are refuted.

**The written proofs.** AI referees re-derived the proofs of all three theorems line by line from the working notes on which this text is based, and wrote separate programs, which are not included here. For Theorem Z1 two referees did this, and for Theorems Z2 and Z3 one. They found no error in the theorems. For Theorems Z2 and Z3 the referee found two small cases that the working notes had left out. They are filled here: case (Keep) with $S \ge r$ in Lemma Z5, and the case that the longest step is in a pair in the proof of (120). The text itself was written afterwards. In it Theorems Z2 and Z3 are proved together, which changed the order of the argument. Another AI referee then checked this text line by line, with separate programs for the rearrangements, for the weights in Lemma Z4 and for Lemma Z7. This referee found no error in the theorems and filled one small gap: window jumps and short jumps are never null steps (section 5.3). No human expert has checked the proofs.

**What comes from elsewhere.** Theorem Z1 depends on Theorem S and Corollary E1 of TWO_JOBS.md. Theorems Z2 and Z3 depend on Lemma C of SMALL_JOBS.md. All three depend on facts (101) and (102) and on the Pad Lemma.

## 8. Credits

* Akaki Mamageishvili and Paolo Penna found the family with ratio tending to $7/6$ and proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). It is not used here.
* Theorem Z1 uses Theorem S of [TWO_JOBS.md](TWO_JOBS.md). Some steps of its proof were already in Lean code of PythonProgrammer77 ([pull request 422963](https://github.com/lefttosolve2/open-math-agents/pull/422963)), which builds on a reduction by nikcron ([pull request 422792](https://github.com/lefttosolve2/open-math-agents/pull/422792)). See the credits there.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) explains why rearrangements of a bounded number of machines cannot give $7/6$ in general. The chains used here have no bound on the number of machines.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
