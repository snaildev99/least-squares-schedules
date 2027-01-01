# Least-squares schedules: below 29/24 unless the busiest machine has two jobs above a third

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. The theorem is computer-assisted: its lemmas are proved by hand, and the rest of the proof is a long finite check, done by the program in the folder [`below-29-24`](below-29-24). Nothing in this note is formally proved in Lean.

**The 7/6 question is still open.** This note proves the bound $2899/2400 = 1.20791\dots$ for a large class of instances, for every number of machines. This is above $7/6 = 1.1666\dots$ The note gives no new bound for all instances.

This is a continuation of [PROOF.md](PROOF.md), which we call *the first note*. The question, its history and the definitions are explained there. All lemmas that we need are proved here again, so the proof of the theorem can be read on its own. Only the corollary in section 1 uses another note, [BIG_JOBS.md](BIG_JOBS.md).

## 1. Results

Finitely many jobs are put on $m$ identical machines. The *load* of a machine is the total size of its jobs, and the *makespan* of a schedule is its largest load. $C$ is the best (smallest possible) makespan. $x$ is a *least-squares schedule*, that is, a schedule whose sum of squared loads is as small as possible. $X$ is the makespan of $x$. The conjecture is $X \le 7C/6$.

All results hold for every number $m$ of machines and for all positive real job sizes.

### The easiest statement

Suppose that a busiest machine of $x$ has a job of size at most $C/3$. Then $X < 1.208\ C$.

Nothing is assumed about the other jobs or the other machines. So a least-squares schedule can finish 20.8 percent later than the best schedule, or even later, only if every job on every busiest machine is larger than a third of the best makespan.

### The theorem

**Theorem V (computer-assisted).** Let $P$ be a machine of load $X$ in $x$. Suppose that one of the following two conditions holds.

* $P$ has three or more jobs.
* $P$ has exactly two jobs, and the smaller one is at most $C/3$.

Then

$$X \le \tfrac{2899}{2400}\ C = 1.20791\dots C .$$

If several machines have load $X$, we may take any of them as $P$.

**An equivalent statement.** If $X > \tfrac{2899}{2400} C$, then every machine of load $X$ has exactly two jobs, and both are larger than $C/3$.

*Why this is equivalent.* A machine with one job has load at most $C$, because this job fits on a machine of a best schedule. So if $X > C$, every machine of load $X$ has at least two jobs. ∎

The number $2899/2400$ is just below $29/24 = 2900/2400$.

### Together with BIG_JOBS.md

Theorems B2 and B3 of [BIG_JOBS.md](BIG_JOBS.md) treat the case that the smallest job $p$ of a busiest machine is larger than $C/3$. They give $X < 29C/24$ for $C/3 < p < 5C/12$, and $X \le 4639C/3840 < 29C/24$ for $775C/1536 < p \le 3325C/6144$.

**Corollary.** If $X \ge \tfrac{29}{24} C$, then every machine of load $X$ has exactly two jobs, and the smaller one, $p$, satisfies

$$\tfrac{5}{12} C \le p \le \tfrac{775}{1536} C \qquad \text{or} \qquad p > \tfrac{3325}{6144} C .$$

*Proof.* As $29/24 > 2899/2400$, Theorem V shows that the machine has exactly two jobs, both larger than $C/3$. Theorems B2 and B3 exclude the other values of $p$. ∎

In decimals the two ranges are $0.41666\dots C \le p \le 0.50455\dots C$ and $p > 0.54117\dots C$. With the results of these notes, a bound below $29/24$ for *all* instances is missing only there.

### What is new, and what is not

An anonymous, computer-assisted preprint that is not peer reviewed ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)) gives $X \le 29C/24$ for all instances. We have not checked it and do not use it. **If it is correct, Theorem V lowers the bound only by $1/2400$, and only for the class in the theorem.** As a number this is a very small improvement. The value of this note is a different one: it gives a separate proof, which does not use the preprint, for a large class of instances, and its number is a little better than $29/24$.

For parts of the class, other notes in this folder give better numbers.

| busiest machine | better bound | where |
|---|---|---|
| six or more jobs | $7C/6$ | Theorem P in [PEAKS.md](PEAKS.md) |
| five jobs | $85C/72 = 1.1805\dots C$ | Theorem P in PEAKS.md |
| four jobs | $6C/5$ | Theorem P in PEAKS.md |
| three jobs | $577C/480 = 1.20208\dots C$ | Theorem T1 in [THREE_JOBS.md](THREE_JOBS.md) |
| two jobs, $2C/7 < p \le C/3$ | $1.205\ C$ | Theorem Y in [MEDIUM_JOBS.md](MEDIUM_JOBS.md) |
| two jobs, $p \le 499C/2400$ | $C + p$ | easy: $p > X - C$ if $X > C$ (fact (2) of the first note) |

So compared with these notes, **the new part is mainly the case of two jobs with $\tfrac{499}{2400} C < p \le \tfrac{2}{7} C$.** In decimals this is $0.2079\dots C < p \le 0.2857\dots C$. In the other cases Theorem V is a second proof of a weaker bound, by another method.

Under extra conditions on the other machines or jobs there are better bounds for two jobs too. See [SMALL_JOBS.md](SMALL_JOBS.md), [SHARP_SMALL_JOBS.md](SHARP_SMALL_JOBS.md), [TWO_JOBS.md](TWO_JOBS.md), [TWO_JOBS_MORE.md](TWO_JOBS_MORE.md), [THIRD_JOB.md](THIRD_JOB.md) and [NEAR_THIRD.md](NEAR_THIRD.md).

### What is not proved

* This note does not reach $7/6$ for any part of the class.
* We do not claim that $2899/2400$ is sharp. It is the number for which we made the certificates.
* Nothing here is about a busiest machine with two jobs that are both larger than $C/3$.
* The method compares $x$ only with schedules that differ from it on a few machines. Anders Houlberg's barrier (see section 9) shows that this cannot give $7/6$ in general.

## 2. A smallest counterexample

We write a job and its size with the same letter. For a set $S$ of jobs, $\ell(S)$ is its total size. We put

$$D = \tfrac{499}{2400} .$$

A *counterexample* consists of a number $m$, finitely many jobs, a least-squares schedule $x$ of these jobs on $m$ machines, and a machine $P$ of largest load $X$ in $x$, such that $X > (1+D)\ C$ and one of the following holds.

* (i) $P$ has three or more jobs.
* (ii) $P$ has exactly two jobs, and the smaller one is at most $\tfrac{800}{2899} X$.

If Theorem V is false, there is a counterexample. Indeed, if $P$ has two jobs and the smaller one is at most $C/3$, then it is less than $\tfrac13 \cdot \tfrac{2400}{2899} X = \tfrac{800}{2899} X$. We use a condition with $X$ and not with $C$, because in Lemma V3 below $C$ can change and $X$ does not.

**From now on we assume that there is a counterexample, and we take one with the smallest possible number $m$ of machines.** We call it a *smallest counterexample*. We scale all sizes such that $X = 1 + D$. Then $C < 1$.

We fix a schedule $y$ of all jobs on $m$ machines with makespan $C$. Its machines are called *bins*. So every bin has load less than 1. The machines of $x$ other than $P$ are called *columns*. (In other notes $P$ is also called a column. Here it is not.) We identify a machine with the set of its jobs.

Let $p$ be the smallest job of $P$. Put

$$\lambda = p - D , \qquad h = X - p = 1 - \lambda .$$

So $h$ is the total size of the other jobs of $P$. In case (ii) we have $p \le 800/2400 = 1/3$. In case (i) we have $p \le X/3 = 2899/7200 < 0.403$. So in both cases

$$p < 2D = \tfrac{998}{2400} = 0.4158\dots \tag{401}$$

The *deviation* of a machine is its load minus 1. So $P$ has deviation $D$. The *cost* of a schedule is the sum of the squares of all deviations. For fixed jobs and a fixed number of machines, the cost and the sum of squared loads differ by a constant. So $x$ has the smallest possible cost.

## 3. Six lemmas

**Lemma V1 (what is left is below 1).** Some machine of $x$ has load less than 1. If $T$ is a machine of $x$ and $Z$ is a nonempty subset of $T$, then $\ell(T) - \ell(Z) < 1$. Further

$$D < p , \qquad 0 < \lambda < \tfrac{p}{2} < D . \tag{402}$$

*Proof.* The total size of all jobs is at most $mC < m$. So the least load $t$ of $x$ is less than 1. Let $u$ be a job of $Z$. If $T$ has load $t$, then $\ell(T) - \ell(Z) < t < 1$. Otherwise move $u$ from $T$ to a machine of load $t$. The sum of squared loads changes by $2u(u + t - \ell(T))$. This is not negative, so $\ell(T) - \ell(Z) \le \ell(T) - u \le t < 1$.

For $T = P$ and $Z = \lbrace p \rbrace$ we get $1 + D - p < 1$. So $p > D$ and $\lambda > 0$. By (401), $p/2 < D$. So $\lambda = p - D < p - p/2 = p/2$. ∎

**Lemma V2 (exchange).** Let $c$ be a column of deviation $e$. Let $Q$ be a subset of $P$ and $S$ a subset of $c$, possibly empty, with $\ell(S) < \ell(Q)$. Then

$$\ell(S) \le \ell(Q) - D + e . \tag{403}$$

In particular every column has load at least $h$.

*Proof.* Exchange $Q$ and $S$. This moves the size $g = \ell(Q) - \ell(S) > 0$ from $P$ to $c$. The sum of squared loads changes by $2g(g + (1 + e) - (1 + D))$. This is not negative, so $g \ge D - e$. For $S = \emptyset$ and $Q = \lbrace p \rbrace$ we get $e \ge D - p$, so the load is at least $1 + D - p = h$. ∎

**Lemma V3 (two jobs of a column).** Any two different jobs $u, v$ of the same column satisfy $u + v < 1$.

*Proof.* Let $c$ be the column with $u$ and $v$, and suppose $u + v \ge 1$. Then $u$ and $v$ lie in different bins of $y$, because every bin has load less than 1. Without $u$ and $v$ these two bins have total load at most $2C - 1 < C$. We put what is left of them into one bin. So all jobs other than $u$ and $v$ fit into $m - 1$ bins of load at most $C$. In particular the jobs outside $c$ fit.

Now remove the column $c$ with all its jobs. The rest of $x$ is a schedule of the other jobs on $m - 1$ machines. It is a least-squares schedule of these jobs, because a better one together with $c$ would be better than $x$. It still contains $P$, because $P$ is not a column, and its largest load is still $X$. The best makespan of the remaining jobs on $m - 1$ machines is at most $C$, so $X$ is still more than $1 + D$ times this makespan. Conditions (i) and (ii) depend only on $P$ and $X$, so the one that holds still holds. So we have a counterexample with $m - 1$ machines. This contradicts the choice of $m$. ∎

**Lemma V4 (pads).** Add $k$ machines and $k$ jobs of size 1, and put each new job alone on a new machine. Together with $x$ this is a least-squares schedule of the larger instance. So a rearrangement of the jobs of $P$, of some columns and of some new machines over the same machines never makes the cost smaller.

*Proof.* We add the new machines one at a time. In each step we use only two things: the old schedule is a least-squares schedule on $n$ machines, and the total size of the old jobs is at most $n$. Both hold for $x$ with $n = m$. After the step the total size is at most $n + 1$, so the next step is possible.

Take any schedule of the larger instance on $n + 1$ machines. Let $S$ be the set of the jobs that share the machine of the new job. The other $n$ machines have total load at most $n$, so one of them has load $1 - d$ with $d \ge 0$. Move $S$ to this machine. The cost changes by

$$(\ell(S) - d)^2 - d^2 - \ell(S)^2 = -2 d\ \ell(S) \le 0 .$$

Now the new job is alone, and its machine has deviation 0. The other machines carry a schedule of the old jobs, so their cost is at least the cost of the old schedule. So every schedule of the larger instance costs at least as much as the old schedule together with the new machine.

The last sentence of the lemma follows, because the machines that do not take part in the rearrangement keep their loads. ∎

We call a new machine with its job of size 1 a *pad*.

**Lemma V5 (jobs of size at most $D$).** Let $c$ be a column of deviation $e$ with at least one job of size at most $D$. Let $V$ be the total size of its jobs of size at most $D$, and let $v$ be the smallest of them. Then

$$V \le \lambda + e \qquad \text{and} \qquad V - v < \lambda . \tag{404}$$

*Proof.* First we show $V < p$. Suppose $V \ge p$. Then there is a set $U$ of jobs of $c$ of size at most $D$ with $\ell(U) \ge p$ such that no proper subset of $U$ has this property. As $D < p$, the set $U$ has at least two jobs. Let $s$ be its smallest job, and let $S$ be the set of the other jobs of $U$. Then $\ell(S) < p$, and Lemma V2 with $Q = \lbrace p \rbrace$ gives $\ell(S) \le \lambda + e$. Also $\ell(S) \ge \ell(U)/2 \ge p/2 > \lambda$ by (402). Put $a = \ell(S) - \lambda$. So

$$0 < a \le e .$$

Let $T_0$ be a machine of least load. Its deviation is $-d$ with $d > 0$, by Lemma V1. It is neither $P$ nor $c$, because these have positive deviations. Move $S$ to $P$, move $p$ to $c$, and move $s$ to $T_0$. The new deviations are

* for $P$: $D - p + \ell(S) = a$. This is positive and at most $e$.
* for $c$: $e + p - \ell(U)$. This is at most $e$. It is equal to $(e - a) + (D - s)$, so it is at least 0.
* for $T_0$: $s - d$. This is more than $-d$ and less than $D$.

The old deviations were $D$, $e$ and $-d$, and $e \le D$ because $X$ is the largest load. So the three new deviations have the same sum as the old ones, no new one is larger than the largest old one, and all new ones are larger than the smallest old one. Then the sum of the squares becomes smaller, by the fact below. This is a contradiction. So $V < p$.

Now Lemma V2 with $Q = \lbrace p \rbrace$ gives $V \le \lambda + e$. By Lemma V1, $1 + e - v < 1$, so $e < v$. Hence $V - v \le \lambda + e - v < \lambda$.

*The fact about three numbers* (fact (2) in section 2 of PEAKS.md). Let $a_1 \le a_2 \le a_3$ be the old and $b_1 \le b_2 \le b_3$ the new numbers, with the same sum, $b_1 > a_1$ and $b_3 \le a_3$. Put $u = b_1 - a_1 > 0$ and $w = a_3 - b_3 \ge 0$. Then $a_2 - b_2 = u - w$. The old sum of squares minus the new one is

$$-u(a_1 + b_1) + (u - w)(a_2 + b_2) + w(a_3 + b_3) = u(a_2 - a_1 + b_2 - b_1) + w(a_3 - a_2 + b_3 - b_2) \ge 0 .$$

Suppose it is 0. As $u > 0$, we get $a_1 = a_2$ and $b_1 = b_2$. So $u - w = a_2 - b_2 = -u$, and $w = 2u > 0$. Then also $a_2 = a_3$ and $b_2 = b_3$. So all $a_i$ are equal and all $b_i$ are equal. As the sums are the same, $a_1 = b_1$, a contradiction. ∎

**Lemma V6 (a threshold).** Let $\theta$ be a number with $\lambda < \theta \le D$, and let $c$ be a column. Let $R$ be the total size of its jobs smaller than $\theta$.

* (a) If $c$ has a job $s$ with $\lambda \le s \le D$, then $s$ is the only job of $c$ of size at most $D$.
* (b) $R < \max(\theta, 2\lambda)$. If $R \ge \theta$, then the jobs of $c$ smaller than $\theta$ can be divided into two nonempty sets, each of total size less than $\theta$.
* (c) The number of jobs of $c$ of size at least $\theta$ is between 1 and 5.

*Proof.* (a) Suppose $c$ has another job of size at most $D$. Remove the smallest job $v$ of size at most $D$. If $v$ is not $s$, then $s$ remains. If $v = s$, then another job remains, and it is at least as large as $s$. So $V - v \ge s \ge \lambda$, against (404).

(b) If $R < \theta$, nothing is left to show. Suppose $R \ge \theta$. Start with each job smaller than $\theta$ as a set of its own. While there are two sets whose total size together is less than $\theta$, join two such sets. At the end every set has total size less than $\theta$, and any two sets together have total size at least $\theta$. As $R \ge \theta$, there are at least two sets. Let $v$ be the smallest job of $c$. It is smaller than $\theta \le D$. Suppose there are at least three sets. Two of them do not contain $v$, and together they have total size at least $\theta > \lambda$. But by (404) the jobs of size at most $D$ other than $v$ have total size less than $\lambda$, a contradiction. So there are exactly two sets. In particular there are at least two jobs smaller than $\theta$, so $v \le R/2$. Then $R/2 \le R - v \le V - v < \lambda$, that is, $R < 2\lambda$.

(c) Suppose no job of $c$ has size at least $\theta$. By Lemma V2 the load of $c$ is at least $h = 1 - \lambda > 0$, so $c$ is not empty. All its jobs have size at most $D$, so by (404) its load is $1 + e = V \le \lambda + e$. This gives $\lambda \ge 1$, which is false. So $c$ has at least one job of size at least $\theta$.

Let $k$ be the number of jobs of $c$ larger than $D$. If $k \ge 1$, then by Lemma V1 all of them but one have total size less than 1, so $(k-1) D < 1$. As $5D = 2495/2400 > 1$, we get $k \le 5$. Suppose $c$ also has a job $s$ with $\theta \le s \le D$. By (a) there is only one such job. Without it the load is less than 1 by Lemma V1, so $kD < 1$ and $k \le 4$. In both cases at most 5 jobs have size at least $\theta$. ∎

## 4. Types and statements

**From now on the unit of size is $1/2400$.** So every bin has load less than 2400, $P$ has load 2899, $D = 499$, $\lambda = p - 499$ and $h = 2899 - p$. A pad holds one job of size 2400. A deviation is a load minus 2400. The sizes are still arbitrary real numbers. Only the certificates use integers.

### 4.1 Types

A *type* describes what a column may look like. It consists of

* a number $k$ with $1 \le k \le 5$, and $k$ intervals $[a_1, b_1), \dots, [a_k, b_k)$ with integer ends;
* a *rest*, which is of one of four kinds N, S, M, T.

A column $c$ *has* this type if it has $k$ jobs $g_1 \ge g_2 \ge \dots \ge g_k$ with $a_i \le g_i < b_i$, which we call the *single jobs*, such that all other jobs of $c$ have size at most $D$ and satisfy the condition of the rest. Let $R$ be the total size of the other jobs.

* **N** (no rest): there are no other jobs.
* **S** (some rest), with an interval $[a, b)$: there is at least one other job, and $a \le R < b$.
* **M** (maybe a rest), with an interval $[0, b)$: $R < b$. There may be no other job, and then $R = 0$.
* **T** (two bundles), with a number $\theta$ and intervals $[a, b)$ and $[a', b')$: the other jobs can be divided into two nonempty sets, called *bundles*, of total sizes $r_1 \ge r_2$ with $a \le r_1 < b$, $a' \le r_2 < b'$ and $r_1 + r_2 \ge \theta$.

A column can have many types. The *parts* of a type are its single jobs together with its rest (kinds S and M) or its two bundles (kind T).

### 4.2 Statements

A *statement* is given by

* an interval $[p_0, p_1]$ with integer ends and $499 \le p_0 < p_1$;
* the number $q$ of jobs of $P$, and $q - 2$ intervals $[u_i, v_i]$ with integer ends;
* a list $T_1, \dots, T_r$ of types, where $0 \le r \le 5$.

It says that in a smallest counterexample the following two things are never true together.

* $P$ has exactly $q$ jobs $x_1 \le x_2 \le \dots \le x_q$, with $p_0 \le x_1 \le p_1$ and $u_i \le x_{i+1} \le v_i$ for $i = 1, \dots, q-2$.
* There are $r$ different columns $c_1, \dots, c_r$ such that $c_i$ has type $T_i$.

So $x_1 = p$. We call $x_2, \dots, x_{q-1}$ the *middle jobs* of $P$. There are none if $q = 2$. The largest job $x_q$ is 2899 minus the other ones. The intervals for the jobs of $P$ are closed, and the intervals in types are open on the right.

A statement with $r = 0$ says that the jobs of $P$ do not lie in the given intervals. **Our aim is to prove enough statements with $r = 0$.** The statements with $r \ge 1$ are steps on the way.

A certificate is a list of statements. They are proved one after the other. **In the proof of a statement only statements that stand before it may be used.**

## 5. How a statement is proved

In this section we fix a smallest counterexample and a statement as in 4.2. All columns that we speak of are columns of this counterexample, and we assume that the jobs of $P$ lie in the intervals of the statement.

### 5.1 Types that no column has

Let a type be given. Let $a_i, b_i$ be the ends of the intervals of its single jobs. Let $A$ be the sum of the lower ends of all its parts. The ends for a rest are written as in 4.1. No column has this type if one of the following holds.

* **(X1)** $A > 2899$.
* **(X2)** $b_1 + \dots + b_k \le 2899 - p_1$.
* **(X3)** $A$ minus the lower end of one part is at least 2400. The part must be a single job, or a part of a rest of kind S or T.
* **(X4)** $k \ge 2$ and $a_1 + a_2 \ge 2400$.
* **(X5)** $b_i \le a_{i+1}$ for some $i < k$.
* **(X6)** $k \ge 2$, $b_{k-1} \le 499$ and $a_{k-1} \ge p_1 - 499$. Or: the rest has kind S or T, $b_k \le 499$ and $a_k \ge p_1 - 499$.
* **(X7)** The rest has kind T, and $b \le a'$ or $b + b' \le \theta$.

*Proof.* Suppose a column $c$ of load $L$ has the type.

(X1): $L \ge A > 2899$, but 2899 is the largest load.

(X2): First we show that

$$\text{the single jobs of } c \text{ have total size at least } h . \tag{405}$$

If there are no other jobs, this is Lemma V2. Otherwise all other jobs have size at most $D$, so their total size satisfies $R \le V \le \lambda + L - 2400$ by (404). So $L - R \ge 2400 - \lambda = h$. But in (X2) the single jobs total less than $b_1 + \dots + b_k \le 2899 - p_1 \le h$, a contradiction.

(X3): The part is not empty, and $c$ without it has load at least 2400. This contradicts Lemma V1.

(X4) contradicts Lemma V3, and (X5) contradicts $g_i \ge g_{i+1}$.

(X6): In the first case $g_{k-1}$ and $g_k$ have size at most $D$, and $g_{k-1} \ge p_1 - 499 \ge \lambda$. In the second case $\lambda \le g_k \le D$, and there is a job in the rest, which also has size at most $D$. Both contradict Lemma V6 (a).

(X7) contradicts $r_1 \ge r_2$ or $r_1 + r_2 \ge \theta$. ∎

In (X6) the condition on the lower end is needed. We know nothing against two jobs smaller than $\lambda$ in the same column.

### 5.2 Rule E: rearrangements and facts

Let $T_1, \dots, T_s$ be types. We want to show that there are no $s$ different columns $c_1, \dots, c_s$ of these types next to $P$.

Suppose there are. We take as *coordinates* the sizes of $p$, of the middle jobs of $P$, and of all parts of the columns. The largest job of $P$ is 2899 minus a sum of coordinates. So all loads are linear functions of the coordinates, with a constant term. The coordinates lie in a box $G$, the product of all intervals. We use the closed intervals.

**Facts.** The following functions are at least 0. Here $c$ is one of the columns, $L$ is its load and $R$ is the total size of its rest.

* (F1) $x_{i+1} - x_i$ for the jobs of $P$, if $P$ has at least three jobs.
* (F2) $2899 - L$.
* (F3) $L - R - h$. This is (405).
* (F4) $2400 - (L - g)$ for every part $g$ of $c$ that is certainly not empty. These are the single jobs and the parts of a rest of kind S or T. This is Lemma V1.
* (F5) $2400 - g_i - g_j$ for two single jobs of $c$. This is Lemma V3.
* (F6) $g_i - g_{i+1}$ for the single jobs of $c$.
* (F7) $r_1 - r_2$ and $r_1 + r_2 - \theta$, if the rest of $c$ has kind T.
* (F8) $\ell(Q) - 499 + (L - 2400) - \ell(S)$. Here $Q$ is a set of jobs of $P$, neither empty nor all of $P$, and $S$ is a nonempty set of parts of $c$. We use this only if the sum of the upper ends of the intervals of $S$ is at most the smallest value of $\ell(Q)$ in $G$. Every part is smaller than its upper end, so then $\ell(S) < \ell(Q)$, and the fact is (403).

**Rearrangements.** Consider the machine $P$, the columns $c_1, \dots, c_s$ and two pads. A rearrangement $\rho$ puts the jobs of $P$ and the parts of the columns on these machines in a new way. The jobs of size 2400 stay on their pads. By Lemma V4 the cost does not become smaller. So the *gain* of $\rho$, which is the old cost minus the new cost, is at most 0.

The gain is a quadratic function of the coordinates. We replace it by a linear function that is smaller or equal. Machines whose parts do not change are left out. For the others we use two elementary inequalities.

* Let $\alpha$ be the old deviation of a machine. For every number $z$ we have $\alpha^2 \ge 2z\alpha - z^2$. We take for $z$ the middle of the range of $\alpha$ in $G$, rounded to an integer.
* Let $\beta$ be the new deviation of a machine, and let $u \le \beta \le v$ in $G$. Then $\beta^2 \le (u + v)\beta - uv$, because $(\beta - u)(\beta - v) \le 0$.

So we get a linear function $F_\rho$ with integer coefficients. At the point of $G$ that belongs to our columns, $F_\rho$ is at most the gain of $\rho$, so it is at most 0.

**Rule E.** Suppose there are rearrangements $\rho_1, \rho_2, \dots$ with integers $l_1, l_2, \dots \ge 0$, and facts $f_1, f_2, \dots$ with integers $m_1, m_2, \dots \ge 0$, such that

$$\sum_i l_i F_{\rho_i} - \sum_j m_j f_j > 0 \qquad \text{in the whole box } G . \tag{406}$$

Then there are no $s$ different columns of the types $T_1, \dots, T_s$ next to $P$.

*Proof.* At the point that belongs to the columns, every $F_{\rho_i}$ is at most 0 and every $f_j$ is at least 0. So the left side is at most 0, a contradiction. ∎

The left side of (406) is a linear function with integer coefficients. It is smallest at a corner of the box: in each coordinate we take the lower or the upper end, depending on the sign of the coefficient. So (406) is tested exactly, with integers.

**An example.** Let $P$ have two jobs with $720 \le p \le 740$, and let a column have exactly three jobs $a, b, c$ with

$$1740 \le a < 1760, \qquad 600 \le b < 620, \qquad 420 \le c < 440 .$$

Move $p$ to the column, $b$ to $P$, and $c$ to a pad. The deviations change as follows.

| machine | old deviation | $z$ | new deviation | range $[u, v]$ |
|---|---|---|---|---|
| $P$ | $499$ | $499$ | $499 - p + b$ | $[359, 399]$ |
| column | $a + b + c - 2400$ | $390$ | $p + a - 2400$ | $[60, 100]$ |
| pad | $0$ | $0$ | $c$ | $[420, 440]$ |

The old deviations give $499^2 + 780 (a + b + c - 2400) - 390^2$. The new ones give

$$758 (499 - p + b) - 359 \cdot 399 \ +\ 160 (p + a - 2400) - 60 \cdot 100 \ +\ 860 c - 420 \cdot 440 .$$

The difference is $F = -1435300 + 598 p + 620 a + 22 b - 80 c$. In the box it is smallest at $p = 720$, $a = 1740$, $b = 600$, $c = 440$, and there it is $52060 > 0$. So Rule E holds with one rearrangement and no facts: such a column cannot stand next to such a $P$.

### 5.3 Rule P: earlier statements

Let $t$ and $e$ be types. We say that $e$ *contains* $t$ if the following holds. The type $t$ has at least as many single jobs as $e$. For every single job of $e$, its interval contains the interval of the single job of $t$ with the same number. Let $n$ be the number of further single jobs of $t$. Then:

* If $e$ has kind N: $n = 0$, and $t$ has kind N.
* If $e$ has kind T: $n = 0$, and $t$ has kind T with the same $\theta$, and the intervals of the two bundles of $t$ lie in those of $e$.
* If $e$ has kind S or M with the interval $[a, b)$: the upper ends of the further single jobs of $t$ are at most 499. If $n = 0$ and $t$ has kind N or M, then $e$ must have kind M. Further, the sum of the intervals of the further single jobs and of the parts of the rest of $t$ lies in $[a, b)$. (The sum of $[a_1, b_1)$ and $[a_2, b_2)$ is $[a_1 + a_2, b_1 + b_2)$. If $n = 0$ and $t$ has kind N, this last condition is not needed.)

If $e$ contains $t$, then every column of type $t$ has type $e$. In the third case the further single jobs, which are at most $D$, are counted as jobs of the rest.

**Rule P.** Let $T_1, \dots, T_s$ be types. Suppose that an earlier statement is true, and that its intervals for the jobs of $P$ contain the intervals that we consider. Suppose that its types can be matched with different ones of the types $T_1, \dots, T_s$, such that each type of the earlier statement contains its partner. Then there are no $s$ different columns of the types $T_1, \dots, T_s$ next to $P$.

This is clear. The earlier statement may have fewer than $s$ types.

### 5.4 Cutting

An interval can be cut at an integer inside it. An interval $[a, b)$ of a type is cut into $[a, g)$ and $[g, b)$, and the interval $[p_0, p_1]$ is cut into $[p_0, g]$ and $[g, p_1]$. If a rest of kind M with $[0, b)$ is cut, then the upper half has kind S, because $R \ge g > 0$. A type with a rest of kind M can also be replaced by two types, one of kind N and one of kind S with the same interval $[0, b)$. In all these cases, if both halves are impossible, then the whole is impossible.

### 5.5 Lines W: weights that are chosen after some columns are known

This is the main step. Let the statement have the types $T_1, \dots, T_r$. The case $r = 0$ is allowed.

A *weight function* is given by integers $0 = w_0 \le w_1 \le \dots \le w_{119}$ and a *budget* $B \ge 1$. A job of size $s$ with $20i \le s < 20(i+1)$ lies in *cell* $i$ and has weight $w_i$. Every job has size less than 2400, so it lies in one of the cells $0, \dots, 119$. We require:

* **(W1)** For every list of cells $i_1, \dots, i_n$, with repetitions allowed, with $i_1 + \dots + i_n \le 119$ we have $w_{i_1} + \dots + w_{i_n} \le B$.
* **(W2)** Take the weights of the lower ends of the jobs of $P$ and of the single jobs of $T_1, \dots, T_r$. Their sum is more than $(r + 1) B$. The lower ends for $P$ are $p_0$, $u_1, \dots, u_{q-2}$, and for the largest job the number $2899 - p_1 - v_1 - \dots - v_{q-2}$, or $u_{q-2}$ if this is larger. (If a single job of some $T_i$ has a lower end of 2400 or more, no column has the type $T_i$. Then the statement is true anyway.)
* **(W3)** Let $i_0$ be the first cell with positive weight, and put $\theta = \min(20\ i_0, 480)$. Then $\theta > p_1 - 499$.

**Lemma V7.** Suppose (W1) and (W2) hold, and there are different columns $c_1, \dots, c_r$ of the types $T_1, \dots, T_r$. Then there is another column $c$, different from $c_1, \dots, c_r$, of total weight less than $B$.

*Proof.* Let a bin contain jobs in the cells $i_1, \dots, i_n$. The $j$-th job has size at least $20\ i_j$, and the load is less than 2400. So $i_1 + \dots + i_n < 120$, and the bin has weight at most $B$ by (W1). So all jobs together weigh at most $mB$. Weights are nondecreasing and nonnegative. So by (W2), $P$ and $c_1, \dots, c_r$ together weigh more than $(r+1) B$. So the other $m - 1 - r$ columns together weigh less than $(m - 1 - r) B$. This is impossible if there are no other columns. So there are some, and one of them weighs less than $B$. ∎

We call a column $c$ as in Lemma V7 a *light column*. By (W3), $\lambda \le p_1 - 499 < \theta \le 480 < D$. So Lemma V6 applies with this $\theta$. Let the single jobs of $c$ be its jobs of size at least $\theta$. By Lemma V6 their number $k$ is between 1 and 5, and the other jobs have total size less than $\max(\theta, 2\lambda) \le \max(\theta, 2(p_1 - 499))$. Let $E$ be the lower end of the first cell of weight at least $B$, or 2400 if there is no such cell. All jobs of $c$ are smaller than $E$, because $c$ is light. So $c$ has one of the following five types, for $k = 1, \dots, 5$:

$$k \text{ single jobs in } [\theta, E) , \quad \text{and a rest of kind M with the interval } \bigl[ 0, \max(\theta, 2(p_1 - 499)) \bigr) . \tag{407}$$

(If $E \le \theta$, there is no light column, and we are done.)

**Dividing a rest.** Besides the cuts in 5.4 we use one more step for the light column. Suppose its rest has kind S with an interval $[a, b)$ and $a \ge \theta$. All jobs of the rest are smaller than $\theta$. So by Lemma V6 (b) the rest can be divided into two bundles, each smaller than $\theta$. So we may replace it by a rest of kind T with this $\theta$ and the intervals

$$a/2 \le r_1 < \theta , \qquad a - \theta \le r_2 < \min \Bigl( \theta, \bigl\lfloor \tfrac{b+1}{2} \bigr\rfloor \Bigr) ,$$

where $a/2$ is rounded down. Indeed $r_1 \ge R/2 \ge a/2$, and $r_2 = R - r_1 > a - \theta$, and $r_2 \le R/2 < b/2$. If one of the intervals is empty, there is no such column.

**Rule W.** Suppose (W1), (W2) and (W3) hold. Suppose each of the five types (407) can be replaced, by finitely many cuts and divisions, by types that are all excluded. Then the statement is true. Here a type is *excluded* if one of the following holds.

* It is impossible by one of (X1) to (X7).
* The weights of the lower ends of its single jobs have a sum of at least $B$. Then no column of this type is light.
* Rule E or Rule P applies to this type together with some or all or none of the types $T_1, \dots, T_r$. Here the intervals of $T_1, \dots, T_r$ and of $p$ may be cut too, if all pieces are settled.

*Proof.* Suppose the statement is false. Then there are columns $c_1, \dots, c_r$ of the types $T_1, \dots, T_r$. Take a light column $c$ from Lemma V7. It has one of the types (407), so it has one of the excluded types. But $c$ is light, and it is different from $c_1, \dots, c_r$. So each of the three cases gives a contradiction. ∎

**Why the order matters.** One could fix one weight function for $P$ and then study all light columns together. Here a new weight function is chosen *after* the columns $c_1, \dots, c_r$ are known. So it can be chosen such that almost every column that is possible next to them has weight at least $B$. This keeps the number $r$ of known columns small. It is at most 4 in our certificates, and at most 2 in eight of the 19 files. The price is that the statements must be proved in a suitable order.

### 5.6 Lines J: joining two halves

**Rule J.** Let one of the types, $T_i$, be cut into two halves as in 5.4. Suppose that for each half one of the following holds.

* The half is impossible by one of (X1) to (X7).
* The list $T_1, \dots, T_r$ with this half in place of $T_i$ is excluded by Rule E or Rule P. Again intervals may be cut further, if all pieces are settled.

Then the statement is true.

This is clear. A line J makes one larger type out of two smaller ones, so that later statements can use it.

### 5.7 What an accepted certificate proves

**Lemma V8.** Suppose every statement of a certificate is accepted by Rule W or Rule J, and Rule P is used only with statements that stand earlier in the same certificate. Then all its statements are true.

*Proof.* We go through the list in its order. When we come to a statement, all earlier statements are true. By 5.5 or 5.6 the new statement is true too. ∎

**Lemma V9 (coverage).** Theorem V is true if there are certificates as in Lemma V8 whose statements with $r = 0$ have the following properties.

* For $q = 2$: their intervals $[p_0, p_1]$ cover $[499, 800]$.
* For $q = 3, 4, 5$: their boxes cover all points $(x_1, \dots, x_{q-1})$ with $499 < x_1 \le x_2 \le \dots \le x_{q-1} \le 2899 - x_1 - \dots - x_{q-1}$.

*Proof.* Suppose Theorem V is false, and take a smallest counterexample, scaled as above. By Lemma V1 all jobs of $P$ are larger than 499. If $P$ had six or more jobs, its load would be more than $6 \cdot 499 = 2994 > 2899$. So the number $q$ of jobs of $P$ is 2, 3, 4 or 5. If $q = 2$, then $499 < p \le 800$ by condition (ii) in section 2. If $q \ge 3$, the jobs of $P$ in nondecreasing order satisfy the inequalities in the lemma. So $P$ lies in the box of a statement with $r = 0$. By Lemma V8 this statement is true, and it says that this is impossible. ∎

## 6. The certificates

The folder [`below-29-24`](below-29-24) contains 19 certificates with 109001 statements. They are text files, compressed with xz, 1.4 MB together.

| file | jobs on $P$ | range of $p$ | statements | with $r = 0$ | largest $r$ | lines J |
|---|---|---|---|---|---|---|
| `two_jobs_499_520.txt.xz` | 2 | 499 to 520 | 3809 | 1 | 3 | 113 |
| `two_jobs_520_540.txt.xz` | 2 | 520 to 540 | 7932 | 1 | 3 | 131 |
| `two_jobs_540_560.txt.xz` | 2 | 540 to 560 | 15817 | 1 | 4 | 1288 |
| `two_jobs_560_580.txt.xz` | 2 | 560 to 580 | 16772 | 1 | 4 | 1045 |
| `two_jobs_580_590.txt.xz` | 2 | 580 to 590 | 20268 | 1 | 4 | 1934 |
| `two_jobs_590_600.txt.xz` | 2 | 590 to 600 | 24552 | 1 | 4 | 2038 |
| `two_jobs_600_620.txt.xz` | 2 | 600 to 620 | 1893 | 1 | 3 | 201 |
| `two_jobs_620_640.txt.xz` | 2 | 620 to 640 | 3543 | 1 | 4 | 485 |
| `two_jobs_640_660.txt.xz` | 2 | 640 to 660 | 231 | 1 | 2 | 0 |
| `two_jobs_660_680.txt.xz` | 2 | 660 to 680 | 702 | 1 | 2 | 0 |
| `two_jobs_680_700.txt.xz` | 2 | 680 to 700 | 609 | 1 | 2 | 0 |
| `two_jobs_700_720.txt.xz` | 2 | 700 to 720 | 746 | 1 | 2 | 0 |
| `two_jobs_720_740.txt.xz` | 2 | 720 to 740 | 526 | 1 | 2 | 0 |
| `two_jobs_740_760.txt.xz` | 2 | 740 to 760 | 994 | 1 | 3 | 78 |
| `two_jobs_760_780.txt.xz` | 2 | 760 to 780 | 1405 | 1 | 3 | 119 |
| `two_jobs_780_800.txt.xz` | 2 | 780 to 800 | 3184 | 1 | 4 | 483 |
| `three_jobs.txt.xz` | 3 | all | 4684 | 299 | 2 | 332 |
| `four_jobs.txt.xz` | 4 | all | 637 | 217 | 1 | 68 |
| `five_jobs.txt.xz` | 5 | all | 697 | 136 | 1 | 16 |

The unit is that of section 4, where $X = 2899$. So $p = 800$ means $p = 800X/2899$. The third column is the range that the statements with $r = 0$ cover. Some steps in the files for 580 to 590 and 590 to 600 are statements for the whole range from 580 to 600.

### 6.1 The format

All numbers are integers, separated by spaces. The first line of a file is

* `P q n`, where `q` is the number of jobs on $P$ and `n` is the number of statements.

Then `n` lines follow, one for each statement. The statements are numbered from 0. A line consists of

* `p0 p1`, and then `u v` for each of the $q - 2$ middle jobs of $P$ in nondecreasing order;
* `r`, and then $r$ types;
* an end, which begins with `W` or `J`.

A type begins with the number `k` of its single jobs and a letter `N`, `S`, `M` or `T`. After `T` the number $\theta$ follows. Then come the $k$ intervals `a b` of the single jobs in nonincreasing order. Then come the intervals of the rest: none for `N`, one for `S` and `M`, two for `T` (first the larger bundle). For `M` the interval begins with 0.

The end of the line is one of these:

* `W B n i1 w1 i2 w2 ... in wn` with cells $i_1 < i_2 < \dots < i_n$. The budget is `B`. The cells from $i_j$ to $i_{j+1} - 1$ have weight $w_j$, and the last weight holds up to cell 119. The cells before $i_1$ have weight 0. The statement is to be proved with Rule W.
* `J i j g`. The statement is to be proved with Rule J. The type number $i$ is cut. Types are numbered from 0. If $j \ge 0$, its part number $j$ is cut at `g`. The parts are numbered from 0, first the single jobs, then the parts of the rest. If $j = -1$, a rest of kind M is replaced by the kinds N and S, and `g` has no meaning.

The certificates do not contain the cuts of the light columns, the rearrangements or the multipliers $l_i, m_j$. There are many millions of them. A checker must find them itself. So it does more work than a pure checker. But it accepts a rearrangement with multipliers only after the exact test (406).

### 6.2 A short example

These are the last two lines of `two_jobs_640_660.txt.xz`, the statements number 229 and 230:

```
640 660 1 2 S 1200 1280 1040 1120 0 160 W 6 5 24 1 32 2 56 3 64 4 111 6
640 660 0 W 6 5 24 1 32 2 56 3 64 4 111 6
```

Both use the same weight function, with budget 6:

| cells | 0 to 23 | 24 to 31 | 32 to 55 | 56 to 63 | 64 to 110 | 111 to 119 |
|---|---|---|---|---|---|---|
| job sizes from | 0 | 480 | 640 | 1120 | 1280 | 2220 |
| weight | 0 | 1 | 2 | 3 | 4 | 6 |

*Condition (W1).* For example, the cells 56, 32 and 24 have the sum 112 and the weight $3 + 2 + 1 = 6$. Five jobs in cell 24 do not fit, because $5 \cdot 24 = 120 > 119$. No list with sum at most 119 has a weight above 6.

*The last line, (W2).* Here $r = 0$. As $p \ge 640$, the job $p$ has weight at least 2. The other job of $P$ is at least $2899 - 660 = 2239$. So it lies in cell 111 or later and has weight 6. So $P$ has weight at least $8 > 6$, and there is a light column. It has weight at most 5.

*The last line, (W3).* We have $\theta = \min(20 \cdot 24, 480) = 480$ and $p_1 - 499 = 161 < 480$. So a light column has one to five jobs of size at least 480, all of them smaller than 2220, and other jobs of total size less than $\max(480, 322) = 480$.

*The last line, the light columns.* The program cuts these five types and excludes all pieces. For example, a column with two single jobs in $[1200, 1280)$ and $[1040, 1120)$ and some other jobs of total size less than 160 has weight $3 + 2 = 5$. So it is light. But the line before the last one says that there is no such column. So it is excluded by Rule P.

*The line before the last one.* Here $r = 1$. The known column $c_1$ has the type `2 S 1200 1280 1040 1120 0 160`: two single jobs and some rest of total size less than 160. Now $P$ and $c_1$ have weight at least $8 + 5 = 13 > 2 \cdot 6$. So there is another light column $c$. The program shows that every possible type of $c$ is excluded, by rearrangements of $P$, $c_1$, $c$ and two pads, or by earlier statements.

## 7. What the program does

The program is [`check_below.cpp`](below-29-24/check_below.cpp). All decisions are made with 64-bit integers. Floating-point numbers occur only in the search for rearrangements and multipliers. An error there can lead to a rejection, but not to a wrong acceptance.

**Reading.** All intervals must be nonempty, with ends between 0 and 3000. The letters and the numbers of entries must be right. If there is an error, everything is rejected.

**Lines W.** The program tests $p_0 \ge 499$, $w_0 = 0$ and that the weights are nondecreasing. For (W1) it computes for $n = 1, \dots, 119$ the largest weight of a list of cells with sum at most $n$. It tests (W2) and (W3). Then it takes the five types (407). It treats each type as follows.

1. It tests (X1) to (X7), and whether the lower ends have weight at least $B$.
2. If the intervals of the single jobs are short enough, it tries Rule P, and it tries Rule E for the type alone, for the type with one known type, and for the type with all known types.
3. If this does not settle the type, it cuts it and treats both halves. First it cuts long intervals. Then it cuts the intervals of the known types and of $p$ too. Then it divides a rest of total size at least $\theta$ into two bundles. At last it cuts short intervals. If nothing is left to cut, the statement is rejected.

If a statement is rejected, the program tries it once more with more effort in the search.

**Lines J.** The program makes the cut and treats both halves as in Rule J.

**Rule P.** The program uses only statements with a smaller number in the same file.

**Rule E.** The program makes the list of the facts (F1) to (F8) for the box. It leaves out facts that are clear in the whole box. It proposes rearrangements and multipliers. Then it computes the functions $F_\rho$ and the left side of (406) with integers, and it tests that the smallest value in the box is positive. It also tests that the numbers are small enough, so that no 64-bit integer can overflow.

**Coverage.** For $q = 2, 3, 4, 5$ the program takes the boxes of all statements with $r = 0$ and tests the condition of Lemma V9. It starts with the box $[499, 1450]^{q-1}$, or with $[499, 800]$ for $q = 2$. For $q \ge 3$ we have $x_{q-1} \le 2899/2 < 1450$, so all points in Lemma V9 lie inside this box. A box is finished if no point strictly inside it satisfies the inequalities of Lemma V9. This is easy to test: the smallest possible choice of $x_i$ is just above the largest of the first $i$ lower ends. Otherwise the program looks for a statement whose box meets the inside of the box. If there is none, the coverage is rejected. If the box of the statement contains the whole box, the box is finished. Otherwise it is cut at an end of the box of the statement, and both halves are treated. All cuts are at ends of boxes of statements, so the process ends.

If the test succeeds, the boxes of the statements cover all points in Lemma V9 except perhaps points on finitely many cutting planes. They cover these points too: for $q \ge 3$ the set in Lemma V9 is convex and has interior points, so each of its points is a limit of points of the set that do not lie on the planes. The boxes are closed, and there are finitely many of them, so they cover the limit as well. For $q = 2$ the same argument works for $[499, 800]$.

### Running the program

In the folder `below-29-24`:

```
g++ -O2 -std=c++17 -o check_below check_below.cpp && xz -dc *.txt.xz | ./check_below
```

Any C++17 compiler will do, and no library is needed. (With MinGW on Windows add `-static` if the program crashes at once. Then it has found a wrong runtime library.) The program prints one line for each certificate and the result of the coverage test. It ends with

```
PROVED: X <= 2899/2400 C if P has three or more jobs, or two jobs and the smaller one is at most C/3.
```

The whole check takes several hours on one processor. So it can be divided into $n$ parts. The command

```
xz -dc *.txt.xz | ./check_below i n
```

checks only every $n$-th statement, beginning with number `i`, where $0 \le i < n$. It ends with `PART i OF n ACCEPTED`. If this line appears for all of $i = 0, \dots, n-1$, the theorem is proved. The coverage test takes less than a second and is made in every part.

On a busy desktop computer we divided the check into 12 parts, with at most three processes at a time. The parts took between 13 and 25 minutes each, 3.6 hours together. All 109001 statements were accepted. In this run the program made about 24 million successful tests (406). This number depends on how the work is divided, because the program remembers earlier results.

The program may print a line with the words `not excluded` and still accept the statement in its second attempt. In our runs such a line appeared for two statements. A statement that is really rejected is reported with the word `REJECTED`.

## 8. What was checked, and how

**The certificates.** Four programs have accepted all 109001 statements.

* The first one was written together with the search for the certificates.
* The second one was written by an AI referee. It has its own code for reading the files, for the facts, for the inclusion of types, for the cuts, for the largest weight of a bin and for the exact test (406). But it took the *search* for rearrangements and multipliers from the first program.
* The third one is the program in the folder `below-29-24`. It was written for this note, with the first two at hand. Its search is a cleaned version of the same search.
* The fourth one was written by another AI referee from the text of this note alone, before this referee read `check_below.cpp`. It shares no code with the other three. It makes its own cuts, and it finds the rearrangements and the multipliers in its own way. Fewer than 200 statements stayed open at first and needed a later attempt with a longer search and another order of the cuts. This order was chosen after the referee had read `check_below.cpp`. The tests that decide were not changed.

The first three programs are **not fully independent**: they share the idea and much of the code of the search. This part only makes proposals. Every proposal is tested with integers, and the code for this test was written separately for each program. All four programs use the same lemmas, so they do not protect against an error in sections 2 to 5. Only the third program is included here. The first two read the same statements in another format.

We also ran one of 40 parts of the work with a second build of the program, with other compiler options that change the rounding of floating-point numbers. It accepted all 2725 statements of this part. The second referee ran `check_below` on one of 40 parts and on one of 400 parts. It accepted all 2726 and 273 statements.

**The coverage.** A separate short program tested the boxes for three jobs on a grid of 655669 points, and the boxes for four and five jobs on 2000000 random points each. All points were covered. The program of the second referee makes an exact test for two, three, four and five jobs: it cuts the space at all ends of boxes, and it looks for a box around every cell that matters. It found no hole.

**Damaged certificates.** These tests used small certificates or single statements.

* *Weights.* We raised one weight by 1, or lowered the budget by 1, such that a bin could have a weight above the budget. Both files were rejected.
* *References to later statements.* We moved the last statement to the beginning, and we reversed the order of a whole certificate. Both were rejected. We also took 13 lines J and put each of them before all statements that it needs. All 13 were rejected.
* *A missing half.* For 13 lines J we removed all earlier statements that could give the first half. All 13 were rejected.
* *A missing case of (X6).* We wrote a line J about a column with two jobs that are both smaller than $p_1 - 499$. Rule (X6) says nothing about such a column. It was rejected.
* *Coverage.* We removed each of the 299 boxes for three jobs in turn. The program found a hole in 127 cases. The separate grid test also finds 127 boxes that are needed. The other ones are covered by their neighbours. Making one needed box smaller by one unit, or one interval of $p$, was noticed too.
* *Random changes.* We changed one number at random in 102 copies of four small certificates. 41 copies were rejected because of their format and 36 because of a statement or the coverage. 25 were accepted. An accepted copy does no harm to the proof, because the program assumes nothing about where the numbers come from. For example, a slightly different weight or a smaller type is often still correct.
* *Comparison of two programs.* The second referee changed one number in each of 805 statements, in six copies of four certificates, and gave these copies to `check_below` and to the fourth program. Both rejected the same 485 statements. `check_below` rejected five more, for which its search found no proof. It accepted nothing that the fourth program rejected.
* *Attempts to deceive.* The second referee wrote 40 inputs that must not be accepted, for example statements that quote themselves or each other, cuts outside an interval, a weight in cell 0, equality in (W2), numbers that are too large, and a type with another $\theta$. All 40 were rejected.

**Tests of the rules on real schedules.** A correct rule can never exclude something that exists. We took random small instances with 2 to 4 machines, for which we found a least-squares schedule by trying all schedules. We also took columns from four larger schedules with 20 to 300 machines. These came from earlier searches, and we did not prove again that they are least-squares schedules. For each we chose at random a bin size between the mean load and $X$ such that $D < p < 2D$. So here $D$ is not 499, and we changed this number in the program. This gave 17040 tests, most of them with the four larger schedules. We left out 904 of them, in which two jobs of a column total at least the bin size or a column has too many jobs for our types. In the other ones all facts (F1) to (F8) were true, (X1) to (X7) excluded no column, and Rule E excluded none of the 235144 sets of real columns. In these tests no column had a rest that needs two bundles, so this test says nothing about kind T. We also compared the linear functions $F_\rho$ with the true gain at 1200000 random points. They were never larger.

The second referee made a separate test with new code. It used more than 200000 random instances with 2 to 8 machines and at most 11 jobs, all solved exactly. Lemmas V1, V2, V4, V5 and V6, the rules (X1) to (X7) and Rule E were tested on them, with a bin size chosen as above, and no violation was found. In 513 cases a rest needed two bundles, and 182 columns of kind T were tested. The step in the proof of Lemma V3 was tested only twice, because two jobs of a column are rarely larger than $C$ together. The inclusion of types (5.3) was tested with 1.7 million random columns.

**The written proof.** An AI referee re-derived the lemmas of section 3 and the rules for the certificates from the working notes on which this text is based, and found no error in them. The text was derived again while this note was written. After that the second referee derived every lemma and every rule again from this text alone. They found no error and made only small clarifications. No human expert has checked any of this.

## 9. Credits

* Akaki Mamageishvili and Paolo Penna found the family with ratio tending to $7/6$ and proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). It is not used here.
* The observation of Lemma V3, that two jobs of a column are small together if the number of machines is as small as possible, is also the lemma `two_columns` in nikcron's Lean 4 reduction for the bound $7/6$ ([pull request 422792](https://github.com/lefttosolve2/open-math-agents/pull/422792)). Their file credits the two-column observation, in the proof of another lemma, to note 3418664 by vavo on the task board of LeftToSolve.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) gives schedules in which every $r$ machines are already scheduled optimally among themselves, with ratio arbitrarily close to $(7r-6)/(6r-6)$. So rearrangements of a bounded number of machines cannot give $7/6$ in general. For $r = 5$ this number is exactly $29/24$. Our certificates compare $x$ only with schedules that differ from it on at most eight machines: $P$, at most four known columns, one light column and two pads.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
