# Least-squares schedules: two jobs on the busiest machine, with higher loads on the other machines

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. Theorems U1 and U2 are computer-assisted: a part of their proofs is a finite check, done by the program in the folder [`two-jobs-more`](two-jobs-more). Theorem U3 is proved by hand. Nothing in this note is formally proved in Lean.

**The 7/6 question is still open.** This note proves $7/6$ under extra conditions, for every number of machines. It does not prove $7/6$ for all instances, and it gives no new bound for all instances.

This is a continuation of [TWO_JOBS.md](TWO_JOBS.md) and a sequel to [PROOF.md](PROOF.md), which we call *the first note*. The question, its history and the definitions are explained in the first note. From TWO_JOBS.md we use the exchange facts of its section 2, Lemma E with its corollaries, and Theorem H. They are stated again in section 2. The companion note [THIRD_JOB.md](THIRD_JOB.md) treats the same kind of busiest machine without a condition on a best schedule, but only for a smaller job of size about $C/3$.

## 1. Results

Finitely many jobs are put on $m$ identical machines. The *load* of a machine is the total size of its jobs, and the *makespan* of a schedule is its largest load. $C$ is the best (smallest possible) makespan, and a *best schedule* is a schedule with makespan $C$. $x$ is a *least-squares schedule*, that is, a schedule whose sum of squared loads is as small as possible. $X$ is the makespan of $x$. The conjecture is $X \le 7C/6$.

All results hold for every number $m$ of machines and for all positive real job sizes.

### Two jobs, and a condition on the least load

**Theorem U1 (computer-assisted).** Suppose that a machine of load $X$ in $x$ has exactly two jobs $h \ge p$, and that the following three conditions hold.

* $p \le C/3$.
* Some machine has load at most $23C/24$ in $x$.
* There is a best schedule in which no machine has three jobs of size at least $p$.

Then $X \le 7C/6$.

**Theorem U2 (computer-assisted).** The same holds if the first two conditions are replaced by these: $p \le 5C/18$, and some machine has load at most $29C/30$ in $x$.

Theorem H of TWO_JOBS.md is the same statement with $11C/12$ in place of $23C/24$. So the new part is the case that the least load lies between $11C/12$ and $23C/24$ (or $29C/30$). The simplest argument, moving $p$ to a machine of least load, gives only $X \le 31C/24$ under the conditions of Theorem U1.

As for Theorem H, the proofs give a little more.

**Precise forms.** Suppose that a machine of load $X$ in $x$ has exactly two jobs $h \ge p$, and that one of the following two conditions holds.

* $p \le 2X/7$, and some machine has load at most $23X/28$ in $x$.
* $p \le 5X/21$, and some machine has load at most $29X/35$ in $x$.

Then every schedule with makespan below $6X/7$ has a machine with at least three jobs of size at least $p$.

*Theorems U1 and U2 follow.* Suppose the conditions of one of them hold and $X > 7C/6$. Then $C < 6X/7$. So $C/3 < 2X/7$ and $23C/24 < 23X/28$, and $5C/18 < 5X/21$ and $29C/30 < 29X/35$. So every best schedule has a machine with three jobs of size at least $p$. This contradicts the third condition. ∎

### Two jobs, and any least load

The next theorem has a much weaker condition on the loads, which is always true for $p = C/3$. In return it has two conditions on the shape of $x$.

**Theorem U3 (by hand).** Suppose that a machine $P$ of load $X$ in $x$ has exactly two jobs $h \ge p$, that $p \le C/3$, and that the following four conditions hold.

* (i) There is a best schedule in which no machine has three jobs of size at least $p$.
* (ii) The least load of $x$ is at most $p + 2C/3$. (For $p = C/3$ this is always true, because the least load is at most $C$.)
* (iii) No machine other than $P$ has exactly two jobs of size at least $p$, both smaller than $11X/21$, and at least one more job.
* (iv) No machine other than $P$ has four or five jobs in total, all of them smaller than $p$.

Then $X \le 7C/6$.

**What it says about a counterexample.** Suppose $X > 7C/6$, a busiest machine $P$ has exactly two jobs $h \ge p$ with $p = C/3$, and some best schedule has no machine with three jobs of size at least $p$. Then some other machine has exactly two jobs of size at least $p$, both smaller than $11X/21$, together with smaller jobs; or some other machine has four or five jobs, all smaller than $p$.

### What is new, and what is not

* *With Theorem H of TWO_JOBS.md.* Theorem U1 contains Theorem H. But its proof uses Theorem H for loads up to $11C/12$, and it needs a computer for the rest. Theorem H is proved by hand.
* *With Theorem Z1 of [THIRD_JOB.md](THIRD_JOB.md).* For $p = C/3$ and a least load of at most $11C/12$, Theorem Z1 gives $7/6$ without any condition on a best schedule. Theorem U1 allows all $p \le C/3$ and higher loads, but it needs the condition on a best schedule.
* *With Theorem 6 of [SHARP_SMALL_JOBS.md](SHARP_SMALL_JOBS.md)* and with Theorems Z2 and Z3 of THIRD_JOB.md. These give $7/6$ for $3C/10 \le p \le C/3$ if there is a gap in the job sizes below $p$. Here there is no condition on a gap.
* *With Theorem Y of [MEDIUM_JOBS.md](MEDIUM_JOBS.md).* Theorem Y gives the weaker number $1.205$ for two jobs with $2C/7 < p \le C/3$, but without any condition on the loads or on a best schedule.
* *With the anonymous preprint.* An anonymous, computer-assisted preprint that is not peer reviewed ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)) gives $X \le 29C/24 = 1.20833\dots C$ for all instances. We have not checked it and do not use it. Our number $7/6 = 1.1666\dots$ is smaller, but it holds only under our conditions.

### What is not proved

* Theorems U1 and U2 say nothing if all loads are above $23C/24$ and $p > 5C/18$, or if all loads are above $29C/30$. They also say nothing for $p > C/3$.
* Nothing here helps if *every* best schedule has a machine with three jobs of size at least $p$. This happens in the family of Mamageishvili and Penna with ratio tending to $7/6$ (see section 1 of TWO_JOBS.md). So none of the theorems of this note covers this family.
* Conditions (iii) and (iv) of Theorem U3 are real restrictions. We do not know how to remove them.
* We do not claim that the numbers $23/24$, $29/30$, $5/18$ and $11/21$ are best possible.

## 2. Notation and facts used

We write a job and its size with the same letter. For a set $S$ of jobs, $\ell(S)$ is its total size. The machines of $x$ are called *columns*. We identify a column with the set of its jobs.

Let $P = \lbrace h, p \rbrace$ with $h \ge p$ be a column of load $X$ with exactly two jobs. Let $y$ be a schedule of the same jobs on the same number of machines in which every load is below $6X/7$. We call its machines *bins*. We scale all sizes so that $X = 7$. So

$$\text{every bin has load below } 6, \qquad h = 7 - p .$$

Let $t$ be the smallest load of $x$, let $T_0$ be a column of load $t$, and let $\Delta = 7 - t$. In the whole note we suppose $p \le 2$ and

$$1 < \Delta \le p \le 2, \qquad \text{so } \ h \ge 5, \qquad p - \Delta < 1 . \tag{201}$$

This is no loss. Because of $y$ the best makespan is below $6$, so it is below $X$. This is the general assumption of TWO_JOBS.md, so we can use the facts from there. The total size is below $6m$, so $t < 6$ and $\Delta > 1$. And $\Delta \le p$ is (4) in section 2 of TWO_JOBS.md. We have $T_0 \ne P$.

We call a job

* a *core* if its size is at least $p$,
* *medium* if its size is at least $\Delta$ and below $p$,
* *tiny* if its size is below $\Delta$.

The next facts are proved in TWO_JOBS.md. They are (3) and (2) in section 2, and Lemma E, Corollary E1 and Corollary E2 in section 3, all with $U = \lbrace p \rbrace$. Let $T$ be a column other than $P$.

$$\text{Every job of } T \text{ has size at least } \ell(T) - t . \tag{202}$$

$$\text{If } S \subseteq T \text{ and } \ell(S) < p , \text{ then } \ell(T) - \ell(S) \ge h . \tag{203}$$

$$\text{If } S \subseteq T \text{ and } p - \Delta < \ell(S) < p , \text{ then every job of } T \text{ outside } S \text{ is at least } \Delta . \tag{204}$$

$$\text{The tiny jobs of } T \text{ have total size less than } p , \text{ and the other jobs of } T \text{ have total size at least } h . \tag{205}$$

$$\text{If } T \text{ has two or more tiny jobs, then each of them is at most } p - \Delta . \tag{206}$$

**(207) Medium jobs.** *If a column* $T \ne P$ *has a medium job* $g$, *then* $T$ *has no tiny job, and* $\ell(T) - g \ge h$.

*Proof.* By (201) $p - \Delta < 1 < \Delta \le g < p$. So (204) for $S = \lbrace g \rbrace$ gives the first claim, and (203) gives the second one. ∎

**(208) Comparing loads.** Suppose some loads are replaced by the same number of loads with the same sum. Suppose that for every $k$ the sum of the $k$ largest new loads is at most the sum of the $k$ largest old loads. If the new loads are not the same numbers as the old ones, then the sum of squares becomes smaller.

*Proof.* Let $o_1 \ge \dots \ge o_n$ be the old loads and $w_1 \ge \dots \ge w_n$ the new ones. Let $s_k = (o_1 + \dots + o_k) - (w_1 + \dots + w_k) \ge 0$. So $s_n = 0$. Then

$$\sum o_i^2 - \sum w_i^2 = \sum (o_i - w_i)^2 + 2 \sum w_i(o_i - w_i) = \sum (o_i - w_i)^2 + 2 \sum_{k < n} (w_k - w_{k+1}) s_k > 0 .$$

The last sum comes from summation by parts, and the first sum is positive. ∎

For three loads the condition says: the largest new load is at most the largest old one, and the least new load is at least the least old one.

The sum of squares of $x$ is as small as possible. So no rearrangement of some columns of $x$ can have the properties in (208).

## 3. Proof of Theorem U3

Suppose the conditions of Theorem U3 hold and $X > 7C/6$. Then $C < 6$ in our scale, so we can take the best schedule in condition (i) for $y$. So *no bin has three cores*. We have $p \le C/3 < 2$ and $t < C < 6$. Condition (ii) says $t \le p + 2C/3$. So

$$p + \Delta = 7 + p - t \ge 7 - \tfrac23 C > 3, \qquad \text{and} \quad p > \tfrac32 \ \text{ because } \ \Delta \le p . \tag{209}$$

Also $11X/21 = \tfrac{11}{3}$ and $h > 5$.

### 3.1 Light columns

A *light column* is a column other than $P$ that has at most one core and no job of size at least $h$.

**(210)** A light column has no tiny job. It has either exactly one core and at least two medium jobs, or exactly six medium jobs and no core.

*Proof.* Let $M$ be a light column. If it had no medium job, its cores would have total size at least $h$ by (205), but it has at most one core, and this is smaller than $h$. So $M$ has a medium job, and by (207) it has no tiny job. Suppose $M$ has a core. If there were only one medium job, (207) would give that the core is at least $h$. So there are at least two medium jobs. Suppose $M$ has no core. After removing one medium job the others have total size at least $h > 5$, and each is smaller than 2. So $M$ has at least four jobs. By (iv) it does not have four or five. It has at most six, because each is larger than 1 and the load is at most 7. ∎

For a light column $M$ and two of its medium jobs $g_1, g_2$ put $G = \ell(M) - g_1 - g_2$. By (207)

$$G + g_1 \ge h, \qquad G + g_2 \ge h, \qquad \text{so } \ G \ge h - g_2 > 7 - 2p > 3 . \tag{211}$$

We also write $G$ for the set of the other jobs of $M$.

### 3.2 Three weights

We use weights that depend only on the size of a job. So all jobs together have the same weight in $x$ and in $y$. If every bin has weight at most 1 and $P$ has weight above 1, then some column other than $P$ has weight below 1, because $x$ and $y$ have the same number of machines. We call such a column *deficient* for this weight.

Let $\theta$ and $\mu$ be numbers with

$$\tfrac73 \le \theta \le \tfrac52, \qquad \Delta \le \mu < p, \qquad \mu \ge 6 - 2\theta . \tag{212}$$

The three weights are 0 below the first number of their line, and then they are as follows.

| weight | values |
|---|---|
| $w_1$ | $1/2$ from $p$, $\ 1$ from $h$ |
| $w_2$ | $1/5$ from $\Delta$, $\ 2/5$ from $p$, $\ 3/5$ from $3$, $\ 1$ from $h$ |
| $w_3$ | $1/6$ from $\mu$, $\ 1/3$ from $p$, $\ 1/2$ from $\theta$, $\ 2/3$ from $6 - \theta$, $\ 1$ from $h$ |

(The numbers in each line increase, because $p < 2 < \theta < 6 - \theta \le \tfrac{11}{3} < h$.)

**(213)** Every bin has weight at most 1 for each of these weights, and $P$ has weight above 1.

*Proof.* $P$ has the weights $\tfrac32$, $\tfrac75$ and $\tfrac43$. In a bin with a job of size at least $h$ less than 1 is left. So all other jobs are tiny, and the weight is 1. Now consider a bin without such a job. It has at most two cores. So its weight $w_1$ is at most 1.

*The weight* $w_2$. Suppose there is a job of size at least 3. Less than 3 is left. By (209) this is not enough for a core and a medium job or for two cores, and it is not enough for three medium jobs. So the weight is at most $\tfrac35 + \tfrac25$. Now let all jobs be smaller than 3.

* With two cores there is at most one medium job, because $2p + 2\Delta > 6$. The weight is at most $\tfrac45 + \tfrac15$.
* With one core there are at most three medium jobs, because $p + 4\Delta > 3 + 3$. The weight is at most $\tfrac25 + \tfrac35$.
* Without a core there are at most five medium jobs, because $6\Delta > 6$. The weight is at most 1.

*The weight* $w_3$. We count only jobs of size at least $\mu$. Medium jobs below $\mu$ have weight 0. By (209) $p + \mu > 3$.

*Suppose the largest job is at least* $6 - \theta$. Less than $\theta \le \tfrac52$ is left. So there is one more core, which is smaller than $\theta$, and nothing else, or there are at most two medium jobs. The weight is at most $\tfrac23 + \tfrac13$.

*Suppose the largest job is at least* $\theta$ *and below* $6 - \theta$.

* If there is a second job of size at least $\theta$, less than $6 - 2\theta \le \mu$ is left. The weight is $\tfrac12 + \tfrac12$.
* If there is a second core and it is smaller than $\theta$, there is no third core. There is at most one medium job, because $\theta + p + 2\mu > \theta + 3 + \mu \ge 9 - \theta > 6$. The weight is at most $\tfrac12 + \tfrac13 + \tfrac16$.
* If there is no second core, there are at most three medium jobs, because $\theta + 4\mu \ge 24 - 7\theta > 6$. The weight is at most $\tfrac12 + \tfrac36$.

*Suppose all jobs are smaller than* $\theta$.

* With two cores there are at most two medium jobs, because $2p + 3\mu > 6 + \mu$. The weight is at most $\tfrac23 + \tfrac26$.
* With one core there are at most four medium jobs, because $p + 5\mu > 3 + 4\mu > 6$. The weight is at most $\tfrac13 + \tfrac46$.
* Without a core there are at most five medium jobs, because $6\mu > 6$. The weight is at most $\tfrac56$. ∎

A column that is deficient for $w_1$ has at most one core and no job of size at least $h$. So it is light. So **there is a light column**.

### 3.3 The first pair

**(214)** There is a column $A_0 = \lbrace a_0, b_0 \rbrace \ne P$ with $p \le b_0 \le a_0 < 3$ and no other job.

*Proof.* Let $T$ be a deficient column for $w_2$. It has no job of size at least $h$. We show that it is not light, with (210). Suppose it has one core $g$ and exactly two medium jobs. Then $g > 3$ by (211), and the weight is $\tfrac35 + \tfrac25$. With one core and at least three medium jobs the weight is at least $\tfrac25 + \tfrac35$. With six medium jobs it is $\tfrac65$. So $T$ is not light, and it has at least two cores. Three cores weigh at least $\tfrac65$. So it has exactly two. If one of them were at least 3, the weight would be at least $\tfrac35 + \tfrac25$. So both are smaller than $3 < \tfrac{11}{3}$. By (iii) there is no other job. ∎

### 3.4 The first exchange

**(215)** For every light column $M$ and any two of its medium jobs $g_1, g_2$ we have $G > 4$, and so $g_1 + g_2 < 3$.

*Proof.* Suppose $G \le 4$. The column $M$ has at most one core, so $M \ne A_0$. Replace $P$, $M$ and $A_0$ by

$$\lbrace h, g_1 \rbrace, \qquad G \cup \lbrace a_0 \rbrace, \qquad \lbrace b_0, p, g_2 \rbrace .$$

*The new loads are below 7.* They are $7 - (p - g_1) < 7$, and $G + a_0 < 4 + 3$, and $b_0 + p + g_2 < 3 + 2 + 2$.

*The new loads are at least* $a_0 + b_0$. This number is below 6. First, $h + g_1 > 5 + 1$. Second, $G > 3 > b_0$. Third, by (211) $p + g_2 \ge p + h - G = 7 - G \ge 3 > a_0$.

The old loads are 7, $\ell(M) = (G + g_2) + g_1 \ge h + g_1 > 6$ and $a_0 + b_0 < 6$. So the largest load becomes smaller, and the least load does not become smaller. This contradicts (208). So $G > 4$. Then $g_1 + g_2 = \ell(M) - G < 7 - 4$. ∎

**(216)** Let $\theta$ and $\mu$ be as in (212), and suppose that all medium jobs of all light columns are at least $\mu$. Then there is a column $\lbrace a, b \rbrace \ne P$ with two cores $a \le b$, with $a < \theta$ and $b < 6 - \theta$, and with no other job.

*Proof.* Let $T$ be a deficient column for $w_3$. It has no job of size at least $h$. We show that it is not light. Suppose it is.

* If it has one core $g$ and exactly two medium jobs, then $g > 4 > 6 - \theta$ by (215), and the weight is $\tfrac23 + \tfrac26$.
* If it has one core $g$ and exactly three medium jobs, then the least of them is smaller than $\tfrac32$ by (215). The core and this least medium job together are the number $G$ for the other two medium jobs. So $g > 4 - \tfrac32 = \tfrac52 \ge \theta$, and the weight is at least $\tfrac12 + \tfrac36$.
* If it has one core and at least four medium jobs, the weight is at least $\tfrac13 + \tfrac46$.
* If it has six medium jobs, the weight is 1.

So $T$ is not light, and it has at least two cores. Three cores weigh at least 1. So it has exactly two cores $a \le b$. If $b \ge 6 - \theta$, they weigh at least $\tfrac13 + \tfrac23$. If $a \ge \theta$, they weigh at least $\tfrac12 + \tfrac12$. So $a < \theta$ and $b < 6 - \theta \le \tfrac{11}{3}$. By (iii) there is no other job. ∎

Let $\mu_0$ be the smallest medium job in all light columns. So $\mu_0 \ge \Delta > 1$.

### 3.5 The case $\mu_0 < 4/3$

Let $M$ be a light column that contains $\mu_0$. We write $g$ for this job and put $g_2 = g$. Let $g_1$ be any other medium job of $M$, and let $G$ be as above. We use (216) with

$$\theta = 3 - \tfrac12 g, \qquad \mu = g = 6 - 2\theta .$$

As $1 < g < \tfrac43$, we have $\tfrac73 < \theta < \tfrac52$. So there is a column $A = \lbrace a, b \rbrace$ with $a < 3 - \tfrac12 g$ and $b < 3 + \tfrac12 g$.

**First suppose** $A = A_0$. Then both jobs are smaller than 3, and one is smaller than $3 - \tfrac12 g$. So $6 - \ell(A) > \tfrac12 g$. But $6 - \ell(A) \le 6 - t = \Delta - 1$. So $\Delta > 1 + \tfrac12 g \ge 1 + \tfrac12 \Delta$. This gives $\Delta > 2$, a contradiction.

**Now let** $A \ne A_0$. The columns $P$, $M$, $A_0$ and $A$ are different. Replace them by

$$\lbrace h, g_1 \rbrace, \qquad G \cup \lbrace p \rbrace, \qquad \lbrace a, b_0, g \rbrace, \qquad \lbrace a_0, b \rbrace .$$

We compute with the numbers $\text{load} - 6$. The sum of their squares and the sum of squared loads change by the same amount. Put $q = p - g_1$ and $e = \ell(M) - 6$. Then $0 < q < 1$. By (207) $\ell(M) \ge h + g_1 = 7 - q$, so $e \ge 1 - q$. Further put

$$c_0 = 6 - a_0 - b_0 > 0, \qquad c_1 = 6 - a - b > 0, \qquad c = c_0 + c_1 .$$

Both $c_0$ and $c_1$ are at most $6 - t = \Delta - 1 < g$. So $0 < c < 2g$.

The old numbers are $1$, $e$, $-c_0$ and $-c_1$. The new ones are

$$1 - q, \qquad e - (g - q), \qquad u_1 = a + b_0 + g - 6 < \tfrac12 g, \qquad u_2 = a_0 + b - 6 < \tfrac12 g , \qquad \text{with } \ u_1 + u_2 = g - c .$$

*The first two.* As $g > 1 > q$ and $e \ge 1 - q$,

$$(1-q)^2 + (e - (g-q))^2 - 1 - e^2 \ \le\ -2q + q^2 - 2(1-q)(g-q) + (g-q)^2 = g^2 - 2g .$$

*The last two.* The numbers $u_1$ and $u_2$ have the sum $g - c$, and both are at most $\tfrac12 g$. So $u_1^2 + u_2^2$ is at most its value for $u_1 = \tfrac12 g$ and $u_2 = \tfrac12 g - c$. Also $c_0^2 + c_1^2 \ge \tfrac12 c^2$. So

$$u_1^2 + u_2^2 - c_0^2 - c_1^2 \ \le\ \tfrac12 g^2 - gc + c^2 - \tfrac12 c^2 = \tfrac12(g - c)^2 \le \tfrac12 g^2 .$$

Together the sum of squares changes by at most $\tfrac32 g^2 - 2g = g(\tfrac32 g - 2) < 0$, because $g < \tfrac43$. This is a contradiction.

### 3.6 The case $\mu_0 \ge 4/3$

We use (216) with $\theta = \tfrac52$ and $\mu = \mu_0$. Then $6 - 2\theta = 1 < \mu$. So there is a column $A = \lbrace a, b \rbrace$ with $a < \tfrac52$ and $b < \tfrac72$. Let $M$ be any light column, and let $g_1 \ge g_2$ be two of its medium jobs. By (215) $g_2 < \tfrac32$ and $G > 4$. Also $G \le 7 - 2 \cdot \tfrac43 = \tfrac{13}{3}$. Replace $P$, $M$ and $A$ by

$$\lbrace h, g_1 \rbrace, \qquad G \cup \lbrace a \rbrace, \qquad \lbrace b, p, g_2 \rbrace .$$

*The new loads are below 7.* They are $7 - (p - g_1)$, and $G + a < \tfrac{13}{3} + \tfrac52 < 7$, and $b + p + g_2 < \tfrac72 + 2 + \tfrac32 = 7$.

*The new loads are at least* $a + b$. This number is below 6. First, $h + g_1 > 6$. Second, $G > 4 > b$. Third, $p + g_2 \ge 7 - G \ge \tfrac83 > a$.

The old loads are 7, $\ell(M) > 6$ and $a + b < 6$. So we have a contradiction to (208) as in section 3.4. This proves Theorem U3. ∎

## 4. Theorems U1 and U2: the argument

The program proves the following two statements.

**Proposition 1.** *There are no* $x$, $y$ *and* $P$ *as in section 2 with* $\tfrac54 \le \Delta \le \tfrac32$ *such that every bin has at most two cores.*

**Proposition 2.** *There are no* $x$, $y$ *and* $P$ *as in section 2 with* $\tfrac65 \le \Delta \le \tfrac54$ *and* $p \le \tfrac53$ *such that every bin has at most two cores.*

**Proof of the precise forms of Theorems U1 and U2.** Suppose the claim is false. Then there is a schedule $y$ as in section 2 in which every bin has at most two cores. In the scale $X = 7$ the first condition says $p \le 2$ and $t \le \tfrac{23}{4}$, so $\Delta \ge \tfrac54$. If $\Delta \ge \tfrac32$, then $t \le \tfrac{11}{2} = 11X/14$. This contradicts the precise form of Theorem H in TWO_JOBS.md: *if* $p \le 2X/7$ *and some load is at most* $11X/14$, *then every schedule with makespan below* $6X/7$ *has a machine with at least three jobs of size at least* $p$. If $\Delta \le \tfrac32$, this contradicts Proposition 1. The second condition says $p \le \tfrac53$ and $t \le \tfrac{29}{5}$, so $\Delta \ge \tfrac65$. If $\Delta \ge \tfrac54$, we are in the first case. Otherwise this contradicts Proposition 2. ∎

We now explain how the propositions are proved. Suppose there are such $x$, $y$ and $P$.

### 4.1 Columns without a big job

Let $T \ne P$ be a column without a job of size at least $h$. (It can be $T_0$.)

**(217)**

* (a) The load of $T$ is at least $t$ and at most 7. Every job $g$ of $T$ has $\ell(T) - g \le t$.
* (b) If $T$ has a medium job $g$, then $T$ has no tiny job, and $\ell(T) - g \ge h$.
* (c) If $T$ has no medium job, its cores have total size at least $h$.
* (d) If $T$ has at least two tiny jobs, let $r_2$ be a smallest one, and let $r_1$ be the total size of all others. Then $r_2 \le r_1 \le p - \Delta$.
* (e) $T$ has at least two and at most six jobs that are not tiny.

*Proof.* (a) is (202) and the choice of $t$. (b) is (207). (c) is (205).

(d) By (206) every tiny job is at most $p - \Delta$. Add all tiny jobs except $r_2$, one at a time. Suppose the total exceeds $p - \Delta$ at some moment, for the first time. Then it is at most $2(p - \Delta)$. This is less than $p$, because $p - \Delta < 1 < \Delta$. So by (204) every other job of $T$ is at least $\Delta$. But $r_2$ is another job and is tiny. So $r_1 \le p - \Delta$.

(e) Every job that is not tiny is at least $\Delta > 1$, and the load is at most 7. So there are at most six. If there is no medium job, the cores have total size at least $h$ and each is smaller than $h$, so there are at least two. If there is a medium job, then by (b) the other jobs have total size at least $h > 0$ and are not tiny. ∎

So the tiny jobs of $T$ can be described as: none, or a single job, or two *packets* $r_1 \ge r_2$, where $r_2$ is a job. In the rearrangements below a packet is moved as a whole.

The *kind* of such a column is the pair (number of cores, number of medium jobs). Only columns other than $P$ without a job of size at least $h$ have a kind.

### 4.2 Weights

As in section 3 we use weights that depend only on the size of a job. They are step functions. The steps depend on $p$ and $\Delta$. In the program the values are integers, and the largest weight that a bin may have is an integer $W$. Jobs of size at least $h$ have weight $W$, and cores have positive weight. So $P$ has weight above $W$. If every bin has weight at most $W$, then some column $T \ne P$ has weight below $W$. It has no job of size at least $h$. So (217) applies to it.

The first weight is always the same: it is 0 below $p$, 1 from $p$ to below $h$, and 2 from $h$ on, with $W = 2$. Every bin has weight at most 2, because a job of size at least $h \ge 5$ leaves less than $1 < p$. So there is a column of weight at most 1. It has no job of size at least $h$ and at most one core. As in section 3 we call such a column *light*. By (217) (e) a light column has one of the ten kinds

$$(0,2), (0,3), (0,4), (0,5), (0,6), (1,1), (1,2), (1,3), (1,4), (1,5) . \tag{218}$$

The program excludes these kinds one after the other. When all ten are excluded, we have a contradiction.

### 4.3 Re-deals

A *re-deal* takes the jobs of $P$ and of one, two or three other columns and puts them on the same machines in a new way. It may also use $T_0$: then $T_0$ receives jobs, but its own jobs stay. At most four machines take part. By (208) a re-deal makes the sum of squares smaller if some simple linear inequalities hold (section 5.5). As $x$ is a least-squares schedule, at least one of these inequalities fails. So we get a case distinction. In each case we know one more linear inequality.

### 4.4 Trees

The program starts with one light column of a given kind. It knows some linear inequalities for $p$, $\Delta$ and the sizes of the jobs. Then there are three possibilities. Either these inequalities contradict each other. Or it makes a case distinction with a re-deal. Or it uses a new weight: then some column has weight below $W$. This is one of the known columns or a new one, and there are finitely many possibilities for the steps in which its jobs lie. In each case we get more inequalities and perhaps a new known column. A certificate is a finite tree of such steps in which every branch ends with a contradiction.

## 5. The certificates

The folder `two-jobs-more` contains two certificate files.

| file | proves | cells | leaves | bytes |
|---|---|---|---|---|
| `cells_1.txt.xz` | Proposition 1 | 192 | 2,382,100 | 8,245,844 |
| `cells_2.txt.xz` | Proposition 2 | 28 | 98,825 | 387,640 |

They are text files, compressed with `xz`. This section describes the format completely. All numbers in the files are integers.

### 5.1 Forms, variables and conditions

**Forms.** A *form* is written as three integers $a_0, a_1, a_2$ with commas between them. It means the number $(a_0 + a_1p + a_2\Delta)/24$. For example `0,24,0` is $p$, `0,0,24` is $\Delta$, `168,-24,0` is $h$, and `72,0,-12` is $3 - \Delta/2$.

**Variables.** The variables are numbered. Variable 0 is $p$ and variable 1 is $\Delta$. When a new column becomes known, its jobs get the next free numbers: first the jobs that are not tiny, in nonincreasing order, and then the packets (one tiny job, or $r_1$ and $r_2$ in this order).

**Conditions.** At every node of a tree there is a list of linear inequalities between the variables, some of them strict. They are numbered $0, 1, 2, \dots$ New conditions are always added at the end of the list. In the whole section $h$ stands for $7 - p$ and $t$ stands for $7 - \Delta$. We write $\ell_i$ for the load of the known column number $i$, that is, the sum of its variables.

### 5.2 A file and a cell

A file is a list of *cells*. A cell consists of these lines, in this order:

1. one line `C`;
2. one or more lines `F`;
3. ten *blocks*. Each block is a line `R` followed by the lines of one tree.

**Line** `C p1 p2 d1 d2 form form ...` The cell is the set of all $(p, \Delta)$ with

$$p_1 \le 1920\ p \le p_2, \qquad d_1 \le 1920\ \Delta \le d_2, \qquad 1 \le \Delta \le p \le 2, \qquad \text{every listed form} \ge 0 .$$

There may be no form. The list of conditions starts with these inequalities. Conditions 0 to 6 are $p_1 \le 1920p$, $\ 1920p \le p_2$, $\ d_1 \le 1920\Delta$, $\ 1920\Delta \le d_2$, $\ 1 \le \Delta$, $\ \Delta \le p$, $\ p \le 2$. Then come the forms in their order.

**Line** `F W form=value form=value ...` This is a weight. The weights of a cell are numbered $0, 1, 2, \dots$ in their order. The forms $f_0, f_1, \dots, f_n$ are the places of the steps, and $v_0, \dots, v_n$ are the values. A job has weight 0 if it is smaller than $f_0$. It has weight $v_i$, and we say that it lies in *class* $i$, if $f_i \le$ size $< f_{i+1}$. It has weight $v_n$ and lies in class $n$ if its size is at least $f_n$. The forms $\Delta$ and $p$ must occur, with $\Delta$ before $p$, and $f_n$ must be $h$ with $v_n = W$. The values must be as in (W1) of section 6. We write $i_\Delta$ and $i_p$ for the places of $\Delta$ and $p$ in the list. Weight 0 must be the first weight of section 4.2, that is, `F 2 0,0,24=0 0,24,0=1 168,-24,0=2`.

**Line** `R c m e` This starts the block for the kind $(c, m)$. Every kind in (218) must occur exactly once. The number $e$ from 0 to 10 is a label that is explained in section 5.6. The first known column, number 0, has this kind and no tiny job. Its conditions are added as for a new column in section 5.4, with weight 0 and with the cores in class 1 and the medium jobs in class 0. Then the tree of the block follows.

**Trees.** A tree is written in the usual order: first the line of its top node, then the trees of the children, one after the other. There are three kinds of nodes, `W`, `M` and `L`.

### 5.3 Conditions for a new column

Let the new column have $c$ cores and $m$ medium jobs. Let its variables be $b_1, \dots, b_{c+m}$ for the jobs that are not tiny, and then its packets. Let $\ell$ be its load. The following conditions are added, in this order.

1. $b_{i+1} \le b_i$ for $i = 1, \dots, c+m-1$.
2. If $c > 0$: $\ p \le b_c$.
3. If $m > 0$: $\ b_{c+1} < p$, and then $\Delta \le b_{c+m}$.
4. $\ell \le 7$.
5. $t \le \ell$.
6. $\ell - g \le t$, where $g$ is the last variable of the column. (This is the smallest job, or $r_2$.)
7. If $m > 0$: $\ h \le \ell - b_{c+1}$. If $m = 0$: $\ h \le b_1 + \dots + b_c$.
8. If there is one packet $r$: $\ r < \Delta$. If there are two: $\ r_2 \le r_1$, and then $r_1 \le p - \Delta$.

### 5.4 Nodes with a weight

**Line** `W i` The weight number $i$ is used. Let $W$, $f_j$, $v_j$ be its data.

A *pattern* describes a column without a job of size at least $h$ by classes. It is a list $j_1 \ge j_2 \ge \dots \ge j_k$ of classes with $i_\Delta \le j \le n - 1$ for the jobs that are not tiny, and a description of the tiny jobs. A job is a core if its class is at least $i_p$, and medium if its class is below $i_p$. If there is a medium job, there are no tiny jobs. Otherwise there are the following variants, in this order:

* no tiny job;
* one tiny job in class $s$, for $s = -1, 0, 1, \dots, i_\Delta - 1$. Here class $-1$ means: smaller than $f_0$;
* two packets.

The *counted weight* of a pattern is the sum of the values of its classes, including the class of a single tiny job (with the value 0 for class $-1$). Two packets count as 0. Only patterns with counted weight below $W$ are used.

The children of the node are:

* first, for each known column in the order of their numbers, one child for each pattern that has the same number of cores, medium jobs and packets as this column;
* then one child for each pattern with $2 \le k \le 6$, which describes a new known column with these cores, medium jobs and packets. Patterns whose kind is the kind of an *earlier* block of this cell are left out.

The patterns are ordered by the list $j_1, \dots, j_k$ as in a dictionary. Here a larger class comes before a smaller class, and a list comes before its continuations. For the same list the variants have the order given above.

*Conditions for a known column.* For each job that is not tiny, with variable $b$ and class $j$: $\ f_j \le b$ and then $b < f_{j+1}$. Then, if the column has exactly one packet $r$ and $i_\Delta > 0$: $\ f_s \le r$ (only if $s \ge 0$) and then $r < f_{s+1}$.

*Conditions for a new column.* First the conditions of section 5.3. Then, in some cases, the condition of section 5.6. Then the conditions for the classes, as for a known column.

### 5.5 Nodes with a re-deal

**Line** `M v cols low second digits order...`

* `cols` is a list of one, two or three different known columns, separated by commas. At the end there may be `,t`, which means that $T_0$ also takes part.
* Let $q$ be the number of machines: one for $P$, one for each known column in the list, and one more for $T_0$. At most four are allowed.
* `digits` has one digit for the job $p$, and then one digit for each variable of the columns in `cols`, in the order of the list and in the order of the variables. A digit between 0 and $q - 1$ says on which machine the job or packet is put. Machine 0 already contains $h$. If $T_0$ takes part, machine 1 is $T_0$, with the load $t$. All other machines are empty at the start. Let $w_0, \dots, w_{q-1}$ be the new loads.
* `low` is `t` if $T_0$ takes part, and then we put $o = t$. Otherwise it is the number $i$ of a column in the list, and $o = \ell_i$.
* `second` is the number $i$ of a column in the list if $q = 4$, and then $o' = \ell_i$. Otherwise it is `-`.
* `v` is `A` or `B`. For $q = 2$ only `A` is allowed.

The *goals* are the following inequalities, numbered $0, 1, 2, \dots$ in this order.

1. If $T_0$ takes part: $\ t < \ell_i$ for each column $i$ in the list.
2. For $k = 0, \dots, q-1$: $\ o < w_k$ in version `A`, and $o \le w_k$ in version `B`.
3. If $q \ge 3$, for $k = 0, \dots, q-1$: $\ w_k \le 7$ in version `A`, and $w_k < 7$ in version `B`.
4. If $q = 4$, for all pairs $k < l$ in the order $01, 02, 03, 12, 13, 23$: $\ w_k + w_l \le 7 + o'$.

`order` is a list of all goal numbers in some order $\nu_1, \nu_2, \dots, \nu_N$. The node has $N$ children. For child number $i$ the goals with the numbers $\nu_1, \dots, \nu_{i-1}$ and then the *negation* of the goal with the number $\nu_i$ are added to the conditions. (The negation of $u \le v$ is $v < u$, and the negation of $u < v$ is $v \le u$.)

### 5.6 Labels

If the label $e$ of a block is not 0, the first known column is chosen in a special way among all columns of its kind, and we get one more condition for later columns of the same kind. Let $b_1, \dots, b_{c+m}$ be the jobs of a column of this kind, in nonincreasing order. Let

| $e$ | quantity $Q$ |
|---|---|
| 1, 2 | the smallest medium job $b_{c+m}$ |
| 3, 4 | the largest medium job $b_{c+1}$ |
| 5, 6 | the load |
| 7, 8 | the second smallest job $b_{c+m-1}$ |
| 9, 10 | the largest job $b_1$ |

For odd $e$ the first column is one with the smallest $Q$, and for even $e$ one with the largest $Q$. When a new column has the same kind as the first one, the condition $Q(\text{first}) \le Q(\text{new})$ is added for odd $e$, and $Q(\text{new}) \le Q(\text{first})$ for even $e$.

### 5.7 Leaves

**Line** `L a b c ...` Each word is the number of a condition, or `v` followed by the number of a variable. The word `v3` stands for the inequality $0 \le$ (variable 3). The program writes each listed inequality as $E \le 0$ or $E < 0$, where $E$ is a linear expression. It looks for multipliers, not all 0, for which all variables cancel in the sum of the multiples. They must be unique up to a common factor, and they must be at least 0. The sum is then a number $s$, and the inequalities say $s \le 0$, or $s < 0$ if a strict inequality has a positive multiplier. The leaf is accepted if this is false.

### 5.8 An example

The file `cells_2.txt.xz` begins with

```
C 2240 2320 2240 2320 -72,0,60
F 2 0,0,24=0 0,24,0=1 168,-24,0=2
```

and after three more lines `F` the first block is

```
R 1 5 0
L 7 9 10 11 12 13 14 15 16
```

The form in line `C` says $-72 + 60\Delta \ge 0$, that is, $\Delta \ge \tfrac65$. This is condition 7. The block is about a light column with one core and five medium jobs. Its variables have the numbers 2 to 7, and we call them $b_1, \dots, b_6$. Conditions 8 to 12 say $b_1 \ge b_2 \ge \dots \ge b_6$. Conditions 13 to 16 are $p \le b_1$, $\ b_2 < p$, $\ \Delta \le b_6$ and $b_1 + \dots + b_6 \le 7$. The leaf says that these contradict each other. Indeed all six jobs are at least $\Delta \ge \tfrac65$, and $b_1 \ge p > b_2$. So the load is larger than $6 \cdot \tfrac65 > 7$.

## 6. What the program checks, and why this is enough

The program is [`check_two_jobs_more.py`](two-jobs-more/check_two_jobs_more.py). It uses only integers and fractions.

**The corners of a cell.** The cell is a convex polygon. The program computes its corners exactly, and it requires that the cell has interior points. A form is linear in $(p, \Delta)$. So if an inequality between forms holds at all corners, it holds in the whole cell.

**Weights.** For every line `F` the program checks the following.

* (W1) The forms and values are as in section 5.2. The values do not decrease, $v_0 \ge 0$, and the value at $p$ is positive.
* (W2) At every corner $f_0 > 0$ and $f_0 \le f_1 \le \dots \le f_n$.
* (W3) Every list of classes (a class may be repeated) with at most two classes of number at least $i_p$ and with total value above $W$ has lower ends $f_j$ whose sum is at least 6 at every corner. The program goes through all such lists. It does not continue a list as soon as its sum is at least 6 at every corner.

**(219)** *If a weight is accepted and* $(p, \Delta)$ *lies in the cell, then every bin with at most two cores has weight at most* $W$, *and* $P$ *has weight above* $W$.

*Proof.* Consider the classes of the jobs of a bin that are at least $f_0$. At most two of them have a number of at least $i_p$, because such jobs are cores. If the total value were above $W$, the lower ends would have a sum of at least 6 by (W3). But the load is below 6. The job $h$ has weight $W$, and $p$ has positive weight. ∎

So some column other than $P$ has weight below $W$, and it has no job of size at least $h$.

**Situations.** Fix a cell. A *situation* at a node of a tree consists of the following: schedules $x$ and $y$ and a column $P$ as in section 2 such that every bin has at most two cores and $(p, \Delta)$ lies in the cell; and different columns of $x$ other than $P$ and without a job of size at least $h$, one for each known column of the node, with the right kind and the right number of packets. We require that all conditions of the node hold. We also require that no column of $x$ is a light column whose kind belongs to an earlier block of the cell. Finally, if the label is not 0, the first known column is extremal among all columns of its kind, as in section 5.6.

**Claim.** If the program accepts a tree, there is no situation at its top node.

*Proof.* We use induction on the size of the tree.

*Node* `L`. All listed inequalities hold in every situation. (The variables are sizes, so they are at least 0.) Their sum with the multipliers is false. So there is no situation. Nothing is assumed about where the list comes from.

*Node* `M`. Suppose there is a situation. We show that not all goals hold. As in section 5.5 let $q$ be the number of machines. Let $L_1$ be the largest old load among the columns in the list, and let $L_0$ be the least old load of all machines that take part. If $T_0$ takes part and the goals in point 1 hold, then $T_0$ is different from the columns in the list. It is different from $P$. So the re-deal is possible. The old and the new loads have the same sum. We have $o \ge L_0$. So if all goals hold, we get the following.

* The least new load is at least $L_0$, and in version `A` it is larger. So the sum of the $q - 1$ largest new loads is at most the sum of the $q - 1$ largest old loads.
* For $q = 2$ this is all that is needed in (208).
* For $q \ge 3$ the largest new load is at most $7$, which is the largest old load. In version `B` it is smaller.
* For $q = 4$ the two largest new loads have a sum of at most $7 + o' \le 7 + L_1$. This is at most the sum of the two largest old loads.

In version `A` the least load changes, and in version `B` the largest load changes. So by (208) the sum of squares becomes smaller, a contradiction. So some goal fails. Let $i$ be the place of the first one in the given order that fails. Then we have a situation at child number $i$. The program checks that the order contains every goal exactly once. So this contradicts the induction hypothesis.

*Node* `W`. Suppose there is a situation. By (219) there is a column $T \ne P$ of weight below $W$ without a job of size at least $h$. If $T$ has two packets, its tiny jobs count as 0 in the pattern. This only makes the counted weight smaller. So the classes of its jobs give a pattern with counted weight below $W$. If $T$ is one of the known columns, we have a situation at the child for this column and this pattern. Otherwise $T$ is a new column. By (217) it has between two and six jobs that are not tiny, and its tiny jobs are as described in section 4.1. By (217) and the definitions the conditions of section 5.3 hold. The condition of section 5.6 holds by the choice of the first column. The kind of $T$ does not belong to an earlier block. So we have a situation at the child for this pattern. This contradicts the induction hypothesis. ∎

**The end for one cell.** Suppose the program accepts all ten blocks, and there are $x$, $y$ and $P$ as in section 2 such that every bin has at most two cores and $(p, \Delta)$ lies in the cell. By section 4.2 there is a light column. Take the first block whose kind is the kind of some light column. Choose the first known column of this kind, as the label says. A light column without tiny jobs and with the kind $(c, m)$ satisfies all conditions that are added in section 5.2. (Every kind in (218) with $m \ge 1$ has no tiny job by (217) (b), and all ten kinds have $m \ge 1$.) So we have a situation at the top node of this block. This contradicts the Claim. So *no such* $x$, $y$, $P$ *exist for* $(p, \Delta)$ *in the cell.*

**Coverage.** Let $B$ be the region of Proposition 1, that is, $\tfrac54 \le \Delta \le \tfrac32$ and $\Delta \le p \le 2$; or the region of Proposition 2, that is, $\tfrac65 \le \Delta \le \tfrac54$ and $\Delta \le p \le \tfrac53$. The program takes the polygon $B$ and cuts away every accepted cell. It computes the area that is left with exact fractions, and this area is 0. Cells are closed sets. So the part of $B$ that lies in no cell is open in $B$. A nonempty part of this kind would have a positive area, because $B$ is a convex polygon with interior points. So every point of $B$ lies in an accepted cell. The areas of the two regions are $\tfrac{5}{32}$ and $\tfrac{53}{2400}$.

This proves Propositions 1 and 2, and so Theorems U1 and U2. ∎

**Running the program.** In the folder `two-jobs-more`:

```sh
python -I check_two_jobs_more.py 2
```

It needs Python 3.8 or newer and only the standard library. The number at the end is the number of processes. Without it one process is used. With two processes the check takes a few minutes on a desktop computer. For each file the program prints the number of accepted cells and the area that is not covered, and then `PROVED`. The last line should be `All checks passed.`

## 7. What is missing

* **Higher loads.** For $p \le C/3$ and a best schedule without three jobs of size at least $p$ on a machine, the bound $7/6$ is open if all loads are above $23C/24$ and $p > 5C/18$, and if all loads are above $29C/30$. In the scale $X = 7$ this is the case that $\Delta$ is close to 1. Our search for certificates became much harder there. For $\Delta < \tfrac65$ five jobs of size about $\Delta$ fit into a bin. We do not know whether certificates of this kind exist for all $\Delta > 1$.
* **The two shapes in Theorem U3.** We have no argument for columns with two cores and tiny or medium jobs, or for columns with four or five medium jobs, when the least load is close to $C$.
* **Best schedules with three such jobs on one machine.** This note says nothing about them. THIRD_JOB.md treats a part of this case.
* **All instances.** Nothing here gives a bound below $29/24$ for all instances. The 7/6 question is open.

**A limit of the method.** Every rearrangement in this note changes at most four machines. As explained in section 7 of TWO_JOBS.md, a theorem of Anders Houlberg shows that rearrangements of at most four machines alone cannot prove a bound below $11/9$ for all instances. So a proof of $7/6$ for all instances needs more than the methods of this note.

## 8. What was checked, and how

**The certificates.** The program accepts all 220 cells, with 2,480,925 leaves, and the coverage is complete. An AI referee wrote a second program from the description of the argument. It uses other methods for the corners of a cell, for the bins and for the multipliers, and another method for the coverage. It is not included here. It accepted the same 220 cells with the same numbers of leaves. At that time the cells were written in an older format, with names in place of numbers for the forms. We converted them to the format of section 5 by a program. The program that is given here was written for the new format. Later another AI referee wrote a third program from sections 5 and 6 of this text, before reading the program. It is not included either. It accepted the same 220 cells with the same numbers of leaves, and it confirmed the coverage in another way: it cuts the region into vertical strips in which no two edges of cells cross.

**Limits of these checks.** All three programs use the same facts from sections 2 and 4. So they do not protect against an error in these facts. The search program that found the certificates used floating-point numbers. The proof does not depend on it.

**Damaged certificates.** We made 1,328 changed copies of cells, each with one random change, and ran the program on them. It rejected 1,081 and accepted 247. All changes that remove or repeat a line, or change the number of a weight, the kind of a block, the column `low` or a cut of the cell, were rejected. (This is not a general rule: if the last line `F` of a cell is repeated, the result is still a correct proof.) Most accepted changes are of three types: version `A` changed to `B` or back (91), a different label (79), and one more condition listed in a leaf (45). The others change the bounds of a cell (14), a step or a value of a weight (12), a condition in a leaf (4), a digit (1) or the order of the children (1). Such changes can leave a correct proof. The program does not assume anything about where a certificate comes from, so an accepted certificate is a proof in any case. If one cell is removed from `cells_2.txt.xz`, the program finds a hole in 23 of the 28 cases. In the other five the cell is not needed. The referee with the third program also tried certificates that were written to deceive a checker, for example with weights that are too heavy for a bin, missing children, negative multipliers or a cell outside the region. Both programs rejected all of them.

**The written proofs.** AI referees re-derived the facts of section 4, the rules for the certificates and the proof of Theorem U3 line by line from the working notes on which this text is based. They found no error. For Theorem U3 two referees did this. They also tested its weights and exchanges with separate exact programs on random data and found no violation. The facts (217) were tested on the least-squares schedules of random small instances, also without a violation. These tests are not included here. The text itself was written afterwards. Then another AI referee re-derived all statements and proofs from the text alone. It found no error in them, and a few unclear or incomplete sentences were corrected. No human expert has checked the proofs.

**What comes from elsewhere.** All theorems use facts (202) to (206), which are proved in TWO_JOBS.md. Theorems U1 and U2 also use the precise form of Theorem H from there.

## 9. Credits

* Akaki Mamageishvili and Paolo Penna found the family with ratio tending to $7/6$ and proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* PythonProgrammer77 (GitHub) has Lean 4 code on a minimal counterexample with two jobs on the busiest machine ([pull request 422963](https://github.com/lefttosolve2/open-math-agents/pull/422963)). It builds on a reduction by nikcron ([pull request 422792](https://github.com/lefttosolve2/open-math-agents/pull/422792)). For $p \le 2X/7$ it leaves two open statements about a second schedule with all loads below $6X/7$: one for the case that some machine there has three jobs of size at least $p$, and one for the case that no machine has. We took this division into two cases from there, and this note is about the second statement. Their code also already contains some steps that we use, for integer sizes: fact (205) for the jobs that are not tiny, also after a medium job is taken away (the inequality in (207)), the bound of six such jobs in (217) (e), the numbers of medium jobs in a light column (a part of (210)), and the light column itself, found by the same count as with our first weight. We do not claim these steps as ours. See section 9 of [TWO_JOBS.md](TWO_JOBS.md) for details. The precise forms settle the second statement when the spread $X - t$ is at least $5X/28$, and for $p \le 5X/21$ when it is at least $6X/35$. TWO_JOBS.md had $3X/14$. Our proofs do not depend on their code. We read it for this comparison, but we did not compile it.
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). It is not used here. PythonProgrammer77's code names it as the source of the idea to keep only the jobs that are at least as large as the spread.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) shows that rearrangements of a bounded number of machines cannot give $7/6$ in general. See section 7.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
