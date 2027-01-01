# Least-squares schedules: two jobs on the busiest machine, and its smallest job

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. Nothing in this note is formally proved in Lean.

**The 7/6 question is still open.** This note proves $7/6$ under extra conditions, for every number of machines. It does not prove $7/6$ for all instances, and it gives no new bound for all instances.

This is a sequel to [PROOF.md](PROOF.md), which we call *the first note*. The question, its history and the definitions are explained there. From it we use only the notation and fact (1) of its section 3. Both are repeated in section 2. The companion note [PEAKS.md](PEAKS.md) treats a busiest machine with three or more jobs, and [SMALL_JOBS.md](SMALL_JOBS.md) treats instances with a gap in the job sizes. [BIG_JOBS.md](BIG_JOBS.md) gives bounds above $7/6$ when every job on the busiest machine is larger than $C/3$. None of them is needed here.

## 1. Results

Finitely many jobs are put on $m$ identical machines. The *load* of a machine is the total size of its jobs, and the *makespan* of a schedule is its largest load. $C$ is the best (smallest possible) makespan, and a *best schedule* is a schedule with makespan $C$. $x$ is a least-squares schedule, that is, a schedule whose sum of squared loads is as small as possible. $X$ is the makespan of $x$. The conjecture is $X \le 7C/6$.

All results hold for every number $m$ of machines and for all positive real job sizes. All proofs are by hand.

### The smallest job on the busiest machine

**Corollary M.** There is an absolute constant $\varepsilon_0 > 0$ with the following property. If some machine of load $X$ in $x$ has a job of size at most $(1/6 + \varepsilon_0)\ C$, then $X \le 7C/6$.

In other words: if $X > 7C/6$, then every job on a busiest machine is larger than $(1/6 + \varepsilon_0)\ C$.

For jobs of size at most $C/6$ this is easy, because every job on a busiest machine is larger than $X - C$ (see (4) below). The new part is that the limit can be moved a little above $C/6$. We know that $\varepsilon_0$ exists, but our proof does not give a value for it.

The corollary is the case $c = 1/6$ of the following theorem.

**Theorem M (margin).** For every $c > 0$ there is a number $\varepsilon(c) > 0$, which depends only on $c$, with the following property. If $X \ge (1+c)\ C$, then every job $p$ on a machine of load $X$ satisfies

$$p \ge (X - C) + \varepsilon(c)\ C .$$

So if the overload $X - C$ is at least $cC$, every job on a busiest machine is larger than the overload, by at least $\varepsilon(c)\ C$. This margin depends only on $c$ and $C$, and not on $m$ or on the jobs. Nothing is assumed about the number of jobs on this machine.

### Two jobs on the busiest machine

**Theorem H (two jobs).** Suppose that a machine of load $X$ in $x$ has exactly two jobs $h \ge p$, and that the following three conditions hold.

* $p \le C/3$.
* Some machine has load at most $11C/12$ in $x$.
* There is a best schedule in which no machine has three jobs of size at least $p$.

Then $X \le 7C/6$.

The first two conditions alone give $X \le 5C/4$ at once, because moving $p$ to a machine of least load does not help.

The proof gives a little more.

**Theorem H, precise form.** Suppose that a machine of load $X$ in $x$ has exactly two jobs $h \ge p$, that $p \le 2X/7$, and that some machine has load at most $11X/14$ in $x$. Then every schedule with makespan below $6X/7$ has a machine with at least three jobs of size at least $p$.

*Theorem H follows.* Suppose its conditions hold and $X > 7C/6$. Then $C/3 < 2X/7$ and $11C/12 < 11X/14$ and $C < 6X/7$. So the precise form applies, and every best schedule has a machine with three jobs of size at least $p$. This contradicts the third condition. ∎

**Theorem S (the shape of a counterexample).** Suppose $X > 7C/6$. Let $P$ be a machine of load $X$ in $x$ with exactly two jobs $h \ge p$. Suppose that $p \le C/3$ and that the least load $t$ of $x$ is at most $11C/12$. (It is enough that $p \le 2X/7$ and $t \le 11X/14$.) Put $\Delta = X - t$. Then $\Delta \le p$, and the following hold.

* (i) Every other machine has at most one job of size at least $\Delta$ and below $p$.
* (ii) Every other machine has a job of size at least $h$ or at least two jobs of size at least $p$.
* (iii) If another machine has a job $v$ with $p - \Delta < v < p$, then all its other jobs are at least $\Delta$.
* (iv) Every best schedule has a machine with at least three jobs of size at least $p$.

### What these theorems do not say

* Theorem S describes a hypothetical counterexample. It is not a bound, and it does not say that such a schedule exists.
* Theorems H and S say nothing if all loads of $x$ are above $11C/12$ and above $11X/14$. They also say nothing if $p$ is above $C/3$ and above $2X/7$.
* Theorem H says nothing if every best schedule has a machine with three jobs of size at least $p$. This happens in the family of Mamageishvili and Penna with ratio tending to $7/6$ (section 2 of the first note). There $C = 3k$ for an odd $k \ge 3$, the busiest machine has a job $p = k$, and the other loads are $3k - 1$. All $2k+2$ jobs are at least $k$. In a best schedule the largest job is alone, so the other $2k+1$ jobs lie on $k$ machines, and one of these has three jobs. For $k \ge 5$ the least load $3k-1$ is also above $11C/12$.
* We do not claim that the constants $11/12$, $11/14$ and $2/7$ are best possible.

## 2. Notation and simple facts

We write a job and its size with the same letter. For a set $S$ of jobs, $\ell(S)$ is its total size. The machines of $x$ are called *columns*. We identify a column with the set of its jobs.

From now on we assume $X > C$, because otherwise there is nothing to prove. We use these letters in the whole note.

* $P$ is a column of load $X$. If there are several, take any one of them. It has at least two jobs, because every single job is at most $C$.
* $t$ is the smallest load of $x$, and $T_0$ is a column of load $t$. The total size is at most $mC$ and one load is above $C$, so $t < C$. In particular $T_0 \ne P$.
* $\Delta = X - t > 0$ is the *spread*.

Letters that are introduced inside a lemma or a proof keep their meaning only there.

**(1) Exchange.** Let $T$ and $T'$ be two different columns, let $S \subseteq T$ and $S' \subseteq T'$, and let $\ell(S) > \ell(S')$. The sets may be empty. Then $\ell(T') - \ell(S') \ge \ell(T) - \ell(S)$.

This is proved in section 3 of the first note. We use it in three forms.

**(2)** *Let $U$ be a nonempty subset of $P$ with $U \ne P$, and put $\sigma = \ell(U)$. Let $T$ be a column other than $P$ and $S \subseteq T$ with $\ell(S) < \sigma$. Then $\ell(T) - \ell(S) \ge X - \sigma$.*

**(3)** *Every job $v$ of a column $T$ satisfies $v \ge \ell(T) - t$.* For $T = T_0$ this is clear. Otherwise use (1) for the job $v$ of $T$ and the empty subset of $T_0$.

**(4)** *Every job of $P$ is at least $\Delta$.* This is (3) for $T = P$. As $t < C$, every job of $P$ is larger than $X - C$.

## 3. Exchange lemmas

The lemmas of this section hold for every least-squares schedule with $X > C$. They do not mention best schedules, and they do not restrict the number of jobs in $P$.

### 3.1 A calculation

**(5)** *Let $0 < K < \Delta$ and $0 \le w \le K$. Put $\mu = \Delta - K + w$ and*

$$\varphi(v) = Kw + v(v - \Delta - w) .$$

*Then $\varphi(v) < 0$ for $\mu \le v < \Delta$. If $w > 0$, then also $\varphi(v) < 0$ for $\mu \le v \le \Delta + (1 - K/\Delta)w$.*

*Proof.* Inserting the values gives

$$\varphi(\mu) = -K(\Delta - K) < 0, \qquad \varphi(\Delta) = -(\Delta - K)w \le 0 .$$

Put $a = 1 - K/\Delta$. Then

$$\varphi(\Delta + aw) = Kw + (\Delta + aw)(aw - w) = w\left(K - (1-a)\Delta\right) - a(1-a)w^2 = -a(1-a)w^2 ,$$

because $(1-a)\Delta = K$. As $0 < K < \Delta$, we have $0 < a < 1$. So this value is strictly negative if $w > 0$.

The function $\varphi$ is convex, and $\mu \le \Delta$. A convex function that is negative at the left end of an interval and at most 0 at the right end is negative everywhere between, except perhaps at the right end. If it is negative at both ends, it is negative on the whole interval. This gives both claims. ∎

### 3.2 One column and the least load

**Lemma E.** Let $U$ be a nonempty subset of $P$ with $U \ne P$, and put $\sigma = \ell(U)$. Let $T$ be a column other than $P$, and let $S \subseteq T$ with

$$\sigma - \Delta < \ell(S) < \sigma .$$

Then every job of $T$ outside $S$ is at least $\Delta$.

*Sharper form.* Put $\delta = \sigma - \ell(S)$ and $w = \delta - (X - \ell(T))$. Then $w \ge 0$. If $w > 0$, every job of $T$ outside $S$ is larger than $\Delta + (1 - \delta/\Delta)w$.

In words: if a part of $T$ almost fills the place of $U$, then the rest of $T$ has no small jobs.

*Proof.* We have $0 < \delta < \Delta$. By (2) $\ell(T) \ge X - \delta$, so $w \ge 0$. Also $w \le \delta$, because $\ell(T) \le X$. As $\ell(T) \ge X - \delta > X - \Delta = t$, the columns $P$, $T$ and $T_0$ are different.

Let $v$ be a job of $T$ outside $S$. Move $S$ to $P$, move $U$ to $T$, and move $v$ to $T_0$. The new loads are

$$X - \delta, \qquad \ell(T) + \delta - v, \qquad t + v .$$

With $\ell(T) = X - \delta + w$ and $t = X - \Delta$, half the change of the sum of squares is

$$\delta w + v(v - \Delta - w) .$$

This is $\varphi(v)$ for $K = \delta$. By optimality it is not negative. By (3) $v \ge \ell(T) - t = \Delta - \delta + w = \mu$. So (5) gives both claims. ∎

**Corollary E1 (filling up).** Let $U$ and $\sigma$ be as in Lemma E. Let $T$ be a column other than $P$, let $F \subseteq T$ with $\ell(F) < \sigma$, and let $R$ be the set of all jobs of $T$ outside $F$ that are smaller than $\Delta$. Then $\ell(F) + \ell(R) < \sigma$, and the jobs of $T$ outside $F \cup R$ have total size at least $X - \sigma$.

*Proof.* Add the jobs of $R$ to $F$ one at a time. As long as the total is at most $\sigma - \Delta$, the next job keeps it below $\sigma$, because this job is smaller than $\Delta$. If the total is above $\sigma - \Delta$ and below $\sigma$, then by Lemma E no job smaller than $\Delta$ is left. So the total is still below $\sigma$ when all of $R$ has been added. This is the first claim. The second claim is (2) for $S = F \cup R$. ∎

This is close to the Domination Lemma of [PEAKS.md](PEAKS.md) (Lemma D there). The corollary can be used for every part $U$ of $P$. If $P = \lbrace h, p \rbrace$, it can be used with $\sigma = p$ and with $\sigma = h$.

**Corollary E2 (two small jobs).** Suppose that a column $T$ other than $P$ has two jobs $r_1 \le r_2 < \Delta$. Then $r_2 \le p - \Delta$ for every job $p$ of $P$. In other words, $t \ge X - p + r_2$.

*Proof.* By (4) $p \ge \Delta > r_2$. If $r_2 > p - \Delta$, Lemma E with $U = \lbrace p \rbrace$ and $S = \lbrace r_2 \rbrace$ gives $r_1 \ge \Delta$, a contradiction. ∎

### 3.3 Three columns in a cycle

**Three-Cycle Lemma.** Let $U$ be a nonempty subset of $P$ with $U \ne P$, and put $\sigma = \ell(U)$. Let $T$ and $T'$ be two different columns, both different from $P$. Let $S$ and $W$ be disjoint subsets of $T$ with $\ell(S) < \sigma$, and let $V \subseteq T'$. The sets $W$ and $V$ may be empty. Put $d = \ell(V) - \ell(W)$ and suppose

$$\sigma - \Delta < d \le \ell(S) .$$

Then $\ell(T') \ge X - \sigma + d$, and every job of $T'$ outside $V$ is at least $\Delta$.

*Sharper form.* Put $K = \sigma - d$ and $w = K - (X - \ell(T'))$. Then $w \ge 0$. If $w > 0$, every job of $T'$ outside $V$ is larger than $\Delta + (1 - K/\Delta)w$.

*Proof.* Put $\delta = \sigma - \ell(S) > 0$ and $c = \ell(S) - d \ge 0$. Then $K = \delta + c$ and $0 < K < \Delta$. By (2) $\ell(T) \ge X - \delta$.

*First claim.* Move $S$ to $P$, move $U$ to $T'$, move $V$ to $T$, and move $W$ to $T'$. The new loads of $P$, $T$ and $T'$ are

$$X - \delta, \qquad \ell(T) - c, \qquad \ell(T') + K .$$

Half the change of the sum of squares is

$$\tfrac{1}{2}\left(\delta^2 + c^2 + K^2\right) - X\delta - c\ \ell(T) + K\ \ell(T') .$$

We have $c\ \ell(T) \ge c(X - \delta)$ and $\delta^2 + c^2 + 2c\delta = K^2$. So half the change is at most

$$K^2 - KX + K\ \ell(T') = K\left(K - (X - \ell(T'))\right) = Kw .$$

By optimality $Kw \ge 0$. So $w \ge 0$, which is the first claim.

*Second claim.* Also $w \le K$, because $\ell(T') \le X$. We have $\ell(T') - t = \Delta - K + w > 0$ and $\ell(T) \ge X - \delta \ge X - K > X - \Delta = t$. So the four columns $P$, $T$, $T'$ and $T_0$ are different. Let $v$ be a job of $T'$ outside $V$. Do the same moves, and also move $v$ from $T'$ to $T_0$. This additional move adds

$$-v(\ell(T') + K) + \tfrac{1}{2}v^2 + vt + \tfrac{1}{2}v^2 = v\left(v - (\ell(T') - t) - K\right) = v(v - \Delta - w)$$

to half the change. So half the change is at most $Kw + v(v - \Delta - w) = \varphi(v)$, and by optimality $\varphi(v) \ge 0$. By (3) $v \ge \ell(T') - t = \Delta - K + w = \mu$. So (5) gives both claims. ∎

## 4. Two jobs on the busiest machine: proofs of Theorems H and S

### 4.1 Setting

Let $P = \lbrace h, p \rbrace$ with $h \ge p$, let $p \le 2X/7$ and $t \le 11X/14$. Let $y$ be a schedule of all jobs in which every load is below $6X/7$. We call its machines *bins*. (If there is no such schedule, the precise form of Theorem H says nothing. If $y$ exists, then $C < 6X/7$, so our assumption $X > C$ holds.) We scale all sizes so that $X = 7$. Then every bin has load below 6, and

$$\Delta = 7 - t \ge \tfrac{3}{2}, \qquad h = 7 - p \ge 5, \qquad \tfrac{3}{2} \le \Delta \le p \le 2 .$$

Here $\Delta \le p$ is (4). We call a job

* a *core* if its size is at least $p$,
* *medium* if its size is at least $\Delta$ and below $p$,
* *tiny* if its size is below $\Delta$.

**(6)** *Let $T$ be a column other than $P$. The jobs of $T$ that are not tiny have total size at least $h$. If one medium job is removed from $T$, the remaining jobs that are not tiny still have total size at least $h$.*

*Proof.* Use Corollary E1 with $U = \lbrace p \rbrace$ and $\sigma = p$. For the first claim take $F = \emptyset$. For the second claim let $F$ consist of the medium job. ∎

**(7)** *Let $T$ be a column other than $P$ without a job of size at least $h$. If $T$ has no core, it has at least four medium jobs. If $T$ has exactly one core $g$, it has at least two medium jobs, and if it has exactly two, then $g > 3$.*

*Proof.* Suppose $T$ has no core. By (6) it has a medium job, and after removing one the others have total size at least $h \ge 5$. Each of them is smaller than $p \le 2$. So there are at least three others.

Suppose $T$ has exactly one core $g$. Then $g < h$, so by (6) $T$ has a medium job. After removing it, the total size is still at least $h > g$. So there is a second medium job. If there are exactly two, let $f$ be the one that was not removed. Then $g + f \ge h$ and $f < p$, so $g > h - p = 7 - 2p \ge 3$. ∎

Statement (6), and (7) without the bound $g > 3$, are already in the Lean code of PythonProgrammer77 (section 9).

### 4.2 The exchange

**(8)** *It is impossible that two different columns $T$ and $T'$, both different from $P$, have the following properties: $T$ has two medium jobs, and $T'$ has exactly two cores $a \ge b$, no medium job, and $a < 3$.*

*Proof.* Suppose there are such columns. Let $f$ and $g$ be two medium jobs of $T$. We use the Three-Cycle Lemma with $U = \lbrace p \rbrace$, $\sigma = p$, $S = \lbrace f \rbrace$, $W = \lbrace g \rbrace$ and $V = \lbrace a \rbrace$. Then $d = a - g$. We check the conditions.

* $\ell(S) = f < p$, because $f$ is medium.
* $d \le f$, because $a < 3 \le 2\Delta \le f + g$.
* $d > p - \Delta$. By (6) $a + b \ge h$, so $a \ge h/2 \ge 5/2$. On the other hand $g + p - \Delta < 2p - \Delta \le 4 - 3/2 = 5/2$.

So every job of $T'$ other than $a$ is at least $\Delta$. Hence $T'$ has no tiny job, and $\ell(T') = a + b$. The lemma also gives

$$a + b \ge 7 - p + a - g .$$

So $b \ge 7 - p - g > 7 - 2p \ge 3$. But $b \le a < 3$, a contradiction. ∎

### 4.3 Proof of Theorem H (precise form)

Suppose that no bin of $y$ has three cores. We derive a contradiction. We use weights that depend only on the size of a job. So all jobs together have the same weight in $x$ and in $y$.

**The first column.** The weight $w_1$ is

| size | below $\Delta$ | from $\Delta$ to below $p$ | from $p$ to below $3$ | from $3$ to below $h$ | at least $h$ |
|---|---|---|---|---|---|
| $w_1$ | $0$ | $1/4$ | $3/8$ | $5/8$ | $1$ |

*Every bin has weight at most 1.*

* If it has a job of size at least $h$, less than $6 - 5 = 1$ is left. So all other jobs are tiny, and the weight is 1.
* If it has a job of size at least 3 and below $h$, less than $3 \le 2\Delta$ is left. So at most one other job is not tiny, and it is smaller than 3. The weight is at most $5/8 + 3/8$.
* Otherwise all jobs are smaller than 3. At most three of them are not tiny, because $4\Delta \ge 6$. At most two of them are cores, by assumption. The weight is at most $3/8 + 3/8 + 1/4$.

So the total weight is at most $m$. The weight of $P$ is $1 + 3/8$. So some column $T'$ other than $P$ has weight below 1. It has no job of size at least $h$. We use (7).

* $T'$ has a core. Otherwise it has at least four medium jobs, and the weight is at least 1.
* $T'$ does not have exactly one core $g$. Otherwise it has at least two medium jobs. Three or more give weight at least $3/8 + 3/4$. Exactly two give $g > 3$ and weight at least $5/8 + 1/2$.
* $T'$ does not have three or more cores, because they weigh at least $9/8$.

So $T'$ has exactly two cores $a \ge b$. It has no medium job, because $3/8 + 3/8 + 1/4 = 1$. Also $a < 3$, because $5/8 + 3/8 = 1$.

**The second column.** The weight $w_2$ is 0 for sizes below $p$, it is $1/2$ for sizes of at least $p$ and below $h$, and it is 1 for sizes of at least $h$.

Every bin has weight at most 1: a job of size at least $h$ leaves less than $1 < p$, and otherwise the bin has at most two cores. The weight of $P$ is $3/2$. So some column $T$ other than $P$ has weight below 1. It has at most one core and no job of size at least $h$. By (7) it has at least two medium jobs. As $T'$ has no medium job, $T \ne T'$. (The column $T$ and this count are already in the code of PythonProgrammer77, see section 9.)

The columns $T$ and $T'$ contradict (8). So some bin has three cores. ∎

### 4.4 Proof of Theorem S

Now $X > 7C/6$, that is, $C < 6X/7$. So we can take any best schedule for $y$. The conditions $p \le C/3$ and $t \le 11C/12$ imply $p \le 2X/7$ and $t \le 11X/14$. By (4) $\Delta \le p$.

**(iv)** This is the precise form of Theorem H.

**(iii)** This is Lemma E with $U = \lbrace p \rbrace$ and $S = \lbrace v \rbrace$.

**(i)** The weight $w_3$ is

| size | below $3/2$ | from $3/2$ to below $3$ | from $3$ to below $h$ | at least $h$ |
|---|---|---|---|---|
| $w_3$ | $0$ | $1/3$ | $2/3$ | $1$ |

*Every bin has weight at most 1.* This time we assume nothing about the cores in a bin. A job of size at least $h$ leaves less than 1, so the weight is 1. A job of size at least 3 and below $h$ leaves less than 3. So at most one other job has size at least $3/2$, this job is smaller than 3, and the weight is at most $2/3 + 1/3$. Otherwise all jobs are smaller than 3, and at most three of them have size at least $3/2$, because $4 \cdot 3/2 = 6$. The weight is at most $3 \cdot 1/3$.

The weight of $P$ is $1 + 1/3$, because $3/2 \le p \le 2$. So some column $T'$ other than $P$ has weight below 1. As $\Delta \ge 3/2$, all its jobs that are not tiny weigh at least $1/3$. So there are at most two of them, and none has size at least $h$. By (7) a column without a core has at least four medium jobs, and a column with exactly one core has at least two medium jobs, which makes three jobs that are not tiny. So $T'$ has exactly two cores $a \ge b$ and no medium job. Also $a < 3$, because $2/3 + 1/3 = 1$.

Suppose some column $T$ other than $P$ has two medium jobs. Then $T \ne T'$, and $T$ and $T'$ contradict (8). This proves (i).

**(ii)** Suppose a column other than $P$ has no job of size at least $h$ and at most one core. By (7) it has at least two medium jobs. This contradicts (i). ∎

## 5. The Pair Lemma

In sections 5 and 6 we scale so that $C = 1$. We write $X = 1 + D$ and $t = 1 - d$. Then $D > 0$, $d > 0$ and $\Delta = D + d$.

Let $p$ be **any** job of $P$. The column $P$ may have any number of jobs. Put

$$h = X - p, \qquad \lambda = p - D, \qquad \text{so} \quad h = 1 - \lambda .$$

By (4) $p \ge D + d$. So $\lambda > 0$, and every job of $P$ is larger than $D$.

Theorem M says that $\lambda$ cannot be arbitrarily small. The idea is this. Measure the cost of a schedule by the sum of $(\text{load} - 1)^2$. If $\lambda$ is close to 0, then taking $p$ off $P$ saves $D^2 - \lambda^2$, which is about $p^2$. Now take two other columns with loads close to 1. Let them exchange some jobs and give $p$ to one of them, so that one load grows by $p - a$ and the other by $a$. This costs about $(p-a)^2 + a^2$, which is clearly less than $p^2$ unless $a$ is close to 0 or to $p$. As $x$ is optimal, only such $a$ can occur. So the large jobs of all these columns have almost the same few sizes, and a count then gives a contradiction.

An *ordinary* column is a column other than $P$. From now on, the *core* of a column is the set of its jobs larger than $D$, and its *dust* is the set of its jobs of size at most $D$. (So the word core has a new meaning in sections 5 and 6.) For a column $T$ let $R$ be the total size of its dust, and let

$$\kappa = (\text{total size of the core of } T) - 1, \qquad e = \ell(T) - 1 = \kappa + R .$$

For a second column $T'$ we write $\kappa'$, $R'$ and $e'$. If there are more columns, we write $\kappa(T)$ for the number $\kappa$ of the column $T$. For a number $z$ let $z^+ = \max(z, 0)$.

**(9)** *Every ordinary column has $R < p$ and $\kappa \ge -\lambda$. If $e > 0$, every job of the column is larger than $e$.*

*Proof.* Use Corollary E1 with $U = \lbrace p \rbrace$ and $F = \emptyset$. The dust jobs are smaller than $\Delta = D + d$, so $R < p$. Now (2) for the dust gives $1 + e - R \ge X - p = 1 - \lambda$, that is, $\kappa \ge -\lambda$. By (3) every job of the column is at least $1 + e - (1 - d) = e + d > e$. ∎

**Pair Lemma.** Let $T$ and $T'$ be two different ordinary columns. Let $S$ be a set of core jobs of $T$ and $S'$ a set of core jobs of $T'$. They may be empty. Let $a$ be one of the two numbers

$$\ell(S) - \ell(S'), \qquad \ell(S) - \ell(S') + p ,$$

and suppose $0 \le a \le p$. Then

$$a(p - a) \le \lambda p + \kappa^+ (p - a) + {\kappa'}^+ a .$$

*Proof.* Take $p$ off $P$. Exchange $S$ and $S'$. Put $p$ on $T$ if $a = \ell(S) - \ell(S')$, and on $T'$ if $a = \ell(S) - \ell(S') + p$. In both cases the load of $T$ grows by $p - a$, the load of $T'$ grows by $a$, and $P$ becomes a machine of load $h = 1 - \lambda$. We call this the *basic move*. Sometimes we also move dust.

We compute with the numbers $\text{load} - 1$. The sum of their squares and the sum of squared loads change by the same amount. We use

$$(p-a)^2 + a^2 = p^2 - 2a(p-a), \qquad D^2 - \lambda^2 = (D + \lambda)(D - \lambda) = p(p - 2\lambda) .$$

Call an ordinary column *dusty* if $e > \kappa^+$. Then $R > 0$ and $e > 0$. By (9) every dust job is larger than $e$, so $R > e$ and $\kappa = e - R < 0$. Also $e > 0 > -d$, so a dusty column is not $T_0$.

**Case 1: neither $T$ nor $T'$ is dusty.** Half the change of the basic move is

$$\lambda p - a(p-a) + e(p-a) + e'a \ge 0 .$$

As $e \le \kappa^+$ and $e' \le {\kappa'}^+$, this gives the claim.

**Case 2: exactly one of them is dusty.** Suppose first that it is $T$. Do the basic move and also move the dust of $T$ to the machine of load $h$. Half the change is

$$\lambda p - a(p-a) + \kappa(p-a) + e'a - R(\lambda + \kappa) \ge 0 .$$

Here $\kappa < 0$, and $\lambda + \kappa \ge 0$ by (9), and $e' \le {\kappa'}^+$. So $a(p-a) \le \lambda p + {\kappa'}^+ a$. This is the claim, because $\kappa^+ = 0$. If $T'$ is the dusty one, move the dust of $T'$ instead. The calculation is the same with $T$ and $T'$ exchanged and $a$ and $p - a$ exchanged.

**Case 3: both are dusty.** Then $P$, $T$, $T'$ and $T_0$ are four different columns. Let $R_1$ be the larger of the numbers $R$ and $R'$, let $R_2$ be the other one, and let $\kappa_1$ and $\kappa_2$ be the numbers $\kappa$ of the same two columns. Do the basic move. Also move the dust of size $R_1$ to the machine of load $h$, and the dust of size $R_2$ to $T_0$. Half the change is

$$\lambda p - a(p-a) + \kappa(p-a) + \kappa' a - R_1(\lambda + \kappa_1) - R_2(d + \kappa_2) \ge 0 .$$

We have $R_1 \ge R_2$ and $\lambda + \kappa_1 \ge 0$ and $d > 0$. Put $g = -\kappa_1 - \kappa_2 - \lambda = -\kappa - \kappa' - \lambda$. Then

$$0 \le \lambda p - a(p-a) + \kappa(p-a) + \kappa' a + R_2\ g .$$

If $g \le 0$, all terms after $-a(p-a)$ are at most 0, and the claim follows. Let $g > 0$. By (9) $\lambda + \kappa' \ge 0$, so $-\kappa = g + \lambda + \kappa' \ge g$. In the same way $-\kappa' \ge g$. So $\kappa(p-a) + \kappa' a \le -gp$. By (9) also $R_2\ g \le pg$. Together $0 \le \lambda p - a(p-a)$, and the claim follows again. ∎

**Remark.** The proofs of (9) and of the Pair Lemma use only one property of the number $C = 1$: it lies strictly between the least load and $X$. So both hold with any such number in place of the best makespan, if $D$, $\lambda$, $\kappa$, core and dust are defined with this number.

## 6. Proof of Theorem M

We keep the notation of section 5. Suppose that Theorem M is false for some $c > 0$. Then for every $n = 1, 2, \dots$ there are an instance, a least-squares schedule with $D \ge c$, and a job $p$ on a column $P$ of load $X$ with $p < D + 1/n$. All these things depend on $n$, but we do not write $n$. So $0 < \lambda < 1/n$, and $\lambda \to 0$. We derive a contradiction for some large $n$.

We say that something holds *for large $n$* if it holds for all $n$ above some bound. We use only finitely many such conditions.

Put $q = \lfloor 1/c \rfloor$. We have $c \le D < p \le 1$, so $q \ge 1$. Let $y$ be a best schedule. Its machines are called *bins*, and their loads are at most 1. A bin has at most $q$ core jobs, because each is larger than $D \ge c$. If a column has $j$ core jobs, then $jD < 1 + D$, so $j < 1 + 1/c$. So a column has at most $q + 1$ core jobs.

### 6.1 Two consequences of the Pair Lemma

Let $T$ and $T'$ be two different ordinary columns, and let $\eta > 0$.

**(10)** *Let $\kappa \le \eta$ and $\kappa' \le \eta$. Let $s$ be the total size of some core jobs of $T$ and $s'$ the total size of some core jobs of $T'$. Put $r = |s - s'|$ and suppose $r \le p$. Then $r \le 2(\lambda + \eta)$ or $p - r \le 2(\lambda + \eta)$.*

*Proof.* We may assume $s \ge s'$. The Pair Lemma with $a = r$ gives $r(p - r) \le \lambda p + \eta(p - r) + \eta r = (\lambda + \eta)p$. One of the numbers $r$ and $p - r$ is at least $p/2$. So the other one is at most $2(\lambda + \eta)$. ∎

**(11)** *Let $\kappa' \le \eta$ and $\kappa^+ \le p/4$. Let $s$ and $s'$ be as in (10), and let $0 < s' - s \le p/4$. Then $s' - s \le 2(\lambda + \eta)$.*

*Proof.* Put $r = s' - s$. The Pair Lemma with $a = s - s' + p = p - r$ gives $r(p-r) \le \lambda p + \kappa^+ r + \eta(p - r)$. So $r(p - r - \kappa^+) \le (\lambda + \eta)p$. The bracket on the left is at least $p/2$. ∎

In (11) the bound does not contain $\kappa$. This is important below.

### 6.2 Scales

Put $\eta_0 = \sqrt{\lambda}$ and $\eta_{i+1} = \sqrt{\eta_i}$. For every fixed $i$ we have, as $n \to \infty$,

$$\eta_i \to 0, \qquad \lambda/\eta_i \to 0, \qquad \eta_i/\eta_{i+1} \to 0 .$$

Put $J = (q+1)\lceil 4/c \rceil$. Let $F$ be the number of vectors in $\mathbb{N}^J$ with coordinate sum at most $q + 1$ (here $0 \in \mathbb{N}$), and put $N = (J+1)(F+1)$. These numbers depend only on $c$. We use only the scales $\eta_0, \dots, \eta_N$. Their number does not depend on $n$.

Let $A_i$ be the set of the sizes of all core jobs in ordinary columns with $\kappa \le \eta_i$. As $\lambda < 1$, we have $\eta_0 < \eta_1 < \dots < \eta_N$ and $A_0 \subseteq A_1 \subseteq \dots \subseteq A_N$. The set $A_0$ is not empty: the column $T_0$ has $\kappa \le e < 0$, and by (9) its core has total size at least $1 - \lambda > 0$.

**(12) Counting.** *Let $n$ be large. Let $a_1, a_2, \dots$ be sizes of core jobs of ordinary columns $T_1, T_2, \dots$ in this order. Suppose that for any two indices $j < l$ there is a scale $\eta$ among $\eta_0, \dots, \eta_N$ with $\kappa(T_j) \le \eta$ and $\kappa(T_l) \le \eta$ and $|a_j - a_l| > 9\eta$. Then there are at most $J$ of these sizes.*

*Proof.* Let $T_j \ne T_l$ and $r = |a_j - a_l|$. We claim $r > c/4$. If $r > p$, this is clear, because $p > c$. If $r \le p$, use (10). As $\lambda \le \eta$, we have $2(\lambda + \eta) \le 4\eta < r$. So $p - r \le 4\eta$, and $r \ge p - 4\eta > c/4$ for large $n$.

So if several of the sizes lie in one interval of length $c/4$, they all come from the same column. They are different numbers, so they are sizes of different core jobs, and there are at most $q + 1$ of them. All sizes lie between 0 and 1, and $\lceil 4/c \rceil$ intervals of length $c/4$ cover this range. ∎

**Jumps.** Let $0 \le i < N$. We call $i$ a *jump* if some element of $A_{i+1}$ has distance more than $9\eta_{i+1}$ from every element of $A_i$. For each jump $i$ choose such an element $a$, and an ordinary column with $\kappa \le \eta_{i+1}$ that has a core job of size $a$. Let $i < l$ be two jumps. The element chosen for $i$ lies in $A_{i+1} \subseteq A_l$. So the two chosen elements have distance more than $9\eta_{l+1}$, and both columns have $\kappa \le \eta_{l+1}$. By (12) there are at most $J$ jumps.

Divide the $N$ indices $0, \dots, N-1$ into $J + 1$ blocks of $F + 1$ consecutive indices. One block contains no jump. Let its indices be $i_0, i_0 + 1, \dots, i_0 + F$.

### 6.3 Centres and a gap

Let $Z = \lbrace z_1, \dots, z_k \rbrace$ be a maximal subset of $A_{i_0}$ whose elements have pairwise distances more than $9\eta_{i_0}$. We call its elements *centres*. By (12) $1 \le k \le J$. For each $z_j$ fix an ordinary column $T(z_j)$ with $\kappa \le \eta_{i_0}$ that has a core job of size $z_j$.

Every element of $A_{i_0}$ has distance at most $9\eta_{i_0}$ from some centre, because $Z$ is maximal. Let $i_0 < i \le i_0 + F + 1$. None of the indices $i_0, \dots, i - 1$ is a jump. So every element of $A_i$ has distance at most

$$9(\eta_{i_0} + \eta_{i_0+1} + \dots + \eta_i) \le 18\eta_i$$

from some centre. The last inequality holds for large $n$.

For a vector $\tau \in \mathbb{N}^k$ put $\tau \cdot z = \tau_1 z_1 + \dots + \tau_k z_k$. Consider the numbers $1 - \tau \cdot z$ for all $\tau$ with coordinate sum at most $q + 1$. There are at most $F$ such vectors, because $k \le J$. The $F + 1$ intervals from $\eta_i$ (excluded) to $\eta_{i+1}$ (included) with $i_0 \le i \le i_0 + F$ are disjoint. So one of them contains none of these numbers. We fix this $i$ and put

$$\eta = \eta_i, \qquad \eta' = \eta_{i+1} = \sqrt{\eta}, \qquad \nu = \frac{\eta'}{19(q+1)} .$$

So we have:

**(13)** *If $\tau \in \mathbb{N}^k$ has coordinate sum at most $q+1$ and $1 - \tau \cdot z \le \eta'$, then $1 - \tau \cdot z \le \eta$.*

As $n \to \infty$, we have $\eta/\nu \to 0$ and $\lambda/\nu \to 0$ and $\nu \to 0$. Also $\nu < \eta'$.

### 6.4 Classes and patterns

The *class* of a core job $a$ is the index $j$ of the centre $z_j$ nearest to $a$. In case of a tie we take the smallest index. We call $a$ *classed* if for this $j$

$$-9\eta \le a - z_j \le 4\nu .$$

Both notions depend only on the size $a$.

**(14)** *For large $n$, every core job of an ordinary column with $\kappa \le \nu$ is classed.*

*Proof.* Let $a$ be a core job of such a column $T$, and let $z_j$ be the nearest centre. As $\nu \le \eta_{i+1}$, we have $a \in A_{i+1}$. So $|a - z_j| \le 18\eta'$, and this is at most $p/4$ for large $n$.

If $T = T(z_j)$, then $\kappa \le \eta_{i_0}$, so $a \in A_{i_0}$ and $|a - z_j| \le 9\eta_{i_0} \le 9\eta \le 4\nu$ for large $n$.

Let $T \ne T(z_j)$. For large $n$ both columns have $\kappa \le \nu$, because $\eta_{i_0} \le \eta \le \nu$. By (10) with $\nu$ in place of $\eta$, the number $r = |a - z_j|$ satisfies $r \le 2(\lambda + \nu)$ or $p - r \le 2(\lambda + \nu)$. The second is impossible for large $n$, because $r \le p/4$. So $r \le 2(\lambda + \nu) \le 4\nu$. If $a < z_j$, we use (11) for the columns $T$ and $T(z_j)$, in this order. The column $T(z_j)$ has $\kappa \le \eta_{i_0} \le \eta$, and $T$ has $\kappa^+ \le \nu \le p/4$. So $z_j - a \le 2(\lambda + \eta) \le 4\eta$. ∎

If all core jobs of a column or of a bin are classed, its *pattern* is the vector in $\mathbb{N}^k$ that counts its core jobs in each class.

**(15)** *For large $n$: the pattern $\tau$ of an ordinary column with $\kappa \le \nu$ satisfies $\tau \cdot z \ge 1 - \eta$. The pattern $\beta$ of a bin whose core jobs are all classed satisfies $\beta \cdot z \le 1 + 9q\eta$.*

*Proof.* The core of the column has total size $1 + \kappa \ge 1 - \lambda$ by (9), and it has at most $q + 1$ jobs. Each of them exceeds its centre by at most $4\nu$. So

$$\tau \cdot z \ge 1 - \lambda - 4(q+1)\nu = 1 - \lambda - \tfrac{4}{19}\eta' .$$

For large $n$ this is at least $1 - \eta'$. So (13) gives $\tau \cdot z \ge 1 - \eta$.

A bin has at most $q$ core jobs, and each is at most $9\eta$ below its centre. So $\beta \cdot z \le 1 + 9q\eta$. ∎

### 6.5 Exact sizes for the centres

The following data take only finitely many values, and the number of possible values depends only on $c$: the indices $i_0$ and $i$, the number $k$, the set of all patterns $\tau$ of ordinary columns with $\kappa \le \nu$, and the set of all patterns $\beta$ of bins whose core jobs are all classed. So we can pass to a subsequence of the numbers $n$ on which all these data are constant. The vector $z = (z_1, \dots, z_k)$ has all its coordinates between 0 and 1. So we can also assume that it converges to some vector $\zeta$.

Consider the finite system of linear inequalities in $\theta = (\theta_1, \dots, \theta_k)$

$$\tau \cdot \theta \ge 1 \quad \text{for these } \tau, \qquad \beta \cdot \theta \le 1 \quad \text{for these } \beta . \tag{16}$$

By (15) and $\eta \to 0$, the vector $\zeta$ is a solution. So the system is solvable. Now we use Hoffman's error bound for linear inequalities (A. J. Hoffman, *On approximate solutions of systems of linear inequalities*, 1952). It says: there is a constant $B$, which depends only on the system (16), such that for every vector there is a solution whose distance from it is at most $B$ times the largest violation of an inequality. The system is the same for all $n$ of the subsequence. By (15) the largest violation for the vector $z$ is at most $(9q+1)\eta$. So for every $n$ of the subsequence there is an exact solution $\theta$ of (16) with

$$|\theta_j - z_j| \le B(9q+1)\eta \quad \text{for all } j .$$

### 6.6 The weights

Put

$$\rho = \left(B(9q+1) + 9\right)\eta, \qquad \xi = q\rho .$$

Every job gets a weight that depends only on its size. Dust has weight 0. A core job $a$ that is not classed has weight $a - \xi$. A classed core job $a$ of class $j$ has weight $\max(\theta_j, a - \xi)$.

*Every core job $a$ has weight at least $a - \xi$ and at most $a + \rho$.* The first part is clear. The second part holds because a classed job has $z_j \le a + 9\eta$, so $\theta_j \le a + 9\eta + B(9q+1)\eta = a + \rho$.

**Bins.** *Every bin has weight at most 1.* If all its core jobs are classed and each has the weight $\theta_j$ of its class $j$, the weight is $\beta \cdot \theta \le 1$. Otherwise some core job $a$ has weight $a - \xi$. The weights of the other core jobs, at most $q - 1$, exceed their sizes by at most $\rho$ each. So the weight is at most $1 - \xi + (q-1)\rho = 1 - \rho < 1$.

**Ordinary columns with $\kappa \le \nu$.** By (14) all core jobs are classed. So the weight is at least $\tau \cdot \theta \ge 1$.

**Ordinary columns with $\kappa > \nu$.** The core has total size above $1 + \nu$ and at most $q + 1$ jobs. So the weight is at least $1 + \nu - (q+1)\xi$. Here $\nu$ is a constant times $\sqrt{\eta}$, and $\xi$ is a constant times $\eta$. So the weight is at least 1 for large $n$.

**The column $P$.** All its jobs are core jobs, and there are at most $q + 1$. So its weight is at least $1 + D - (q+1)\xi \ge 1 + c - (q+1)\xi$. This is more than 1 for large $n$.

So for large $n$ in the subsequence the $m$ columns have total weight more than $m$, and the $m$ bins have total weight at most $m$. But both contain the same jobs. This contradiction proves Theorem M. ∎

**Proof of Corollary M.** Put $\varepsilon_0 = \varepsilon(1/6)$. Let $X > 7C/6$, and let $p$ be a job on a machine of load $X$. Theorem M with $c = 1/6$ gives $p \ge (X - C) + \varepsilon_0 C > (1/6 + \varepsilon_0)\ C$. ∎

## 7. What is missing

* **A value for $\varepsilon_0$.** The proof of Theorem M passes to a limit. It shows that $\varepsilon_0$ exists and gives no number.
* **Two jobs in general.** Theorem H has conditions on $p$, on the least load and on a best schedule. Without them the case of two jobs on the busiest machine is open. In particular, Theorem H does not help if all loads of $x$ are close to $C$, or if every best schedule has a machine with three jobs of size at least $p$.
* **All instances.** Nothing here gives a bound below $29/24$ for all instances. This is the bound of the anonymous preprint named in section 9. The 7/6 question is open.

**A limit of the method.** Every rearrangement in this note changes at most four machines. For every $r \ge 2$, Anders Houlberg constructed schedules in which every $r$ machines are already scheduled optimally among themselves, with ratio arbitrarily close to $(7r-6)/(6r-6)$ ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)). For $r = 4$ this number is $11/9$. So rearrangements of at most four machines alone cannot prove a bound below $11/9$ for all instances. The number $(7r-6)/(6r-6)$ is larger than $7/6$ for every $r$. So a proof of $7/6$ for all instances needs rearrangements with no bound on the number of machines.

## 8. What was checked, and how

**The written proofs.** An AI referee re-derived the arguments line by line from the working notes on which this text is based. Small changes were made afterwards: the precise form of Theorem H was added from the referee's remarks, and the proof of (9) was shortened. No human expert has checked the proofs. Nothing here is proved in Lean.

**The program.** Run `python -I check_two_jobs.py` ([`check_two_jobs.py`](check_two_jobs.py)). It needs only the Python standard library, computes with exact numbers and takes less than a minute. The last line should be `All checks passed.` It has three parts.

* Part 1 verifies the formulas for the change of the sum of squares in Lemma E, the Three-Cycle Lemma and the Pair Lemma, and the three values of $\varphi$ in (5). These are identities between polynomials, and the check is complete.
* Part 2 tests the weights, the shapes of the columns and the exchange of section 4 for all integer sizes with $X = 7k$ and all bins below $6k$, for $k = 2, \dots, 8$.
* Part 3 tests the lemmas of sections 3 and 5, with their sharper forms, on least-squares schedules of random small instances that are solved exactly.

Parts 2 and 3 are tests and not proofs. The program does not check the limit argument of section 6. No proof in this note depends on the program.

**Larger tests.** The AI referee also tested the lemmas with separate code, which is not included here, on millions of least-squares schedules with 3 to 5 machines and found no violation. Among them were 541,115 schedules with two jobs on the busiest machine, $p \le C/3$ and $t \le 11C/12$. None violated $X \le 7C/6$. But almost all of them have $X = C$, where there is nothing to prove: in the run that contains them, only 5,249 of 2,940,011 tested schedules had $X > C$. So this is very weak evidence. The theorems rest on the proofs.

## 9. Credits

* Akaki Mamageishvili and Paolo Penna found the family with ratio tending to $7/6$ and proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). It is not used here.
* PythonProgrammer77 (GitHub) has Lean 4 code on a minimal counterexample with two jobs on the busiest machine ([pull request 422963](https://github.com/lefttosolve2/open-math-agents/pull/422963)). It builds on a reduction by nikcron ([pull request 422792](https://github.com/lefttosolve2/open-math-agents/pull/422792)). For $p \le 2X/7$ it leaves two open statements about a second schedule with all loads below $6X/7$: one for the case that some machine there has three jobs of size at least $p$, and one for the case that no machine has. We took this division into two cases from there, and we started from the second statement. Their code also already contains the following steps of section 4, for integer sizes: statement (6) (their lemma `core`), statement (7) without the bound $g > 3$ (`row_credit`), and the second column $T$ of section 4.3, found by the same count as with our weight $w_2$ (`exceptional` and the end of `main`). We do not claim these steps as ours. The first column $T'$, the Three-Cycle Lemma and the exchange (8) are not in their code. The precise form of Theorem H settles the second statement when the spread is at least $3X/14$. Their code names the preprint above as the source of the idea to keep only the jobs that are at least as large as the spread. Our proofs do not depend on their code. We read it for this comparison, but we did not compile it.
* Hoffman's error bound for linear inequalities (1952) is used in section 6.5.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) shows that rearrangements of a bounded number of machines cannot give $7/6$ in general. See section 7.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
