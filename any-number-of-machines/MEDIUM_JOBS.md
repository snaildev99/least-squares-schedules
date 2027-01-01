# Least-squares schedules: a busiest machine whose smallest job is just below a third

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. The main theorem is computer-assisted: a part of its proof is a finite check, done by the program in the folder [`medium-jobs`](medium-jobs). Nothing in this note is formally proved in Lean.

**The 7/6 question is still open.** This note proves the bound $1.205$ for one class of instances, for every number of machines. This is above $7/6 = 1.1666\dots$ The note gives no new bound for all instances.

This is a continuation of [PROOF.md](PROOF.md), which we call *the first note*. The question, its history and the definitions are explained there. We also use two lemmas of [PEAKS.md](PEAKS.md) and one lemma of [BIG_JOBS.md](BIG_JOBS.md). They are stated again in section 2.

## 1. Results

Finitely many jobs are put on $m$ identical machines. The *load* of a machine is the total size of its jobs, and the *makespan* of a schedule is its largest load. $C$ is the best (smallest possible) makespan. $x$ is a *least-squares schedule*, that is, a schedule whose sum of squared loads is as small as possible. $X$ is the makespan of $x$. The conjecture is $X \le 7C/6$.

**The simplest case.** Suppose that the busiest machine of $x$ has exactly two jobs, and that the smaller one is larger than $2C/7$ and at most $C/3$. Then $X < 1.205\ C$.

So in this case the least-squares schedule $x$ finishes less than 20.5 percent later than the best schedule. Nothing is assumed about the other machines. There may be any number of them, and their jobs may have any sizes.

**Theorem Y (computer-assisted).** Let $p$ be the smallest job on a machine of load $X$ in $x$. Suppose that one of the following two conditions holds.

* The machine has exactly two jobs, and $\tfrac{2}{7} C < p \le \tfrac{1}{3} C$.
* The machine has at least three jobs, and $\tfrac{3}{10} C \le p \le \tfrac{1}{3} C$.

Then $X < \tfrac{241}{200}\ C = 1.205\ C$.

This holds for every $m$ and for all positive real job sizes. If several machines have load $X$, we may take any of them.

**Why other jobs were a problem.** Some of the earlier notes have better bounds for a two-job machine with such a $p$, but only under conditions on the other machines or on the schedules. The hard jobs are those a little smaller than $p$. We call a job *medium* if it is larger than $C/5$ and smaller than $p$. Theorem Y allows any number of medium jobs, and any number of smaller ones.

### What is new, and what is not

An anonymous, computer-assisted preprint that is not peer reviewed ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)) gives $X \le 29C/24 = 1.20833\dots C$ for all instances. We have not checked it and do not use it. **If it is correct, it already covers most of this note.** Theorem Y then lowers the bound only from $1.20833\dots$ to $1.205$, and only for the stated $p$. If one does not want to rely on the preprint, Theorem Y gives a bound below $29/24$ for this class with a separate proof.

Comparison with the other notes in this folder:

* *At least four jobs on the busiest machine.* Theorem P in [PEAKS.md](PEAKS.md) gives $X \le 6C/5$, which is better, and it has no condition on $p$. For this case we give a short proof by hand of the weaker bound $1.205$, so that Theorem Y does not depend on Theorem P.
* *Three jobs.* Theorem T1 in [THREE_JOBS.md](THREE_JOBS.md) gives $X \le 577C/480 = 1.20208\dots C$ without a condition on $p$. This is better too. So for three or more jobs Theorem Y only adds a separate proof of a slightly weaker bound. **The new part is the case of two jobs.**
* *No medium jobs.* Theorem 1 of the first note gives $7/6$ for $3C/10 \le p \le C/3$ if $p$ is a smallest job of the whole instance. Theorem 6 in [SHARP_SMALL_JOBS.md](SHARP_SMALL_JOBS.md) gives $7/6$ for the same $p$ if no job is strictly between $C/30$ and $p$. Theorem 4 in [SMALL_JOBS.md](SMALL_JOBS.md) gives bounds near $6/5$ with a smaller gap below $p$.
* *Two jobs.* Theorem H in [TWO_JOBS.md](TWO_JOBS.md) gives $7/6$ for $p \le C/3$, but it needs a machine of load at most $11C/12$ and a condition on a best schedule.
* *Jobs above a third.* [BIG_JOBS.md](BIG_JOBS.md) treats $p > C/3$.

### What is not proved

* We do not claim that $1.205$ is sharp. We know no example in this class with a ratio above $7/6$.
* For a machine with two jobs and $p \le 2C/7$ this note gives no bound below $29/24$, except in the trivial range: every job on a busiest machine is larger than $X - C$, so $p \le 5C/24$ gives $X < 29C/24$.
* For a machine with three jobs and $p < 3C/10$ this note gives nothing, except in the same trivial range.
* Together with the other notes, this does not give a bound below $29/24$ for all instances. What is left is this: if $X \ge 29C/24$, then every busiest machine has exactly two jobs, and its smaller job $p$ satisfies $5C/24 < p \le 2C/7$, or $5C/12 \le p \le 775C/1536$, or $p > 3325C/6144$. (This uses Theorem Y, Theorem T1, Theorem P, Theorems B2 and B3 of BIG_JOBS.md, and $p > X - C$.)

## 2. Notation and facts used

We scale all sizes so that $C = 1$. We write a job and its size with the same letter. For a set $S$ of jobs, $\ell(S)$ is its total size. The machines of $x$ are called *columns*. We identify a column with the set of its jobs. We fix a schedule of all jobs with all loads at most 1, and we call its machines *bins*. So every job is at most 1, and the total size of all jobs is at most $m$.

**(1) Exchange.** Let $T$ and $T'$ be two different columns, let $S \subseteq T$ and $S' \subseteq T'$, and let $\ell(S) > \ell(S')$. The sets may be empty. Then $\ell(T') - \ell(S') \ge \ell(T) - \ell(S)$.

**(2)** If $X > 1$, then $\ell(T) - s < 1$ for every column $T$ and every job $s$ of $T$.

Both are proved in section 3 of the first note.

**From now on we assume that Theorem Y is false.** So there is a column $P$ of load $X = 1 + D$ with

$$D \ge D_0 = \tfrac{41}{200} ,$$

and its smallest job $p$ satisfies the condition of the theorem. In particular $2/7 < p \le 1/3$. We derive a contradiction. We call $P$ the *peak*. All other columns are called *ordinary*. (An ordinary column may also have load $X$.) The peak has at least two jobs, because its load is above 1. Put

$$H = P \setminus \lbrace p \rbrace , \qquad h = \ell(H) = 1 + D - p , \qquad \lambda = 1 - h = p - D .$$

Let $1 - d$ be the smallest load of $x$. As $X > 1$ and the total size is at most $m$, we have $d > 0$.

**(3)** Every job of $P$ is at least $D + d$. So $D < p \le 1/3$, and $0 < \lambda \le \tfrac13 - \tfrac{41}{200} = \tfrac{77}{600} < 0.1284$.

**Lemma C (Crossing Lemma).** Let $U$ be a nonempty subset of $P$ with $U \ne P$. Let $T$ be an ordinary column, let $Z \subseteq T$, and let $b$ be a job of $T$ outside $Z$ with $b < D + d$. Then it is impossible that $\ell(Z) < \ell(U) \le \ell(Z) + b$.

**Lemma D (Domination Lemma).** Let $T$ be an ordinary column. Let $S$ and $S'$ be disjoint subsets of $T$ that together contain every job of $T$ of size at least $D + d$. Let $P = U \cup U'$ be a split of $P$ into two disjoint nonempty parts. Then $\ell(S) \ge \ell(U)$ or $\ell(S') \ge \ell(U')$.

The first statement of (3) and the two lemmas are proved in section 3 of [PEAKS.md](PEAKS.md).

**Pad Lemma.** Add one machine and one job of size 1, and let the new job be alone on the new machine. If the old schedule is a least-squares schedule, so is the new one. This is Lemma 2 in section 4 of [BIG_JOBS.md](BIG_JOBS.md). That section assumes $p > 1/3$, but the proof of the lemma does not use $p$. It only uses that the total size of the old jobs is at most the number $m$ of old machines. The best makespan is still 1.

**Numbers we use often.** By the definition of $h$,

$$h \ge 1.205 - p \ge \tfrac{523}{600} > 0.871 . \tag{4}$$

So $h > 6/7$, and $h > 2p$.

**Three sizes of jobs.** A job is *large* if it is at least $p$. It is *medium* if it is larger than $1/5$ and smaller than $p$. It is *small* if it is at most $1/5$. As $D + d > 1/5$, every small job is smaller than $D + d$. So Lemma C applies to every small job $b$, and in Lemma D it is enough that $S$ and $S'$ contain all large and medium jobs.

## 3. What an ordinary column looks like

Let $T$ be an ordinary column.

**(5)** If $S \subseteq T$ and $\ell(S) < p$, then $\ell(T) - \ell(S) \ge h$. (The set $S$ may be empty.)

This is (1) for $\lbrace p \rbrace$ in $P$ and $S$ in $T$.

**Lemma Y1.**

* (a) The small jobs of $T$ total less than $p$. One medium job of $T$ together with all small jobs of $T$ also totals less than $p$.
* (b) If $T$ has a medium job, then $T$ has no small job.
* (c) Divide the large and medium jobs of $T$ into two sets $S$ and $S'$ in any way. Then $\ell(S) \ge h$ or $\ell(S') \ge p$.

*Proof.* (a) Start with the empty set, or with the medium job alone. This is less than $p$. Add the small jobs one at a time. By Lemma C with $U = \lbrace p \rbrace$ the total never passes from below $p$ to $p$ or more.

(b) Suppose $T$ has a medium job $r$ and a small job $s$. By (a), $r + s < p$. By (5), $\ell(T) - r - s \ge h = 1 - \lambda$. By (2), $\ell(T) - s < 1$. So $r < \lambda < 0.1284$. But $r > 1/5$.

(c) This is Lemma D with $U = H$ and $U' = \lbrace p \rbrace$. ∎

**Lemma Y2 (types of columns).** Suppose that $T$ has no job of size at least $h$. Then $T$ is of one of these three types.

* **Triple column:** it has at least three large jobs.
* **Pair column:** it has exactly two large jobs $y \le v$, and $y + v \ge h$. The other jobs are called the *tail*. The tail is empty, or it is one medium job, or it consists of small jobs only.
* **Bad column:** it has no small jobs, and it is one of the following. Here $r, r', \dots$ are medium jobs, and the other jobs are large.

| name | jobs | occurs only for |
|---|---|---|
| `g2` | $g, r, r'$ | |
| `g3` | $g$ and three medium jobs | |
| `g4` | $g$ and four medium jobs | |
| `yv2` | $y, v, r, r'$ | |
| `yv3` | $y, v$ and three medium jobs | $p < 3/10$ |
| `r4` | four medium jobs | $p > 3/10$ |
| `r5` | five medium jobs | |

In a bad column $\ell(T) - r \ge h$ for every medium job $r$.

*Proof.* The last statement is (5) for $S = \lbrace r \rbrace$. Let $c$ be the number of large jobs. Let $c \le 2$.

*Case $c = 2$.* If $T$ has at most one medium job, the tail is as described by Lemma Y1 (b). It totals less than $p$, by Lemma Y1 (a) or because it is one medium job. By (5), $y + v \ge h$. So $T$ is a pair column. If $T$ has at least two medium jobs, it has no small job. At least four medium jobs are impossible: without one of them the load would be more than $2p + 3/5 > 1$, against (2). If $p \ge 3/10$, three medium jobs are impossible too: without one of them the load would be more than $2p + 2/5 \ge 1$. So $T$ is `yv2` or `yv3`.

*Case $c = 1$.* Let $g$ be the large job. We have $g < h$. By Lemma Y1 (c) with $S = \lbrace g \rbrace$ the medium jobs total at least $p$. So there are at least two of them, and there is no small job. Five or more medium jobs are impossible: without one of them the load would be more than $p + 4/5 > 1$. So $T$ is `g2`, `g3` or `g4`.

*Case $c = 0$.* By Lemma Y1 (c) with $S' = \emptyset$ the medium jobs total at least $h > 2p$. So there are at least three of them. Suppose there are exactly three. Let $r$ be one of them, let $S' = \lbrace r \rbrace$, and let $S$ consist of the other two. Then $\ell(S') < p$ and $\ell(S) < 2p < h$, against Lemma Y1 (c). Six or more medium jobs are impossible by (2), because five of them total more than 1. If there are exactly four, three of them total at least $h$ by (5). So $3p > h \ge 1.205 - p$, and $p > 0.301$. ∎

**The size of large jobs in bad columns.** By (2) the load without one medium job is less than 1. A bad column with a large job has at least two medium jobs. So each of its large jobs is less than $4/5$.

**Lemma Y3 (two packets).** Let $T$ be a pair column or a triple column. Suppose that $T$ has small jobs and no medium jobs, and that its large jobs total at least $h$. Then the small jobs can be divided into at most two *packets* such that each packet consists of a single job or has total size at most $0.13$. If $r_1$ is the total size of any of the packets, then $\ell(T) - r_1 < 1$.

*Proof.* At first every small job is its own packet. While there are two packets of total size at most $0.13$, join two such packets. At the end any two packets total more than $0.13$. Let there be $n$ packets, let $V$ be the total size of all small jobs, and let $\ell(T) = 1 + e$. By (2) every small job is larger than $e$. So every packet is larger than $e$. This is the last statement of the lemma.

Suppose $n \ge 3$. By Lemma Y1 (a) and (5) we have $\ell(T) - V \ge h = 1 - \lambda$. So $V \le \lambda + e$. Adding up over all pairs of packets gives $V > 0.13\ n/2 \ge 0.195$. As $\lambda < 0.13$, we have $e > 0$. Further $V > ne$, so $V < \lambda + V/n$. Hence

$$V < \frac{n}{n-1}\ \lambda \le \frac{3}{2} \cdot \frac{77}{600} = 0.1925 ,$$

a contradiction. ∎

In a triple column the large jobs always total at least $h$ if there is no medium job. This follows from Lemma Y1 (a) and (5).

From now on we move a packet only as a whole. So a tail is described by two numbers $r_1 \ge r_2 \ge 0$, the *tail parts*. They are the totals of the packets, or one medium job and 0, or 0 and 0. If the tail is not empty, then $\ell(T) - r_1 \le 1$. If the tail is empty, this inequality says that $\ell(T) \le 1$. We will have to check this.

## 4. Rows and their types

**If the peak has three jobs, we treat $H$ like one more column.** Let $P = \lbrace x_1, x_2, p \rbrace$ with $x_1 \ge x_2 \ge p$. Then $H$ has exactly two jobs, both large, with $x_2 + x_1 = h < 1$. So $H$ looks like a pair column with $y = x_2$, $v = x_1$ and empty tail.

The ordinary columns and the set $H$ are called the *rows*. So there are $m$ rows. They contain all jobs except $p$. If the peak has two jobs, the row $H$ is the single job $h$.

The proof uses the following types of rows. A pair row has the type in the table if $y \le v$, $y + v \ge h$, the tail parts are at most the number in the fourth column, and the extra condition holds.

| type | $y$ at most | $v$ at most | tail parts at most | extra condition |
|---|---|---|---|---|
| `a` | $2/5$ | $3/5$ | $1/5$ | |
| `a1` | $2/5$ | $8/15$ | $1/5$ | |
| `b` | $4/5 - p$ | $1/5 + p$ | $1/5$ | $y \ge 2/5$ |
| `A` | $3/7$ | $4/7$ | $1/7$ | |
| `B` | $1 - 2p$ | $2p$ | $p$ | |
| `AB` | as `A` and `B` | as `A` and `B` | $1/7$ | |
| `N` | $73/200$ | $127/200$ | $27/100$ | |
| `AN` | $73/200$ | $4/7$ | $1/7$ | |
| `M` | $1/2$ | $1/2$ | $p$ | |
| `MA` | $3/7$ | $1/2$ | $1/7$ | |
| `M4` | $1/2$ | $1/2$ | $1/4$ | |
| `L` | $1/2$ | $103/200$ | $p$ | |
| `LA` | $3/7$ | $103/200$ | $1/7$ | |
| `LB` | as `L` and `B` | as `L` and `B` | $p$ | |
| `LAB` | as `LA` and `B` | as `LA` and `B` | $1/7$ | |
| `V` | $12/25$ | $3/5$ | $1/5$ | |

There are two types of triple rows. They have exactly three large jobs and no medium job. The large jobs are at most $2/5$ and total at least $h$.

* `T0`: the tail is empty.
* `T1`: the tail consists of small jobs, and there is at least one. By Lemma Y3 it has at most two packets, and they are at most $1/5$.

The bad types are those of Lemma Y2. We also use `g3s`, which is `g3` with $g \le 3/7$, and `g3m`, which is `g3` with $3/7 \le g \le 1/2$.

**Empty tails.** In every pair type that we use, a row with an empty tail must satisfy $y + v \le 1$. The program assumes this. For the types `a`, `a1`, `A`, `N`, `AN`, `M`, `MA`, `M4`, `LA` and all types with a `B` or `b` it follows from the table, because the two bounds total at most 1. For `L` and `V` we show it when the type appears. For $H$ it holds because $h < 1$.

**The size of $v$.** We always have $v \ge h/2 > 2/5$, by (4).

## 5. Counting

**Lemma Y4 (counting).** Let $w \ge 0$ be a weight function on the sizes in $(0,1]$ such that every bin has total weight at most 1. Call $1 - w(T)$ the *deficit* of a row $T$. (It may be negative.) Then the deficits of all rows add up to at least $w(p)$.

*Proof.* The $m$ bins contain all jobs. So all jobs together weigh at most $m$. The $m$ rows contain all jobs except $p$. ∎

We use nine weight functions $w_1, \dots, w_9$. Each of them is nondecreasing. Sizes that are not listed weigh 0.

**$w_1$**, for $3/10 \le p \le 1/3$:

| sizes $s$ | weight |
|---|---|
| $1/5 < s < (6/5 - p)/3$ | $2/9$ |
| $(6/5 - p)/3 \le s < p$ | $5/18$ |
| $p \le s \le 2/5$ | $1/3$ |
| $2/5 < s \le 4/5 - p$ | $4/9$ |
| $4/5 - p < s < 1/5 + p$ | $1/2$ |
| $1/5 + p \le s < 3/5$ | $5/9$ |
| $3/5 \le s \le 1 - p$ | $2/3$ |
| $1 - p < s \le 3/5 + p/3$ | $13/18$ |
| $3/5 + p/3 < s \le 4/5$ | $7/9$ |
| $s > 4/5$ | $1$ |

For $p = 3/10$ some of these ranges are empty, and the size $1/2$ is in two of them. It gets the smaller weight $4/9$.

**$w_2$**, for $2/7 < p \le 1/3$: the weight is $k/6$ for $k/7 < s \le (k+1)/7$, where $k = 1, \dots, 6$.

**$w_3$**, for $3/10 \le p \le 1/3$: $1/6$ for $1/5 < s < p$; $1/3$ for $p \le s \le 1/2$; $2/3$ for $1/2 < s \le 1-p$; $5/6$ for $1 - p < s \le 4/5$; $1$ for $s > 4/5$.

**$w_4$**, for $2/7 < p \le 1/3$: $1/3$ for $p \le s \le 1 - 2p$; $1/2$ for $1 - 2p < s < 2p$; $2/3$ for $2p \le s \le 1 - p$; $1$ for $s > 1 - p$.

**$w_5$**, for $3/10 \le p \le 1/3$: $1/3$ for $1/4 < s \le 1/2$; $2/3$ for $1/2 < s < 3/4$; $1$ for $s \ge 3/4$.

**$w_6$**, for $33/100 \le p \le 1/3$: $1/6$ for $0.27 < s \le 0.3175$; $1/3$ for $0.3175 < s \le 0.365$; $1/2$ for $0.365 < s < 0.635$; $2/3$ for $0.635 \le s < 0.6825$; $5/6$ for $0.6825 \le s < 0.73$; $1$ for $s \ge 0.73$.

**$w_7$**, for $2/7 < p < 3/10$: the weight is $k/4$ for $k/5 < s \le (k+1)/5$, where $k = 1, 2, 3, 4$.

**$w_8$**, for $2/7 < p < 3/10$. Put $\theta = (1.205 - p - 3/7)/2$. Then $0.238 < \theta < 0.246$.

| sizes $s$ | weight |
|---|---|
| $1/5 < s < \theta$ | $1/6$ |
| $\theta \le s < p$ | $1/4$ |
| $p \le s \le 1 - 2p$ | $1/3$ |
| $1 - 2p < s \le 1 - p - \theta$ | $5/12$ |
| $1 - p - \theta < s < p + \theta$ | $1/2$ |
| $p + \theta \le s < 2p$ | $7/12$ |
| $2p \le s \le 1 - p$ | $2/3$ |
| $1 - p < s \le 1 - \theta$ | $3/4$ |
| $1 - \theta < s \le 4/5$ | $5/6$ |
| $s > 4/5$ | $1$ |

**$w_9$**, for $2/7 < p < 3/10$: $1/6$ for $1/5 < s < p$; $1/3$ for $p \le s \le 1/5 + p$; $1/2$ for $1/5 + p < s < 4/5 - p$; $2/3$ for $4/5 - p \le s \le 1-p$; $5/6$ for $1 - p < s \le 4/5$; $1$ for $s > 4/5$.

**Lemma Y5 (computer-assisted).** For each of these functions every bin weighs at most 1.

*Proof.* In each range of sizes the left end is a linear function of $p$, and the range may contain its left end or not. Take a list of ranges, with repetitions allowed. Jobs in these ranges total at least the sum $\sigma(p)$ of the left ends. They total more than that if some range does not contain its left end. The program lists all lists of ranges that could fit into a bin for some $p$ of the stated interval. As $\sigma$ is linear in $p$, it is enough to look at the two ends of the interval. The program finds that all these lists weigh at most 1. There are at most 67 lists for each function. It uses exact fractions. ∎

**Rows with a job of size at least $h$ have no positive deficit.** Such a job weighs 1 in all nine functions, by (4), and because $h > 1 - p$. In particular this holds for the row $H$ if the peak has two jobs.

So only triple rows, pair rows and bad rows can have a positive deficit. If $H$ is one of them, it is a pair row with empty tail.

## 6. The proof of Theorem Y

### 6.1 Cases that the program excludes

A *case* consists of a closed interval $[p_0, p_1]$ and a list of types of rows. At most one of the types is marked with `H=`. For example,

```
3/10 1/3 g3 H=A A
```

is a case. It stands for this statement: *there is no peak with $D \ge D_0$ and $p_0 \le p \le p_1$ that has different rows of the listed types, where the marked row is $H$.* If no row is marked, the listed rows are ordinary columns. In this case the statement holds for a peak with any number of jobs. We then move the set $H$ only as a whole.

If a case has a marked row, the peak has three jobs.

We use 213 cases. For each of them there is a certificate. Section 7 explains why a certificate proves its case. In sections 6.3 and 6.4 we show that the 213 cases prove Theorem Y.

**Short notation.** We write $[R\ S\ T]$ for a case with the rows $R, S, T$. We say that it is used *with $H$* if we need the case itself and also all cases in which one of its pair rows is marked. If two pair rows of a case have the same type, it is enough to mark one of them. For example, `g3 A A` with $H$ means the two cases `g3 A A` and `g3 H=A A`.

### 6.2 Peaks with at least four jobs (by hand)

Let $|P| \ge 4$. Then $p \ge 3/10$. We use $w_1$. Each job of $P$ weighs at least $1/3$, so $P$ weighs at least $4/3$. We show that every ordinary column $T$ weighs at least 1. Then all jobs together weigh at least $m - 1 + 4/3 > m$. This contradicts Lemma Y5.

If $T$ has a job of size at least $h$, this is clear. For triple columns, bad columns and pair columns with a medium job it is shown in 6.3, step 1. That part uses only the facts of sections 2 and 3.

Now let $T$ be a pair column $y \le v$ without a medium job. Divide $P$ into two sets $U$ and $U'$ with at least two jobs each. Both total at least $2p \ge 3/5$. All jobs of $T$ except $y$ and $v$ are small. By Lemma D with $S = \lbrace v \rbrace$ and $S' = \lbrace y \rbrace$ we get $v \ge 3/5$ or $y \ge 3/5$. As $y \le v$, we have $v \ge 3/5$ in both cases. So $T$ weighs at least $2/3 + 1/3 = 1$. ∎

### 6.3 Peaks with two or three jobs and $3/10 \le p \le 1/3$

By Lemma Y2 the bad types are `g2`, `g3`, `g4`, `yv2`, `r4`, `r5`. We use (4) in the form $h \ge 1.205 - p$.

**Step 1: weights $w_1$.** We have $w_1(p) = 1/3$.

*Triple rows* weigh at least $3 \cdot 1/3 = 1$.

*Bad rows* weigh at least 1:

* `g2`: By Lemma Y2, $g + r \ge h$ for a medium job $r < p$. So $g > 1.205 - 2p$. This is more than $1/5 + p$ and more than $1/2$. The weight is at least $5/9 + 2 \cdot 2/9 = 1$.
* `g3` and `g4`: at least $1/3 + 3 \cdot 2/9 = 1$.
* `yv2`: at least $2/3 + 4/9 > 1$.
* `r5`: at least $10/9$.
* `r4`: The three smallest jobs total at least $h$. So the third smallest is at least $h/3 > (6/5 - p)/3$. The two largest jobs weigh $5/18$ each. The weight is at least $2 \cdot 2/9 + 2 \cdot 5/18 = 1$.

*Pair rows with a medium job* weigh more than 1. If $y \le 2/5$, then $v \ge h - 2/5 > 4/5 - p$, and the weight is at least $1/3 + 1/2 + 2/9 > 1$. If $y > 2/5$, it is at least $4/9 + 4/9 + 2/9 > 1$.

*Pair rows without a medium job.*

* Let $y \le 2/5$. Then $v > 4/5 - p$ as before. The weight is at least $1/3 + 1/2$, so the deficit is at most $1/6$. If it is positive, then $v < 3/5$. So the row has type `a`. If moreover $v > 1/5 + p$, then $v > 1/2$ and $v$ weighs $5/9$, and the deficit is at most $1/9$.
* Let $y > 2/5$. The weight is at least $8/9$, so the deficit is at most $1/9$. Suppose it is positive. Then $y$ weighs less than $1/2$, so $y \le 4/5 - p$. Also $v$ weighs less than $5/9$, so $v \le 1/5 + p$. So the row has type `b`.

The packets of a tail of small jobs are at most $1/5$, by Lemma Y3.

All deficits are at most $1/6$, and they add up to at least $1/3$. **So there are two rows $F_1, F_2$, each of type `a` or `b`.**

**No bad row of type `g3s`, `g4`, `r4`, `r5` exists.** Let $R$ be one of these four types. We use the cases $[R\ \texttt{a}\ \texttt{b}]$ and $[R\ \texttt{b}\ \texttt{b}]$ with $H$, and the case $[R\ \texttt{a}\ \texttt{a}]$. For $R \ne$ `g3s` we also use $[R\ \texttt{a}\ \texttt{a}]$ with $H$.

One situation is left: $R$ has type `g3s`, both $F_1$ and $F_2$ have type `a`, and one of them is $H$. If $v \le 1/5 + p$ in both rows, then $v \le 8/15$ and both have type `a1`. This is excluded by the case `g3s H=a1 a1`. Otherwise one of the two deficits is at most $1/9$. The two deficits add up to at most $5/18 < 1/3$. So there is a third row of type `a` or `b`. If it has type `a`, we use the case `g3s H=a a a`. If it has type `b`, the rows $R$, $H$ and this third row are excluded by the case `g3s H=a b`.

**Step 2: weights $w_2$.** We have $w_2(p) = 2/6$, because $p > 2/7$. Every large job weighs at least $2/6$, and every medium job weighs at least $1/6$.

* Triple rows weigh at least 1. So do `yv2` (at least $2/6 + 2/6 + 1/6 + 1/6$).
* `g2`: If $g > 4/7$, the weight is at least $4/6 + 2/6$. If $g \le 4/7$, then each medium job is at least $h - 4/7 > 2/7$ and weighs at least $2/6$. Also $g > 1.205 - 2p > 3/7$ weighs at least $3/6$.
* `g3` with $g > 3/7$ weighs at least $3/6 + 3/6 = 1$.
* The types `g3s`, `g4`, `r4`, `r5` do not exist by step 1.
* Pair rows: If $y > 3/7$, the weight is at least $3/6 + 3/6$. Let $y \le 3/7$. Then $v > 3/7$, because $h > 6/7$. If $v > 4/7$, the weight is at least $2/6 + 4/6$. Otherwise it is at least $2/6 + 3/6$. It is at least 1 if the tail has a job larger than $1/7$. So a positive deficit is at most $1/6$, and then $y \le 3/7$, $v \le 4/7$, and all jobs of the tail are at most $1/7$. There is no medium job in the tail, and the packets are at most $1/7$ by Lemma Y3, because $0.13 < 1/7$. So the row has type `A`.

**So there are two rows $A_1, A_2$ of type `A`.**

**No row of type `g3` exists**, whatever its job $g$ is. This is the case `g3 A A` with $H$.

**Step 3: weights $w_3$.** We have $w_3(p) = 1/3$.

* Triple rows weigh at least 1. So do `yv2` ($2/3 + 2/6$) and `g2` ($g > 1.205 - 2p > 1/2$, so $2/3 + 2/6$). The other bad types do not exist.
* Pair rows weigh at least 1 if $v > 1/2$.

**So there is a pair row with $y \le v \le 1/2$.** It may have any tail. We call it $c$. It has type `M`. If $c$ also has type `A`, it has type `MA`, and we number the rows such that $c = A_1$. Otherwise $c$, $A_1$, $A_2$ are three different rows.

**No row of type `g2` or `yv2` exists.** For $R$ equal to `g2` and `yv2` we use the cases $[R\ \texttt{MA}\ \texttt{A}]$ and $[R\ \texttt{M}\ \texttt{A}\ \texttt{A}]$ with $H$.

**So there are no bad rows at all.**

**Step 4: weights $w_4$, $w_5$, $w_6$.** Each of them gives $p$ the weight $1/3$, and each large job at least $1/3$. So triple rows weigh at least 1, and only pair rows can have a positive deficit.

* *$w_4$.* We have $2(1 - 2p) < h$, because $p > 0.265$. So $v > 1 - 2p$, and $v$ weighs at least $1/2$. If $y > 1 - 2p$ or $v \ge 2p$, the row weighs at least 1. So a positive deficit means $y \le 1 - 2p$ and $v < 2p$, and it is at most $1/6$. **So there are two rows $B_1, B_2$ of type `B`.**
* *$w_5$.* A pair row weighs at least 1 if $v > 1/2$ or if the tail has a job larger than $1/4$. So there is a row of type `M4`. (The packets are at most $1/5$.) For $p \ge 261/800$ **we now choose such a row as $c$**, in place of the row from step 3. It also has type `M`. As before, if it has type `A`, it has type `MA`, and we number the rows such that $c = A_1$.
* *$w_6$, only for $p \ge 33/100$.* As $2 \cdot 0.365 < h$, we have $v > 0.365$. If $y > 0.365$ or $v \ge 0.635$, the row weighs at least 1. The same holds if the tail has a job larger than $0.27$, because $1/3 + 1/2 + 1/6 = 1$. So a positive deficit is at most $1/6$, and the row has type `N`. **So for $p \ge 33/100$ there are two rows $N_1, N_2$ of type `N`.**

**Step 5: the end.** For $p \le 33/100$ we use the rows $c, A_1, A_2, B_1, B_2$. For $p \ge 33/100$ we use $c, A_1, A_2, N_1, N_2$. Some of these rows can be equal.

The row $c$ is not a $B_i$ and not an $N_i$. Indeed $v \le 1/2$ in $c$, so $y \ge h - 1/2 \ge 0.705 - p$. This is more than $1 - 2p$, because $p > 0.295$. It is also more than $0.365$, because $p \le 1/3$.

A row that is both an $A_i$ and a $B_j$ has type `AB`. A row that is both an $A_i$ and an $N_j$ has type `AN`. We write `m` for `M` if $p \le 261/800$ and for `M4` if $p \ge 261/800$. For $p \le 33/100$ there are five possibilities:

* $c$ is not an $A_i$, and 0, 1 or 2 rows are both an $A_i$ and a $B_j$: $[\texttt{m A A B B}]$, $[\texttt{m A AB B}]$, $[\texttt{m AB AB}]$.
* $c = A_1$, and $A_2$ is not a $B_j$ or is one: $[\texttt{MA A B B}]$, $[\texttt{MA AB B}]$.

For $p \ge 33/100$ the same five lists occur with `N` in place of `B`. We use all these cases with $H$. The interval is divided at

$$\tfrac{3}{10},\ \tfrac{8}{25},\ \tfrac{261}{800},\ \tfrac{21}{64},\ \tfrac{33}{100},\ \tfrac{199}{600},\ \tfrac{133}{400},\ \tfrac13 .$$

So there are $7 \cdot 5 = 35$ cases without a mark and $7 \cdot 15 = 105$ cases with a mark. They exclude all possibilities. This is a contradiction. ∎

### 6.4 Peaks with two jobs and $2/7 < p < 3/10$

Now the row $H$ is the single job $h$ and has no positive deficit. So all rows below are ordinary columns, and no row is marked. We have $h > 0.905$. By Lemma Y2 the bad types are `g2`, `g3`, `g4`, `yv2`, `yv3`, `r5`. All cases in this section have the interval $[2/7, 3/10]$.

**Step 1: weights $w_7$ and $w_8$.**

*$w_7$.* We have $w_7(p) = 1/4$. All large and medium jobs weigh at least $1/4$.

* Bad rows weigh at least 1: `g2` has $g > 1.205 - 2p > 3/5$, so its weight is at least $3/4 + 2/4$. The others have at least four jobs.
* A pair row has $v \ge h/2 > 2/5$, so $v$ weighs at least $2/4$. With a medium job the row weighs at least $1/4 + 2/4 + 1/4 = 1$. Without one it weighs at least 1 if $y > 2/5$ or $v > 3/5$.
* A triple row with a medium job, or with at least four large jobs, or with a large job above $2/5$, weighs at least 1.

**So there is a row $F$ of type `a`, `T0` or `T1`.** The packets in `T1` are at most $1/5$, by Lemma Y3.

*$w_8$.* We have $w_8(p) = 1/3$. Note that $1 - 2p < 3/7$ and $1 - p - \theta < 0.47 < 1/2$.

* Triple rows weigh at least 1.
* `g2`: $g > 1.205 - 2p > 2p$, so at least $2/3 + 2/6$. `yv2`, `yv3`: at least $2/3 + 2/6$. `g4`: at least $1/3 + 4/6$. So all of them weigh at least 1.
* `g3` with $g \le 3/7$: Let $r \ge r' \ge r''$ be the medium jobs. By Lemma Y2, $g + r' + r'' \ge h$. So $r' \ge (h - 3/7)/2 \ge \theta$. The weight is at least $1/3 + 1/4 + 1/4 + 1/6 = 1$.
* `g3` with $g > 1/2$: at least $1/2 + 3/6 = 1$.
* `g3` with $3/7 < g \le 1/2$ has type `g3m`. As $g > 1 - 2p$, the weight is at least $5/12 + 3/6$. The deficit is at most $1/12$.
* `r5`: at least $5/6$. The deficit is at most $1/6$.
* Pair rows with $y \le 1 - 2p$: then $v \ge h - (1 - 2p) \ge 0.205 + p > 1 - p - \theta$. So $v$ weighs at least $1/2$. If $v \ge 2p$, the row weighs at least 1. Otherwise $y + v < 1$.
* Pair rows with $1 - 2p < y \le 1 - p - \theta$: both $y$ and $v$ weigh at least $5/12$. If $v \ge p + \theta$, the row weighs at least $5/12 + 7/12 = 1$. Otherwise $y + v < 1$.
* Pair rows with $y > 1 - p - \theta$ weigh at least $1/2 + 1/2 = 1$.

In every pair row the two large jobs weigh at least $5/6$: this is $1/3 + 1/2$ in the first kind, $5/12 + 5/12$ in the second kind, and $1$ in the third kind. So a pair row with a medium job weighs at least 1. A pair row with a positive deficit therefore has no medium job, its deficit is at most $1/6$, and $y \le 1 - p - \theta < 12/25$, $v < 2p < 3/5$, $y + v < 1$. So it has type `V`.

**No row of type `r5` exists.** Let $R$ be such a row. If $F$ has type `a`, we use the case `r5 a`. Let $F$ have type `T0` or `T1`. In $w_8$ the row $F$ has no positive deficit, and $R$ has deficit at most $1/6$. So the other rows have total deficit at least $1/6$. So among them there is a row of type `V`, or another row of type `r5`, or there are two rows of type `g3m`. We use the cases $[\texttt{r5}\ F\ \texttt{V}]$, $[\texttt{r5}\ F\ \texttt{r5}]$, $[\texttt{r5}\ F\ \texttt{g3m g3m}]$.

**No row of type `g3s` exists.** If $F$ has type `a`, we use the case `g3s a`. Let $F$ have type `T0` or `T1`. In $w_8$ neither $F$ nor the row `g3s` has a positive deficit. (If $g = 3/7$, this is the third item of the list.) So the other rows have total deficit at least $1/3$, and there are no rows `r5` any more. So there is a row of type `V`, or there are at least four rows of type `g3m`. We use the cases $[\texttt{g3s}\ F\ \texttt{V}]$ and $[\texttt{g3s}\ F\ \texttt{g3m g3m}]$.

**Step 2: weights $w_2$.** As in step 2 of section 6.3, the following rows weigh at least 1: triple rows, `yv2`, `yv3`, `g2`, and `g3` with $g > 3/7$. Also `g4` weighs at least $2/6 + 4/6$. The types `g3s` and `r5` do not exist. Pair rows behave as before. **So there are two rows $A_1, A_2$ of type `A`.**

**No row of type `g3` exists**, by the case `g3 A A`.

**Step 3: weights $w_9$.** We have $w_9(p) = 1/3$. Here $1/5 + p < 1/2 < 4/5 - p$.

* Triple rows weigh at least 1. So do `g2` ($g > 3/5 > 4/5 - p$, so $2/3 + 2/6$), `yv2`, `yv3` and `g4`.
* Pair rows weigh at least 1 if $v \ge 4/5 - p$, or if $y > 1/5 + p$.

**So there is a pair row $c$ with $y \le 1/5 + p$ and $v < 4/5 - p$.** It may have any tail. We have $y \le 1/2$, $v < 18/35 < 103/200$, and $y + v < 1$. So $c$ has type `L`. If $c$ also has type `A`, it has type `LA`, and we put $c = A_1$.

**No row of type `g2`, `g4`, `yv2`, `yv3` exists.** For each of these types $R$ we use the cases $[R\ \texttt{LA A}]$ and $[R\ \texttt{L A A}]$. So there are no bad rows at all.

**Step 4: weights $w_4$.** As in step 4 of section 6.3 **there are two rows $B_1, B_2$ of type `B`.** Now $c$ can also be one of them. There are nine possibilities.

* $c$ is neither an $A_i$ nor a $B_j$: $[\texttt{L A A B B}]$, $[\texttt{L A AB B}]$, $[\texttt{L AB AB}]$.
* $c = A_1$ is not a $B_j$: $[\texttt{LA A B B}]$, $[\texttt{LA AB B}]$.
* $c = B_1$ is not an $A_i$: $[\texttt{LB A A B}]$, $[\texttt{LB AB A}]$.
* $c = A_1 = B_1$: $[\texttt{LAB A B}]$, $[\texttt{LAB AB}]$.

All of them are excluded by certificates. This contradiction finishes the proof of Theorem Y. ∎

### 6.5 The number of cases

| part | cases |
|---|---|
| 6.3, step 1 | 29 |
| 6.3, step 2 | 2 |
| 6.3, step 3 | 12 |
| 6.3, step 5 | 140 |
| 6.4, step 1 | 12 |
| 6.4, step 2 | 1 |
| 6.4, step 3 | 8 |
| 6.4, step 4 | 9 |
| total | 213 |

The program makes this list itself, from the description above. The command `python -I check_medium_jobs.py cases`, run inside the folder `medium-jobs`, prints it. There the steps are called `I.1` to `I.3`, `I.4` (for step 5 of 6.3), and `II.1` to `II.4`.

## 7. What a certificate proves

Fix a case with the interval $[p_0, p_1]$. Suppose that there is a peak with $D \ge D_0$ and $p_0 \le p \le p_1$ that has the listed rows.

**Variables.** We take the numbers $p$ and $D$ and the sizes of the parts of all listed rows as variables. A part is a large job, a medium job, or a tail part. For the marked row $H$ there is only one variable $x_2$, because $x_1 = h - x_2$. Each variable lies in a known interval. The conditions on the rows are linear inequalities in the variables. We write them with $\le$, also where sections 3 to 6 give a strict inequality. Section 8 has the complete list.

**Re-deals.** We use the peak, the listed ordinary columns, and two extra machines. Each extra machine contains one job of size 1 and nothing else. By the Pad Lemma, used twice, $x$ together with these two machines is a least-squares schedule. A *move* places the jobs and packets of the peak and of the listed columns in a new way on these machines. The two unit jobs stay where they are. If $H$ is not marked, it is moved as one job of size $h$.

The *deviation* of a machine is its load minus 1. For a fixed number of machines and fixed jobs, the sum of squared loads and the sum of squared deviations differ by a constant. So for each move

$$\sum o^2 - \sum n^2 \le 0 , \tag{6}$$

where $o$ runs through the old and $n$ through the new deviations of the machines whose set of jobs has changed. The old deviation of an extra machine is 0. All deviations are linear in the variables.

**Linear form of (6).** Suppose that a new deviation $n$ lies in $[a, b]$. Then $(n - a)(n - b) \le 0$, so $n^2 \le (a+b)\ n - ab$. For every number $t$ we have $o^2 \ge 2to - t^2$. So (6) implies

$$\sum \bigl( 2 t o - t^2 \bigr) - \sum \bigl( (a+b)\ n - ab \bigr) \le 0 , \tag{7}$$

with one number $t$ for each old deviation and one interval $[a,b]$ for each new deviation. We call (7) a *cut*. It is a linear inequality.

**The tree.** A certificate is a binary tree. At each node we have a list of valid linear inequalities $F \le 0$ and an interval for each new deviation that is used. At the root these are the inequalities of the case, and intervals that are proved from them. There are four kinds of steps.

* *Tighten:* prove a better upper or lower bound for one new deviation $f$.
* *Cut:* add a cut (7) that uses the present intervals.
* *Branch:* choose a new deviation $f$ and a number $z$. In the first subtree we add $f \le z$, in the second one $f \ge z$.
* *Leaf:* show that the inequalities contradict each other.

**How a bound or a contradiction is shown.** Let $F_i \le 0$ be valid inequalities and $k_i \ge 0$. To prove $f \ge z$, we take a number $q > 0$ and the sum $G = q f + \sum k_i F_i$. Its smallest value over the product of the intervals of the variables is easy to compute, because $G$ is linear. If it is at least $qz$, then $q f \ge G \ge qz$. An upper bound is a lower bound for $-f$. In a leaf we take $G = \sum k_i F_i$. If its smallest value is positive, we have $0 < G \le 0$, a contradiction.

So if all steps are correct and every branch ends in a leaf, the peak with these rows does not exist. ∎

## 8. The certificate format

The certificates are text files, compressed with xz. Each file contains several certificates, one after the other. All numbers are integers, except in the first line of a certificate. The unit of size is $1/N$ with

$$N = 1075200 = 2^{11} \cdot 3 \cdot 5^2 \cdot 7 .$$

**First line:** `CASE p0 p1 row row ...`, as in section 6.1. For example `CASE 3/10 1/3 g3 H=A A`.

**Variables.** They are numbered $0, 1, 2, \dots$ in this order: $p$, $D$, and then the variables of each row, in the order of the first line:

* pair row: $y$, $v$, $r_1$, $r_2$; the marked row: only $x_2$;
* triple row: $t_1 \ge t_2 \ge t_3$, and for `T1` also $r_1$, $r_2$;
* bad row: the large jobs in decreasing order, then the medium jobs in decreasing order.

**Intervals of the variables.**

* $p$: $[p_0, p_1]$. $D$: $[41/200, 1/3]$.
* $y$ and $x_2$: from $p_0$ to the number in the table of section 4. For `b` the interval is $[2/5, 1/2]$. For a type with a `B` the right end is at most $1 - 2p_0$.
* $v$: from $2/5$ to the number in the table. For `b` the right end is $1/5 + p_1$. For a type with a `B` it is at most $2p_1$.
* $r_1$, $r_2$ in a pair row: from $0$ to the number in the table, with $p_1$ for $p$. In `T1`: $[0, 1/5]$.
* $t_1, t_2, t_3$: $[p_0, 2/5]$.
* A large job in a bad row: $[p_0, 4/5]$. But $g$ has the interval $[p_0, 3/7]$ in `g3s` and $[3/7, 1/2]$ in `g3m`.
* A medium job: $[1/5, p_1]$.

(In the table, `B` itself has the bounds $1 - 2p$ and $2p$, so its intervals are $[p_0, 1 - 2p_0]$ and $[2/5, 2p_1]$.)

**Inequalities.** They are numbered $0, 1, 2, \dots$ in this order.

1. $D \le p$.
2. If a row is marked: $p \le x_2$; $x_2 \le x_1$; $x_1 \le$ the right end of the interval for $v$ of its type; then the *extra inequalities* of its type with $y = x_2$ and $v = x_1$.
3. For each ordinary row, in the order of the first line:
   * *Pair row:* $p \le y$; $y \le v$; $h \le y + v$; the extra inequalities; $y + v + r_2 \le 1$; $r_2 \le r_1$; $r_1 \le p$; $r_2 \le p$. If the row before it in the first line is an unmarked row of the same type: $y$ is at most the $y$ of that row. (We may choose the order of two such rows.)
   * *Triple row:* $p \le t_1$; $p \le t_2$; $p \le t_3$; $t_2 \le t_1$; $t_3 \le t_2$; $h \le t_1 + t_2 + t_3$. For `T1` also: $t_1 + t_2 + t_3 + r_2 \le 1$; $r_2 \le r_1$.
   * *Bad row:* for each job $s$ of the row, in the order of the variables: if $s$ is large, $p \le s$ and $s \le h$; if $s$ is medium, $s \le p$ and $h \le \ell - s$; then $\ell - s \le 1$; then, if the job before it is of the same kind (large or medium), $s$ is at most that job. Here $\ell$ is the total size of the row.

The extra inequalities are $y \le 4/5 - p$ and $v \le 1/5 + p$ for the type `b`, and $y \le 1 - 2p$ and $v \le 2p$ for the types with a `B`. Other types have none.

An inequality $a \le b$ is used in the form $F = N(a - b) \le 0$, with $a$ and $b$ in units of $1/N$.

**Jobs.** They are numbered $0, 1, 2, \dots$ in this order: the jobs of the peak, and then the parts of the ordinary rows, in the order of the variables. The jobs of the peak are $h, p$ if no row is marked, and $x_1, x_2, p$ if a row is marked.

**Machines.** Machine 0 is the peak. Machines $1, 2, \dots$ are the ordinary rows in the order of the first line. Then there are the two extra machines.

**Lists of multipliers.** In the lines below, `list` means a list `i k i k ...` of pairs. The pair `i k` stands for the multiplier $k \ge 0$ of the inequality number $i$. The inequalities of the case have the numbers from above. The inequalities that are added by the lines `C` and `B` get the next free numbers.

**Lines before the tree.**

* `D e j j ... | a q list | b q list` introduces a new deviation: the deviation of a machine that gets exactly the jobs `j j ...` (possibly none). `e` is 1 for an extra machine and 0 for another machine. So the deviation is the total size of the jobs, minus 1 if `e` is 0. The line also gives its interval $[a, b]$ at the root, with a proof of both bounds as in section 7. The new deviations are numbered $0, 1, 2, \dots$
* `M k k ...` introduces a move. It lists the new machine of every job, in the order of the jobs. The deviations of all machines whose set of jobs changes must have been introduced before. The moves are numbered $0, 1, 2, \dots$

**Lines of the tree.** The tree is written from the root, each node before its subtrees.

* `T f u z q list` tightens the interval of the new deviation number `f`. If `u` is 1, `z` is the new right end. If `u` is 0, `z` is the new left end.
* `C k t t ...` adds the cut (7) for the move number `k`, with the present intervals. There is one number `t` for each machine whose set of jobs changes, in the order of the machines, without the extra machines. The cut is written in units of $1/N^2$.
* `B f z` is a branch. The next lines are the first subtree, with the inequality $F = N(f - z) \le 0$ and the right end `z`. After them comes the second subtree, with $F = N(z - f) \le 0$ and the left end `z`. All inequalities and intervals that were added in the first subtree are forgotten there.
* `L list` is a leaf.

**Last line:** `END`.

*What the program checks in the lists.* With $F_i$ as above, it computes the exact minimum over the intervals of the variables. For a lower bound it checks that the minimum of $qNf + \sum k_i F_i$ is at least $qNz$. For an upper bound it uses $-f$ and $-z$. For a leaf it checks that the minimum of $\sum k_i F_i$ is positive. All computations use integers of any length.

## 9. Running the program

Download the certificate files from [release v1.3](https://github.com/snaildev99/least-squares-schedules/releases/tag/v1.3) into the folder [`medium-jobs`](medium-jobs). There are nine files, 191 MB together. Their SHA-256 sums are in [`medium-jobs/RELEASE_FILES.txt`](medium-jobs/RELEASE_FILES.txt). Then run inside the folder `medium-jobs`:

```
python -I check_medium_jobs.py
```

It needs Python 3.8 or later and only the standard library. It reads the compressed files directly. It uses all processors. The option `-j 4` limits it to 4 processes. The option `-d FOLDER` names another folder with the certificate files.

The program does three things. It checks Lemma Y5 for the nine weight functions. It checks every certificate. It makes the list of the 213 needed cases and checks that each of them has an accepted certificate. The last line should be `All parts accepted: X < 1.205 C under the conditions of Theorem Y.` With 3 processes on a busy desktop computer our runs took between 100 and 280 seconds, depending on the other load.

In the same folder, `python -I check_medium_jobs.py counts` does only the first part. It needs no download and takes less than a second.

The files are:

| file | part of section 6 | cases | leaves |
|---|---|---|---|
| `mj_three_tenths.txt.xz` | 6.3, steps 1 to 3 | 43 | 22685 |
| `mj_chain_1.txt.xz` | 6.3, step 5, $[3/10,\ 8/25]$ | 20 | 29380 |
| `mj_chain_2.txt.xz` | 6.3, step 5, $[8/25,\ 261/800]$ | 20 | 24542 |
| `mj_chain_3.txt.xz` | 6.3, step 5, $[261/800,\ 21/64]$ | 20 | 23919 |
| `mj_chain_4.txt.xz` | 6.3, step 5, $[21/64,\ 33/100]$ | 20 | 30948 |
| `mj_chain_5.txt.xz` | 6.3, step 5, $[33/100,\ 199/600]$ | 20 | 42452 |
| `mj_chain_6.txt.xz` | 6.3, step 5, $[199/600,\ 133/400]$ | 20 | 42281 |
| `mj_chain_7.txt.xz` | 6.3, step 5, $[133/400,\ 1/3]$ | 20 | 44319 |
| `mj_two_sevenths.txt.xz` | 6.4 | 30 | 29352 |

## 10. What was checked, and how

**The certificates.** The program in the folder `medium-jobs` accepts all nine files. The certificates were found by a search program that uses floating-point numbers. The proof does not depend on it, and it is not included. Before they were brought into the format of section 8, a second exact checker accepted all 213 certificates. That checker was written separately, in C++, and is not included here either.

**The inequalities.** For all 213 cases the variables, intervals, inequalities and jobs of section 8 agree with those of another checker, which an AI referee wrote separately from the working notes on which this text is based.

**Damaged certificates.** We took six small certificates. In each test we changed one number at random. The program rejected 991 of 1200 damaged copies. We also removed one line at random, and it rejected 378 of 396 copies. The other copies can still be correct proofs. For example, every number $t$ is allowed in a cut (7), a bound may be weaker than necessary, and a line may be superfluous. The program also rejected a certificate with another interval for $p$, with other types of rows, or with $D_0 = 0.19$. It rejected files with a changed bit, with a missing end, with a missing certificate, and with two exchanged first lines.

**The hand-made part.** We drew random rows that satisfy (2), (5) and Lemma Y1, for random $p$ and $D$. About 230000 of them passed these conditions. We computed their types and their weights $w_1, \dots, w_9$, as they are written in this note. Every row had one of the types in Lemma Y2, and every row with a positive deficit was of a type that section 6 allows. This is a test and not a proof.

**The written proof.** Two AI referees re-derived the argument from the working notes: the facts in section 3, the weights, the list of cases, and the step from the cases to the theorem. No human expert has checked any of this.

## 11. Credits

* Akaki Mamageishvili and Paolo Penna found the family with ratio tending to $7/6$ and proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). It is not used here.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) shows that rearrangements of a bounded number of machines cannot give $7/6$ in general. Each certificate in this note compares $x$ only with schedules that differ from it on at most eight machines. Two of the eight are the extra machines of the Pad Lemma.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
