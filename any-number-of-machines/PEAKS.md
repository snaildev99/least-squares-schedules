# Least-squares schedules: the jobs on the busiest machine, and small integer sizes

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. Theorems P, L and I are computer-assisted: parts of their proofs are finite checks done by the programs in this folder.

**The 7/6 question is still open.** This note bounds the ratio when the busiest machine has at least three jobs, and it proves 7/6 for integer sizes with a small best makespan. It does not prove 7/6 for all instances.

This is a sequel to [PROOF.md](PROOF.md), which we call *the first note*. The question, its history and the notation are explained there. From it we use only the notation and fact (1) of its section 3. Both are repeated in section 2.

## 1. Results

Finitely many jobs are put on $m$ identical machines. $C$ is the best (smallest possible) makespan. $x$ is a least-squares schedule, that is, a schedule whose sum of squared loads is as small as possible. $X$ is the makespan of $x$. The conjecture is $X \le 7C/6$.

All results hold for every number $m$ of machines.

### The number of jobs on the busiest machine

**Theorem P.** Let a machine of load $X$ in $x$ have exactly $k$ jobs.

| jobs $k$ on this machine | bound | how it is proved |
|---|---|---|
| 7 or more | $X < 7C/6$ | by hand |
| 6 | $X \le 7C/6$ | computer-assisted |
| 5 | $X \le 85C/72 = 1.1805\dots C$ | computer-assisted |
| 4 | $X \le 6C/5$ | computer-assisted |
| 3 | $X \le 49C/40 = 1.225\ C$ | computer-assisted |

The job sizes can be any positive real numbers.

**Theorem L (some machine has a low load).** Let a machine of load $X$ in $x$ have exactly $k$ jobs, and let $L$ be the smallest load in $x$. The sizes can be any positive real numbers. The proof is computer-assisted.

| jobs $k$ | condition | bound |
|---|---|---|
| 5 | $L \le 346C/360 = 173C/180$ | $X \le 7C/6$ |
| 4 | $L \le 342C/360 = 19C/20$ | $X \le 7C/6$ |
| 3 | $L \le 229C/240$ | $X \le 29C/24$ |

**Corollaries.** Let $P$ be any machine of load $X$ in $x$.

* If $X > 7C/6$, then $P$ has at most 5 jobs. If it has 4 or 5 jobs, then all loads of $x$ are above $19C/20$.
* If $X > 6C/5$, then $P$ has 2 or 3 jobs.
* If $X > 49C/40$, then $P$ has exactly 2 jobs.

(A machine with one job has load at most $C$. Also $173/180 > 19/20$ and $85/72 < 6/5 < 49/40$.)

**What these theorems do not say.**

* They say nothing about a busiest machine with two jobs.
* We do not claim that the bounds are sharp.
* An anonymous, computer-assisted preprint that is not peer reviewed ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)) gives $X \le 29C/24 = 1.2083\dots C$ for all instances. We do not use it. If it is correct, the lines for three jobs in both tables give nothing new, because their bounds are $49/40 > 29/24$ and $29/24$. The lines for four or more jobs are below $29/24$.

The main tool is proved by hand and holds for every $m$. It is the Domination Lemma (Lemma D in section 3). In words: every other machine must imitate the busiest machine. Split the busiest machine into two nonempty parts, and split the large jobs of another machine into two parts, in any way. Then the first part of the other machine is at least as large as the first part of the busiest machine, or the second part is at least as large as the second part.

### Integer sizes

**Theorem I (computer-assisted).** Let all job sizes be positive integers. Then for every $m$:

* if $C \le 2$, then $X = C$;
* if $3 \le C \le 23$, then $X \le \lfloor (7C-3)/6 \rfloor$;
* if $C = 24, 25, 26$, then $X \le 28, 29, 30$ in this order. These numbers are $\lfloor 7C/6 \rfloor$.

So $X \le 7C/6$ whenever the sizes are integers and $C \le 26$.

For $C = 24, 25, 26$ the bound is $\lfloor 7C/6 \rfloor$ and not $\lfloor (7C-3)/6 \rfloor$. For example, $X = 28$ with $C = 24$ is not excluded by the theorem.

**Warning.** Theorem I says nothing about general real sizes, and nothing about integer sizes with $C \ge 27$. Rational sizes can be scaled to integers, but then $C$ is usually much larger than 26. A bound for *all* integers $C$ would give the bound for all real sizes (section 8). A bound for $C \le 26$ alone does not.

## 2. Notation and facts from the first note

We write a job and its size with the same letter. For a set $S$ of jobs, $\ell(S)$ is its total size. The machines of $x$ are called *columns*. We identify a column with the set of its jobs. We fix a schedule $y$ of all jobs with all loads at most $C$, and we call its machines *bins*. In particular every job is at most $C$. The number of machines and the total size are the same for $x$ and $y$.

**(1) Exchange.** Let $T$ and $T'$ be two different columns, let $S \subseteq T$ and $S' \subseteq T'$, and let $\ell(S) > \ell(S')$. The sets may be empty. Then $\ell(T') - \ell(S') \ge \ell(T) - \ell(S)$.

This is proved in section 3 of the first note. We also need a variant of its fact (3).

**(2) Three loads.** Suppose three loads are replaced by three loads with the same sum. Suppose no new load is larger than the largest old load, and all new loads are larger than the smallest old load. Then the sum of squares becomes smaller.

*Proof.* Let $a_1 \le a_2 \le a_3$ be the old and $b_1 \le b_2 \le b_3$ the new loads. Put $u = b_1 - a_1 > 0$ and $v = a_3 - b_3 \ge 0$. Then $a_2 - b_2 = u - v$. The old sum of squares minus the new one is

$$-u(a_1+b_1) + (u-v)(a_2+b_2) + v(a_3+b_3) = u(a_2 - a_1 + b_2 - b_1) + v(a_3 - a_2 + b_3 - b_2) \ge 0 .$$

Suppose this is 0. As $u > 0$, we get $a_1 = a_2$ and $b_1 = b_2$. Then $u - v = a_2 - b_2 = -u$, so $v = 2u > 0$. Hence also $a_2 = a_3$ and $b_2 = b_3$. So all old loads are equal and all new loads are equal. The sums are the same, so $a_1 = b_1$, a contradiction. ∎

## 3. The Domination Lemma

In this section $C = 1$. Let $X = 1 + D$ with $D > 0$, and let $P$ be a column of load $X$. There may be other columns of load $X$. Let $1 - d$ be the smallest load of $x$. The total size is at most $m$, because of $y$, and one load is above 1. So some load is below 1, and $d > 0$.

**(3) Every job of $P$ is at least $D + d$.**

*Proof.* Let $p$ be a job of $P$, and let $T_0$ be a column of load $1-d$. It is not $P$. By (1) for $\lbrace p \rbrace$ and the empty set, $1 - d \ge 1 + D - p$. ∎

**Lemma C (Crossing Lemma).** Let $U$ be a nonempty subset of $P$ with $U \ne P$, and put $\sigma = \ell(U)$. Let $T$ be a column other than $P$. (It may have load $X$, and it may be a column of smallest load.) Let $Z \subseteq T$, where $Z$ may be empty, and let $b$ be a job of $T$ outside $Z$ with $b < D + d$. Then it is impossible that

$$\ell(Z) < \sigma \le \ell(Z) + b .$$

*Proof.* Suppose it holds. Put $a = \ell(Z)$ and $\ell(T) = 1 + e$. So $-d \le e \le D$. From (1) for $U$ and $Z$ we get $\ell(T) - a \ge X - \sigma$, that is,

$$e + \sigma - a \ge D .$$

*Case 1: $T$ has the smallest load.* Then $e = -d$, so $\sigma - a \ge D + d > b$. But $\sigma - a \le b$, a contradiction.

*Case 2: $T$ does not have the smallest load.* Let $T_0$ be a column of load $1 - d$. The columns $P$, $T$ and $T_0$ are different. Move $U$ from $P$ to $T$, move $Z$ from $T$ to $P$, and move $b$ from $T$ to $T_0$. The new loads, minus 1, are

* for $P$: $D - (\sigma - a)$. This is less than $D$, because $a < \sigma$. It is more than $-d$, because $\sigma - a \le b < D + d$.
* for $T$: $e + \sigma - a - b$. This is at most $e \le D$, because $\sigma \le a + b$. It is at least $D - b > -d$, because $e + \sigma - a \ge D$ and $b < D + d$.
* for $T_0$: $b - d$. This is less than $D$ and more than $-d$.

The largest of the three old loads is $1 + D$ and the smallest is $1 - d$. So by (2) the sum of squares becomes smaller. This contradicts the choice of $x$. ∎

**Lemma D (Domination Lemma).** Let $T$ be a column other than $P$. (It may have load $X$, and it may be a column of smallest load.) Let $S$ and $S'$ be disjoint subsets of $T$ that together contain every job of $T$ of size at least $D + d$. They may contain more jobs, and each of them may be empty. Let $P = U \cup U'$ be a split of $P$ into two disjoint nonempty parts. Then

$$\ell(S) \ge \ell(U) \qquad \text{or} \qquad \ell(S') \ge \ell(U') .$$

*Proof.* Suppose $\ell(S) < \ell(U)$ and $\ell(S') < \ell(U')$. Let $R$ be the set of the jobs of $T$ outside $S \cup S'$. They are all smaller than $D + d$. Add them to $S$ one at a time. At the start the total size is below $\ell(U)$. By Lemma C no step takes it from below $\ell(U)$ to $\ell(U)$ or more. So $\ell(S \cup R) < \ell(U)$. Now (1) for $U$ in $P$ and $S \cup R$ in $T$ gives

$$\ell(S') = \ell(T) - \ell(S \cup R) \ge X - \ell(U) = \ell(U') ,$$

a contradiction. ∎

For example, take $S = \emptyset$ and $U = \lbrace p \rbrace$. Then the jobs of size at least $D + d$ in $T$ have total size at least $X - p$, for every job $p$ of $P$.

**Definition.** Let $A$ be a list of at least two positive numbers and $B$ a finite list of positive numbers. We say that $B$ *dominates* $A$ if for every split of $A$ into two nonempty parts $U, U'$ and every split of $B$ into two parts $S, S'$ (possibly empty) we have $\ell(S) \ge \ell(U)$ or $\ell(S') \ge \ell(U')$.

If $B$ dominates $A$, and $A'$ arises from $A$ by making some numbers smaller (but still positive), then $B$ dominates $A'$, because each part of $A'$ is at most the matching part of $A$.

## 4. From Lemma D to weight functions

We keep $C = 1$ and the notation of section 3. Let $P$ have exactly $k \ge 3$ jobs. By (3),

$$1 + D = \ell(P) \ge k(D + d) > kD . \tag{4}$$

So $D < 1/(k-1)$. **For $k \ge 7$ this gives $X < 7/6$ and proves the first line of Theorem P.** Also every load of $x$ is at most $1 + D$, so

$$\text{every load of } x \text{ is less than } \frac{k}{k-1} . \tag{5}$$

We must use this cap below, and not $1 + D_0$, because the other columns may have loads up to the true value $1 + D$.

Now fix a number $D_0 > 0$ with $kD_0 < 1 + D_0$. We want to show $X \le 1 + D_0$. Suppose $D > D_0$.

**The smaller list $P'$.** By (4), $kd \le 1 - (k-1)D < 1 - (k-1)D_0$. So

$$k(D_0 + d) < 1 + D_0 . \tag{6}$$

This inequality is strict. All jobs of $P$ are at least $D + d > D_0 + d$. Let all of them decrease continuously to $D_0 + d$. The total size falls from $1 + D$ to $k(D_0+d)$, so at some moment it is exactly $1 + D_0$. Let $P'$ be the list at this moment, with $p_1' \ge \dots \ge p_k'$. So

$$p_1' + \dots + p_k' = 1 + D_0, \qquad D_0 + d \le p_i' \le 1 . \tag{7}$$

Each $p_i'$ is at most a job of $P$, and jobs are at most $C = 1$.

**Lemma W (weights).** Let $\theta$ be a number with $D_0 \le \theta \le D_0 + d$. If $\theta = D_0$, call a size $s$ *big* if $s > \theta$. If $\theta > D_0$, call it big if $s \ge \theta$. There is no function $w$ on the sizes in $(0, 1]$ with all of the following properties.

* $w$ is 0 on the sizes that are not big, and it is nonnegative and nondecreasing on the big sizes.
* (i) Every finite list of big sizes with total size at most 1 has total weight at most 1.
* (ii) Every finite list of big sizes that dominates $P'$ and has total size less than $k/(k-1)$ has total weight at least 1.
* (iii) The total weight of $P'$ is more than 1.

*Proof.* Suppose $w$ exists. Every size of at least $D + d$ is big, because $D > D_0$. In particular all jobs of $P$ are big. So are all numbers of $P'$: they are at least $D_0 + d$, which is at least $\theta$ and more than $D_0$.

Let $T$ be a column other than $P$. By Lemma D the big jobs of $T$ dominate $P$. So they dominate $P'$. By (5) their total size is less than $k/(k-1)$. By (ii) $T$ has weight at least 1. The column $P$ weighs at least as much as $P'$, because $w$ is nondecreasing. By (iii) this is more than 1. So all jobs together weigh more than $m$. But by (i) each of the $m$ bins of $y$ weighs at most 1. This is a contradiction. ∎

So $X \le 1 + D_0$ is proved if we find such a function for every possible pair $(d, P')$. One function can serve many pairs. This is what the certificates do.

## 5. The finite check for Theorems P and L

### The certificates

The folder [`peaks`](peaks) contains seven certificates and the program [`check_peaks.cpp`](peaks/check_peaks.cpp).

| file | $N$ | $E$ | $k$ | $d_{\min}$ | what it proves |
|---|---|---|---|---|---|
| `six_jobs.txt` | 240 | 40 | 6 | 0 | $X \le 280C/240 = 7C/6$ |
| `five_jobs.txt` | 360 | 65 | 5 | 0 | $X \le 425C/360 = 85C/72$ |
| `four_jobs.txt` | 360 | 72 | 4 | 0 | $X \le 432C/360 = 6C/5$ |
| `three_jobs.txt` | 240 | 54 | 3 | 0 | $X \le 294C/240 = 49C/40$ |
| `five_jobs_low_load.txt` | 360 | 60 | 5 | 14 | $X \le 7C/6$ if some load is at most $346C/360$ |
| `four_jobs_low_load.txt` | 360 | 60 | 4 | 18 | $X \le 7C/6$ if some load is at most $342C/360$ |
| `three_jobs_low_load.txt` | 240 | 50 | 3 | 11 | $X \le 290C/240 = 29C/24$ if some load is at most $229C/240$ |

**In this section the scale is $C = N$.** So the unit of size is $C/N$. The sizes are still arbitrary real numbers. Only the certificates use integers. In this scale $X = N + D$, the smallest load is $N - d$, and $E$ takes the place of $D_0$. The cap in (5) is $kN/(k-1)$, and (6) and (7) become

$$k(E + d) < N + E, \qquad p_1' + \dots + p_k' = N + E, \qquad E + d \le p_i' \le N . \tag{8}$$

A certificate is a text file of integers, separated by spaces and line ends:

* `N E k dmin`;
* the number of weights, and then for each weight the numbers `Q theta v[theta] v[theta+1] ... v[N]`;
* the number of boxes, and then for each box the numbers `d0 d1 l1 ... lk u1 ... uk w`, where `w` is the number of a weight. The weights are numbered from 0.

*Meaning of a weight.* It is the function that gives a big size $s$ the weight $v_c/Q$ with $c = \lfloor s \rfloor$, and gives weight 0 to all other sizes. Here a size $s$ is big if $s \ge \theta$. If $\theta = E$, it is big only if $s > \theta$. So the function is constant on the half-open *cells* $[c, c+1)$. If $\theta = E$, the first cell is the open interval $(E, E+1)$, because a job of size exactly $E$ weighs 0. The last cell contains only the size $N$, because no job is larger than $C = N$.

*Meaning of a box.* It says that the weight number `w` is used for all pairs $(d, P')$ with $d_0 \le d \le d_1$ and $l_i \le p_i' < u_i$ for $i = 1, \dots, k$.

### What the program checks

It uses only integers. For the parameters it checks $E \ge 1$, $d_{\min} \ge 0$ and $kE < N + E$.

For each weight:

* **(W1)** $Q > 0$, $\theta \ge E$ and $0 \le v_\theta \le v_{\theta+1} \le \dots \le v_N$.
* **(W2)** For all integers $c_1, \dots, c_n$ in $[\theta, N]$ with sum at most $N$, we have $v_{c_1} + \dots + v_{c_n} \le Q$. If $\theta = E$ and some $c_i = E$, this is required only for sums of at most $N - 1$.

For each box:

* **(B0)** $0 \le d_0 < d_1$, $\theta \le E + d_0$ for its weight, and $\theta \le l_i < u_i$ and $l_i \le N$ for all $i$.
* **(B2)** $v_{l_1} + \dots + v_{l_k} > Q$ for its weight.
* **(B3)** Let $T$ be any finite list of integers in $[\theta, N]$ (repetitions are allowed, and $T$ may be empty). Let the sum of $T$ be less than $kN/(k-1)$ and the sum of $v_c$ over $T$ be less than $Q$. Then there are a split of $T$ into $S$ and $S'$ and a split of $\lbrace 1, \dots, k \rbrace$ into nonempty parts $U$ and $U'$ with

$$\sum_{c \in S} (c+1) \le \text{Lo}(U) \qquad \text{and} \qquad \sum_{c \in S'} (c+1) \le \text{Lo}(U'), \qquad \text{where } \text{Lo}(U) = \max \Bigl( \sum_{i \in U} l_i,\ N + E - \sum_{i \notin U} u_i \Bigr) .$$

For all boxes together:

* **(B1)** Let $g \ge d_{\min}$ be an integer with $k(E+g) < N+E$. Let $f_1 \ge \dots \ge f_k$ be integers with $f_1 \le N$, $f_k \ge E + g$ and $N + E - k < f_1 + \dots + f_k \le N + E$. Then some box has $d_0 \le g$, $g + 1 \le d_1$ and $l_i \le f_i < u_i$ for all $i$. One case is left out: $g = 0$, $f_k = E$ and $f_1 + \dots + f_k = N+E$.

All these are finite checks. The program goes through all vectors in (B1) and all lists $T$ in (B3). For (W2) it computes the largest value for each sum step by step.

### Why this is enough

**Claim.** Suppose a certificate passes all checks. Let $C = N$, let a column $P$ of load $X$ have exactly $k$ jobs, and let some load be at most $N - d_{\min}$. Then $X \le N + E$.

*Proof.* Suppose $X = N + D$ with $D > E$. Then $X > C$, so section 4 applies with $E$ in place of $D_0$. The smallest load is $N - d$ with $d > 0$ and $d \ge d_{\min}$. Take $P'$ as in (8).

*Some box contains $(d, P')$.* Put $g = \lfloor d \rfloor$ and $f_i = \lfloor p_i' \rfloor$. As $d_{\min}$ is an integer, $g \ge d_{\min}$. By (8), $k(E+g) \le k(E+d) < N+E$. Also $N \ge f_1 \ge \dots \ge f_k \ge E + g$. The sum of the $f_i$ is at most $N + E$, and it is more than $N + E - k$. If it is equal to $N + E$, then every $p_i'$ is an integer and $f_k = p_k' \ge E + d > E$. So the case that is left out in (B1) does not occur. By (B1) some box has $d_0 \le g \le d < g+1 \le d_1$ and $l_i \le f_i < u_i$. The $u_i$ are integers, so $l_i \le p_i' < u_i$.

Now let $w$ be the function given by the weight of this box. By (B0) and (W1), $E \le \theta \le E + d_0 \le E + d$. So $\theta$ is allowed in Lemma W. We show that $w$ has all properties in Lemma W, which is a contradiction.

*Monotone:* this is (W1).

*(i)* Let $s_1, \dots, s_n$ be big sizes with sum at most $N$, and let $c_i = \lfloor s_i \rfloor$. The sum of the $c_i$ is at most $N$. If $\theta = E$ and some $c_i = E$, then $s_i > E = c_i$. So the sum of the $c_i$ is less than $N$, and it is at most $N - 1$. By (W2) the weight is at most 1.

*(ii)* Let $s_1, \dots, s_n$ be big sizes that are at most $N$, with sum less than $kN/(k-1)$ and total weight less than 1. We show that they do not dominate $P'$. Let $T$ be the list of the $c_i = \lfloor s_i \rfloor$. Its sum is less than $kN/(k-1)$. So (B3) gives splits $S, S'$ and $U, U'$. We have

$$\sum_{i \in U} p_i' \ge \sum_{i \in U} l_i \qquad \text{and} \qquad \sum_{i \in U} p_i' = N + E - \sum_{i \notin U} p_i' > N + E - \sum_{i \notin U} u_i ,$$

so the part $U$ of $P'$ has size at least $\text{Lo}(U)$. If $S$ is not empty, the sizes $s_i$ that belong to $S$ have a sum smaller than the sum of the numbers $c+1$ over $S$, so smaller than the part $U$. If $S$ is empty, its size 0 is also smaller than the part $U$. The same holds for $S'$ and $U'$. So both parts are too small, and the list does not dominate $P'$.

*(iii)* We have $p_i' \ge l_i \ge \theta$, and all $p_i'$ are big, because $p_i' \ge E + d > E$. By (W1) the weight of $P'$ is at least the sum of the $v_{l_i}/Q$. By (B2) this is more than 1. ∎

**Theorem P** for $k = 3, 4, 5, 6$ follows from the four certificates with $d_{\min} = 0$: if $X > C$, some load is below $C$, so the condition on the load holds. **Theorem L** follows from the other three. If $X = C$, there is nothing to prove. ∎

### Running the program

In the folder `peaks`:

```
g++ -O2 -std=c++17 -o check_peaks check_peaks.cpp && ./check_peaks *.txt
```

Any C++17 compiler will do, and no library is needed. (With MinGW on Windows it can be necessary to add `-static`.) For each file the program prints `ACCEPTED` and the statement that it proves. The last line should be `All certificates accepted.` This takes well under a minute.

## 6. Related work on the number of jobs

nikcron (GitHub) has Lean 4 code on the same question, independent of this note and submitted on 31 December 2026 ([pull request 423597](https://github.com/lefttosolve2/open-math-agents/pull/423597)). It is one step of their reduction ([pull request 422792](https://github.com/lefttosolve2/open-math-agents/pull/422792)). According to its text, the result is about a *minimal counterexample* to $7/6$, in the following sense.

* The reduction first turns any counterexample into a normalised one. All sizes are integers, the largest load of the least-squares schedule is exactly $7n$ for some integer $n$, and the second schedule has all loads below $6n$. (Their code writes $k$ for $n$. In this note $k$ is a number of jobs.) Jobs that share a machine in both schedules are merged into one job.
* Among the normalised counterexamples it takes one with the fewest machines, and among those one with the fewest jobs.
* The reduction shows that the busiest machine then has between 2 and 6 jobs. The step shows that it cannot have 4, 5 or 6 jobs.

This is a statement about minimal counterexamples. Theorems P and L are about every instance. For 4 and 5 jobs neither result contains the other: Theorem P gives only the bounds $6/5$ and $85/72$ there, but for every instance. nikcron's step excludes these cases completely, but only for a minimal counterexample. For 6 jobs Theorem P gives $7/6$ for every instance. nikcron's reduction and step together already show that a minimal counterexample to $7/6$ in the sense above has 2 or 3 jobs on its busiest machine. Theorem P is not needed for this.

Their files name the anonymous preprint of section 1 as a source for parts of the argument. We have not reviewed their code, and nothing in this note depends on it.

## 7. Integer sizes: proof of Theorem I

In this section all sizes are positive integers, and $C$ is not scaled to 1. The proof uses only that all jobs can be packed on the $m$ machines with loads at most $C$. The schedule $y$ is such a packing.

### 7.1 A finite list of machine types

Suppose $X > C$. The *type* of a column is the multiset of its job sizes. Its *copies* are the columns of this type. Fix a column $P$ of load $X$. If there are several, or if several types have load $X$, take any one of them. We also write $P$ for its type. We call it the *peak*.

**(a)** Some column $T_0$ has load $t \le C-1$, because the total size is at most $mC$ and one load is above $C$.

**(b)** If a column $T$ has load $L \ge C$, then each of its jobs is at least $L - C + 1$. Indeed $T \ne T_0$, and (1) for a job $a$ of $T$ and the empty set gives $t \ge L - a$, so $a \ge L - t \ge L - C + 1$.

**(c)** $X \le 2C - 2$. Indeed $P$ has at least two jobs, because no job is above $C$. By (b) each is at least $X - C + 1$. So $X \ge 2(X - C + 1)$.

For $C \le 2$ this gives $X \le 2C - 2 \le C$, against $X > C$. **So $X = C$ for $C = 1$ and $C = 2$.** From now on $C \ge 3$. Then $\lfloor (7C-3)/6 \rfloor \ge C$.

**(d)** Two types with loads $L > L'$ are *in conflict* if there are numbers $u$ and $v$ with $0 < u - v < L - L'$, where $u$ is the total size of some jobs of the first type and $v$ is the total size of some jobs of the second type. The empty sum 0 is allowed. Types with equal loads are never in conflict. By (1) two types that both occur in $x$ are not in conflict. For example, the empty machine is in conflict with $P$: take $v = 0$ and for $u$ one job of $P$.

So every type that occurs in $x$ is *admissible*: its load is at most $X$, its sizes are at most $C$, it satisfies (b), and it is not in conflict with $P$. For given $C$, $X$ and $P$ this is a finite list, and it does not depend on $m$.

To prove Theorem I we have to exclude the following values of $X$, each with every possible peak:

* for $3 \le C \le 23$: all $X$ from $\lfloor (7C-3)/6 \rfloor + 1$ to $2C - 2$;
* for $C = 24$: all $X$ from 29 to 46;
* for $C = 25$: all $X$ from 30 to 48;
* for $C = 26$: all $X$ from 31 to 50.

The possible peaks are all multisets of sizes between $X - C + 1$ and $C$ with sum $X$. These are 261 pairs $(C, X)$ and 1730 peaks in total.

### 7.2 The certificate format

There is one file `c_C_X.txt.gz` for each pair $(C, X)$. It is a text file compressed with gzip. It contains one block for each peak. A multiset of sizes is written as a list with commas, for example `4,3,1`. The empty machine is written `0`. A block consists of these lines.

* `P C X 0 peak`. The third number is always 0 and has no meaning.
* `c type type type ...`. This is a list of types. They are numbered $0, 1, 2, \dots$ in this order. All later lines use these numbers. The list must contain the peak and all admissible types. It may contain more types.
* Any number of lines `n i j ... | machine machine ...`. The numbers $i, j, \dots$ are different types. The machines after the bar are a better schedule for one copy of each of these types: the same jobs, the same number of machines, a smaller sum of squares.
* `t tree`. This is a case tree, written as one string.

The tree is written from the root, each node before its subtrees. There are two kinds of inner nodes and three kinds of leaves.

* `Bi;` is followed by two subtrees. In the first one, type $i$ occurs in $x$ ("used"). In the second one it does not occur ("excluded").
* `Ai;` is allowed only if type $i$ is used, is not the peak, and has no upper bound on its number of copies yet. Let $q$ be the number of copies known so far. It is 1 if nothing else is known. The node is followed by two subtrees. In the first one, $x$ has at least $q + 1$ copies of type $i$. In the second one it has at most $q$ copies, and $q$ is now the *cap* of type $i$. In the first subtree the same type may be used in a node `A` again.
* `C` is a leaf. It has no semicolon. The next node follows directly.
* `Mi,j,... | machine machine ...;` is a leaf. It is a better schedule as in a line `n`, but the types $i, j, \dots$ may be repeated.
* `Uw1,w2,...,wC,;` is a leaf. The $C$ numbers are weights for the sizes $1, \dots, C$, printed as decimals with 10 significant digits. They can be negative, and exponents such as `1e-17` occur.

*Example.* The file for $C = 3$ and $X = 4$ is

```
P 3 4 0 2,2
c 2 3 2,1 1,1,1 2,2
n 0 3 4 | 1,2 2,1 2,1
t B3;U0.3333333333,0.6666666667,1,;U0,1,1,;
```

The types are numbered 0 to 4, and type 4 is the peak. The line `n` says that three machines with the jobs `2`, `1,1,1` and `2,2` can be replaced by three machines with the jobs `2,1` each. If the type `1,1,1` is used, then the type `2` is excluded by this line, and the weights $1/3, 2/3, 1$ finish the case. If the type `1,1,1` is excluded, the weights $0, 1, 1$ finish it.

### 7.3 What the program checks, and why this is enough

The program [`check.py`](integer-sizes/check.py) makes its own list of all peaks and of all admissible types. It rejects a file if a peak has no block or an admissible type is missing in the line `c`. It checks every line `n` and every leaf `M`: the same jobs, the same number of machines, a smaller sum of squares.

**Following the tree.** At each node the program knows a set of used types and a set of excluded types. At the root only the peak is used. The sets grow in the nodes `B` as described. Whenever a type becomes used, two rules are applied.

* All types in conflict with it are excluded. This is correct by (d).
* Look at each line `n` that contains the new type. All types of one line cannot occur together in $x$, because then $x$ could be improved. So if all of them are used, there is a contradiction. If all but one are used, the last one is excluded.

If a type is both used and excluded, there is also a contradiction. A contradiction stays valid in the whole subtree below. In a leaf we may use that every type excluded by a node `B` or by one of these rules does not occur in $x$.

**The leaves.**

* `C`: the program checks that a contradiction has been found.
* `M`: the program checks that all types in the leaf are used, and that each occurs at most as often as the number of copies known. For the peak this number is always 1. Then $x$ contains all these machines and could be improved. This is a contradiction.
* `U`: if a contradiction has already been found, nothing is left to check. Otherwise the program finds integers $v_1, \dots, v_C$ and $Q > 0$, as explained below. For a multiset $T$ of sizes let $v(T)$ be the sum of $v_a$ over its jobs $a$. The program checks:
  * (i) $v(T) \le Q$ for every multiset $T$ of sizes with load at most $C$. (It computes the largest value for each load step by step.)
  * (ii) $v(T) \ge Q$ for every type $T$ of the list except the peak, the excluded types and the types with a cap.
  * (iii) $v(P) - Q > \sum_T \text{cap}(T) \cdot \max(0,\ Q - v(T))$, where the sum is over the types with a cap that are not excluded.

**A leaf `U` that passes is contradictory.** By (i) every bin of $y$ has value at most $Q$. So all jobs together have value at most $mQ$. Now add $v(T) - Q$ over all $m$ columns $T$ of $x$. The peak type occurs $n \ge 1$ times and contributes $n(v(P) - Q)$. By (iii) this is at least $v(P) - Q > 0$. A type with a cap occurs at most $\text{cap}(T)$ times. It contributes at least $-\text{cap}(T) \cdot \max(0, Q - v(T))$. By (ii) every other type that occurs contributes at least 0. This includes other types of load $X$. So by (iii) the sum is positive, and all jobs together have value more than $mQ$. This is a contradiction. The values $v_a$ may be negative, because the argument never uses their sign.

**From decimals to exact integers.** The printed weights are rounded, so they are only hints. The program replaces each of them by the nearest fraction with denominator at most 60. It brings the $C$ fractions to a common denominator $Q$, and $v_1, \dots, v_C$ are the numerators. Then it tests (i), (ii) and (iii) with integers. If this fails, it tries again with denominators up to 1000, 20000 and $10^6$. The leaf is accepted if one of these four versions passes. The argument above uses only the integers that passed, so rounding cannot lead to a false acceptance.

**Conclusion.** The two cases at each inner node cover all possibilities. So if all leaves are contradictory, no least-squares schedule has largest load $X$ and a column of type $P$. If this holds for all peaks of a pair $(C, X)$, then $X$ is impossible for this $C$, for every $m$. All 261 files are accepted. This proves Theorem I. ∎

### 7.4 Running the program

In the folder [`integer-sizes`](integer-sizes):

```
python -I check.py
```

It needs only the standard library of Python 3. We ran it with Python 3.9. It uses all processors. The option `-j 4` limits it to 4 processes, and `python -I check.py 20 21` checks only $C = 20$ and $C = 21$. For each $C$ it prints the values of $X$ that were verified. With 8 to 10 processes on a desktop computer the files in the folder took less than a minute, and all 261 files took a few minutes.

The folder `integer-sizes/certificates` contains 252 of the 261 files. The other nine, all with $C$ between 23 and 26, are about 70 MB together. They are listed with their SHA-256 sums in [`integer-sizes/RELEASE_FILES.txt`](integer-sizes/RELEASE_FILES.txt) and are attached to [release v1.1](https://github.com/snaildev99/least-squares-schedules/releases/tag/v1.1). Put them into the same folder to check the complete theorem. Without them the program verifies all $C \le 22$ completely, and for $C = 23, \dots, 26$ it says which values of $X$ have no file.

## 8. What a bound for all integers would give

This section is a remark. Nothing else depends on it. It explains the warning in section 1.

**Proposition R.** Let $\alpha \ge 1$. Suppose that $X \le \alpha C$ holds for every least-squares schedule of every instance with positive integer sizes, for all $m$ and *all* integers $C$. Then it holds for every instance with positive real sizes.

The assumption is needed for all $C$. Theorem I gives it for $\alpha = 7/6$ only when $C \le 26$. So Theorem I and Proposition R together prove nothing about general real sizes.

*Proof.* Suppose real sizes $a_1, \dots, a_n > 0$ on $m$ machines have a least-squares schedule with makespan more than $\alpha C$, where $C$ is the best makespan for these sizes. Let $O$ be the set of all least-squares schedules for these sizes. It is finite. For $s$ in $O$ sort the $m$ loads in decreasing order. Let $x$ be a schedule in $O$ whose sorted list is lexicographically largest. Its first entry is the largest makespan in $O$. So the makespan $X$ of $x$ is more than $\alpha C$.

*A power sum.* For $s$ in $O$ let $L_s(i)$ be the load of the machine of job $i$ in $s$. For an integer $q \ge 1$ let $M(s)$ be the sum of the $(q+2)$-th powers of the loads of $s$. Then

$$M(s) = \sum_i a_i L_s(i)^{q+1} .$$

We claim that $M(x) \ge M(s)$ for all $s$ in $O$ if $q$ is large enough. If the sorted lists of $x$ and $s$ are equal, then $M(x) = M(s)$. Otherwise look at the first place where they differ. There $x$ has an entry $A$ and $s$ has an entry $B < A$. The entries before are equal, and the entries of $s$ from this place on are at most $B$. There are at most $m$ of them. So $M(x) - M(s) \ge A^{q+2} - mB^{q+2}$, and this is positive for large $q$. As $O$ is finite, one $q$ works for all $s$. We fix it.

*A perturbation.* For $t > 0$ put $a_i(t) = a_i (1 - t L_x(i)^q)$. We only use $t$ so small that all these sizes are positive. Let $c_s(t)$ be the sum of squared loads of a schedule $s$ with the sizes $a_i(t)$. Its derivative at $t = 0$ is

$$c_s'(0) = -2 \sum_i a_i L_x(i)^q L_s(i) .$$

By Hölder's inequality with the weights $a_i$ and the exponents $(q+1)/q$ and $q+1$,

$$\sum_i a_i L_x(i)^q L_s(i) \le M(x)^{q/(q+1)} M(s)^{1/(q+1)} \le M(x) .$$

For $s = x$ the left side is $M(x)$. For $s$ in $O$ equality holds in both places only if $L_s(i) = L_x(i)$ for all $i$. So if $s$ is in $O$ and $L_s \ne L_x$, then $c_s(0) = c_x(0)$ and $c_s'(0) > c_x'(0)$, and hence $c_s(t) > c_x(t)$ for all small $t > 0$. If $s$ is not in $O$, then $c_s(0) > c_x(0)$, and $c_s(t) > c_x(t)$ for all small $t$ by continuity. There are finitely many schedules. So for all small $t > 0$, every least-squares schedule $s$ for the sizes $a_i(t)$ is in $O$ and has $L_s(i) = L_x(i)$ for all $i$.

*All these schedules have the same loads.* Let $s$ be such a schedule. On a machine that had load $L$ in $s$, every job is multiplied by the same factor $1 - tL^q$. So its new load is $L(1 - tL^q)$. For $L > 0$, the number of machines of $s$ that had load $L$ is the total size of the jobs with $L_s(i) = L$, divided by $L$. This number is the same for $x$. So all least-squares schedules for the sizes $a_i(t)$ have the same loads up to order, and in particular the same makespan $X(t)$. As $t$ tends to 0, $X(t)$ tends to $X$, and the best makespan for the sizes $a_i(t)$ tends to $C$, because it is a minimum of finitely many continuous functions. So we can fix a small $t > 0$ for which $X(t)$ is more than $\alpha$ times the best makespan for the sizes $a_i(t)$.

*Rational sizes.* Now replace the sizes $a_i(t)$ by rational sizes close to them. If they are close enough, every least-squares schedule for the rational sizes is also a least-squares schedule for the sizes $a_i(t)$, because there are finitely many schedules and the others cost more by a fixed amount. So its makespan is close to $X(t)$. The best makespan is also close to the one before. So the rational sizes violate the bound $\alpha$. Multiply them by a common denominator. This gives positive integer sizes that violate the bound, a contradiction. ∎

## 9. What was checked, and how

**The certificates.** The programs in this folder accept all certificates: the seven files of section 5 and all 261 files of section 7. Each group was also accepted by two separately written programs, one of them by an AI referee. (For the seven files these programs read the same numbers in an earlier file format.)

**Damaged certificates.** We changed single numbers in the certificates or removed parts of them. The programs reject most of the changed files, for example every file in which a machine type or a peak was missing. Some changes are harmless, for example a digit of a rounded weight or a line `n` that is not needed, and such files are accepted.

**The written proofs.** AI referees re-derived the arguments line by line from the working notes on which this text is based. No human expert has checked them. Nothing here is proved in Lean.

**Tests on instances.** We searched for violations of Lemma D and of Theorems P and L on random instances: about 112,000 small ones with at most 5 machines, solved exactly, and 169 larger ones with up to 30 machines, solved with an integer programming solver. (For most of the larger ones the optimality was also confirmed by an exact lower bound.) No violation was found. These tests are weak. The largest ratio $X/C$ among them, for a busiest machine with at least three jobs, was only 1.05. So they do not come near the bounds, and they are no evidence that the bounds are sharp. The proofs rest on the arguments and the certificates, not on these tests.

*A warning for anyone who repeats such tests:* the function `milp` in SciPy 1.11.3 sometimes returned infeasible points as optimal when the objective was zero. Every packing should be checked separately. An example with the jobs 6, 6, 6, 8, 8 on two machines with loads at most 17:

```
import numpy as np
from scipy.optimize import milp, LinearConstraint
A = [[0, 0, 0, 1, 1, 2], [0, 1, 2, 0, 1, 0], [1, 1, 1, 1, 1, 1]]
b = [3, 2, 2]
r = milp(np.zeros(6), constraints=LinearConstraint(A, b, b), integrality=np.ones(6))
print(r.status, r.x, A @ r.x)
```

The columns of `A` are the possible machines: the number of jobs 6, the number of jobs 8, and a 1 that counts the machine. No solution exists, because the total size is 34 and a load of 17 is impossible with even sizes. For us it printed status 0 (optimal) and `A @ r.x` $= (4, 2, 3)$ instead of $(3, 2, 2)$.

## 10. Credits

* Akaki Mamageishvili and Paolo Penna proved the upper bound $4/3$ for every $m$ and found the family with ratio tending to $7/6$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). It is not used here.
* nikcron has Lean 4 code, independent of this note, about the number of jobs on the busiest machine of a minimal counterexample ([pull request 422792](https://github.com/lefttosolve2/open-math-agents/pull/422792), [pull request 423597](https://github.com/lefttosolve2/open-math-agents/pull/423597)). See section 6. It is not used here.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) shows that rearrangements of a bounded number of machines cannot give $7/6$ in general. The proofs of Theorems P and L compare $x$ only with schedules that differ from it on at most three machines.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
