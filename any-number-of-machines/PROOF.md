# Least-squares schedules on any number of machines: partial results

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. One of the theorems (Theorem 1) is also formally proved in Lean 4.

**The general question is still open.** This note proves the conjectured bound 7/6 for some classes of instances, for every number of machines. It does not prove it for all instances, and it gives no new bound for all instances.

## 1. The question

Put finitely many jobs on $m$ identical machines. The load of a machine is the total size of its jobs, and the makespan is the largest load. A *least-squares schedule* is a schedule whose sum of squared loads is as small as possible. A *best schedule* is one whose makespan is as small as possible. A least-squares schedule can have a larger makespan than a best schedule. How much larger, in the worst case over all $m$ and all jobs?

Akaki Mamageishvili and Paolo Penna studied this ratio as the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. They found a family of examples whose ratio tends to $7/6$, and they proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). One of the authors later asked for the exact value on MathOverflow and expects it to be $7/6$ ([MathOverflow 249345](https://mathoverflow.net/questions/249345)). We call this the conjecture: $7/6$ is an upper bound for every $m$.

**What is proved here, for every $m$:**

* The bound $7/6$ holds if every job is at least $3/10$ of the best makespan. A weaker bound holds if every job is at least $c_0$ times the best makespan for some $c_0 > 1/4$ (Theorem A).
* A special case of the first point has a much shorter proof, which is also checked in Lean: a smallest job of the instance lies on the busiest machine and has size between $3/10$ and $1/3$ of the best makespan (Theorem 1).
* A bound of at most $29/24$ holds if no job has its size strictly between $\mu$ and $t$ times the best makespan, where $\mu$ is close enough to 0 and $t$ close enough to $1/3$ (Theorem Q gives the exact condition). For example, the bound is $1.2064$ for $\mu = 1/100$ and $t = 3/10$.
* Two natural shortcuts to the conjecture are false. We give exact counterexamples (section 8).

**What is not proved here:**

* The bound $7/6$ for all instances. A counterexample would need a job smaller than $3/10$ of the best makespan, but we do not exclude such a counterexample.
* Any bound below $29/24$ for all instances. An anonymous, computer-assisted preprint that is not peer reviewed ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)) gives $29/24$ for all $m$. We do not use it.

**Why a full proof must move many machines at once.** For every $r \ge 2$, Anders Houlberg constructed schedules in which every $r$ machines are already scheduled optimally among themselves, with ratio arbitrarily close to $(7r-6)/(6r-6) = 7/6 + 1/(6(r-1))$ ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)). This number is larger than $7/6$. So no argument that only rearranges a bounded number of machines can prove $7/6$ in general. The proofs below use rearrangements with no bound on the number of machines.

## 2. Definitions and results

### Definitions

All job sizes are positive real numbers. We write a job and its size with the same letter. For a set $S$ of jobs, $|S|$ is the number of jobs in $S$ and $\ell(S)$ is their total size.

* $m$ is the number of machines, and $C$ is the best makespan.
* $x$ is a least-squares schedule. If there are several, $x$ is any one of them.
* $X$ is the makespan of $x$.

We always have $X \ge C$. All statements are unchanged if all sizes are multiplied by the same number, so in the proofs we assume $C = 1$. The *cost* of a schedule is then the sum of $(1 - \text{load})^2$ over all $m$ machines. The total size of the jobs is fixed, so the cost and the sum of squared loads differ by a constant. The least-squares schedules are exactly the schedules of least cost.

For a set $A$ of jobs, $G(A)$ is the least cost of a schedule of $A$ on the $m$ machines. The set $A$ is *packable* if it has a schedule with all loads at most 1. For a job $s$ of $A$, put

$$\Gamma(s) = G(A) - G(A \setminus \lbrace s \rbrace).$$

Both terms use the same $m$ and the same unit $C = 1$. We call $\Gamma(s)$ the *gap* of $s$.

We use the function

$$\Lambda(c) = 5c - 3 + \frac{1}{2c} = \frac{c}{2} + \frac{(1-3c)^2}{2c} .$$

It is convex for $c > 0$. Its values at $3/10$ and at $1/3$ are both $1/6$, and its value at $4/15$ is $5/24$.

The letters $a, b, f, g, u, v, w$ stand for jobs or numbers, and $i, j$ for counts and indices. They are introduced where they are used. Every other symbol keeps one meaning within a section, except where it is explicitly introduced again. In particular, $p$ is introduced anew in each section that uses it.

### A. Instances without small jobs

**Theorem A.** Let $1/4 < c_0 \le 3/10$. If every job has size at least $c_0 C$, then for every $m$

$$X \le (1 + \Lambda(c_0))\ C = \left(5c_0 - 2 + \frac{1}{2c_0}\right) C .$$

**Corollaries.**

* If every job is at least $3C/10$, then $X \le 7C/6$.
* If every job is at least $4C/15$, then $X \le 29C/24$.
* If $X > 7C/6$, then some job is smaller than $3C/10$.

As $c_0$ tends to $1/4$ the bound tends to $5/4$. It is below $29/24$ only for $c_0 > 4/15$.

**The bound 7/6 is sharp in this class.** The following family is due to Mamageishvili and Penna. Let $k \ge 3$ be odd and $m = k+1$. The jobs are three jobs of size $k$, two jobs of each size $k+1, k+2, \dots, 2k-1$, and one job of size $(5k-1)/2$.

* A best schedule: the three jobs $k$ together, the pairs $\lbrace a, 3k-a \rbrace$ for $a = k+1, \dots, 2k-1$, and the job $(5k-1)/2$ alone. The makespan is $C = 3k$.
* A least-squares schedule: the job $(5k-1)/2$ with one job $k$, and the pairs $\lbrace a, 3k-1-a \rbrace$ for $a = k, \dots, 2k-1$. The makespan is $X = (7k-1)/2$.

Every job is at least $C/3$, and $X/C = (7k-1)/(6k)$ tends to $7/6$. For $k=3$ the jobs are 7, 5, 5, 4, 4, 3, 3, 3 on four machines, and the ratio is $10/9$.

*Check.* The total size is $3k^2 + (5k-1)/2$. If the job $(5k-1)/2$ shares its machine, the load there is at least $(7k-1)/2 > 3k$. If it is alone, the other $k$ machines have average load $3k$. So $C = 3k$. Now measure cost by the sum of $(3k - \text{load})^2$. If the big job is alone, the cost is at least $((k+1)/2)^2$. Otherwise its load is $3k + g$ with $g \ge (k-1)/2$. The numbers $3k - \text{load}$ add up to $(k+1)/2$ over all machines, so over the other $k$ machines they add up to $(k+1)/2 + g \ge k$. By Cauchy-Schwarz the cost is at least $g^2 + k^2/k \ge ((k-1)/2)^2 + k = ((k+1)/2)^2$. The second schedule has exactly this cost, so it is a least-squares schedule.

### B. A smallest job on the busiest machine

**Lemma K.** Let $A$ be a packable set of jobs (loads at most 1 on $m$ machines). Let $p$ be a smallest job of $A$, with $1/4 < p \le 1/3$. Let $z$ be any schedule of $A \setminus \lbrace p \rbrace$ on the $m$ machines. Then

$$G(A) \le \text{cost}(z) + (1-3p)^2 .$$

**Theorem 1.** Suppose that a machine of load $X$ in $x$ contains a job $p$ that is a smallest job of the whole instance, and $C/4 < p \le C/3$. Then $X \le (1 + \Lambda(p/C))\ C$. In particular $X \le 7C/6$ if $3C/10 \le p \le C/3$, and $X \le 29C/24$ if $4C/15 \le p \le C/3$.

For $p \le 3C/10$ this bound also follows from Theorem A, and so does the bound $7C/6$ for $p \ge 3C/10$. For $3C/10 < p < C/3$ the bound of Theorem 1 is slightly smaller than $7C/6$. We state Theorem 1 mainly because its proof is much shorter and is formally checked: Lemma K, Theorem 1 and both special cases are proved in Lean 4 in [`lean/LemmaK.lean`](lean/LemmaK.lean). See section 9.

### C. Instances with a gap in the job sizes

**Theorem 2 (conditional).** Let $C = 1$ and $1/6 \le D_0 < 1/3$. Put

$$F(s) = s(2D_0 - s) \quad \text{for } s \le 1/3, \qquad F(s) = s(2D_0 - s) + 2(s - D_0)(3s - 1) \quad \text{for } s > 1/3 .$$

If $\Gamma(s) < F(s)$ for every job $s$ of the instance with $D_0 < s \le (1-D_0)/2$, then $X \le 1 + D_0$. Here $\Gamma(s) = G(A) - G(A \setminus \lbrace s \rbrace)$, where $A$ is the set of all jobs of the instance.

**Lemma G.** Let $1/4 < t \le 1/3$ and $0 \le \mu < t$, and put $\kappa = 4t-1$. Let $A$ be a packable set of jobs in which every job is at most $\mu$ or at least $t$. Then for every job $s \ge t$ of $A$

$$\Gamma(s) \le (s-\kappa)^2 + \max(s, 6t-1)\ \mu + 7\mu^2 .$$

**Theorem Q (size gap).** Let $0 \le \mu < t \le 1/3$ and

$$\Psi = 16\left(\tfrac{1}{3} - t\right)^2 + (6t-1)\mu + 7\mu^2 .$$

If $\Psi \le 1/36$ and no job has its size in the open interval $(\mu C, tC)$, then for every $m$

$$X \le \left(\tfrac{7}{6} + \tfrac{3}{2} \Psi\right) C \le \tfrac{29}{24}\ C .$$

The interval is open, so jobs of size exactly $\mu C$ or $tC$ are allowed. There is no restriction on the number of small jobs.

**Examples** (decimals are rounded up).

* No job strictly between $C/100$ and $3C/10$: here $\Psi = 0.0264777\dots$ and $X \le 1.2064\ C$.
* No job strictly between $C/50$ and $C/3$: here $\Psi = 0.0228$ and $X \le 1.2009\ C$.

For comparison, $29/24 = 1.20833\dots$. If there are no jobs below $tC$ at all, Theorem A gives a bound that is at least as good.

### D. Two shortcuts that fail

**Shortcut 1: "removing a job never lowers the least cost", that is, $G(A) \le G(A \setminus \lbrace p \rbrace)$ for packable $A$.** This would be very useful. If $p$ lies on a machine of load $X = 1+D$ in $x$, then taking $p$ away changes the cost by $(D-p)^2 - D^2$. Shortcut 1 would make this change nonnegative, so $X \le 1 + p/2$, and $X \le 7/6$ whenever $p \le 1/3$.

**Shortcut 2: the bound $X \le C + p/2$ holds for every job $p$ on a machine of load $X$.** This is weaker than Shortcut 1 and would have the same use.

Both are false. Section 8 gives exact counterexamples with $m = 23$, $24$ and $42$ for Shortcut 1 and with $m = 20$ for Shortcut 2. None of them is a counterexample to $7/6$.

## 3. Facts used in all proofs

From now on $C = 1$. We fix a schedule $y$ of all jobs with all loads at most 1, and we call its machines *bins*. The machines of the least-squares schedule $x$ are called *columns*. We identify a bin or a column with the set of its jobs. Write $X = 1 + D$. If $D = 0$ there is nothing to prove, so $D > 0$ whenever we argue by contradiction.

**(1) Exchange.** Let $T$ and $T'$ be two different columns of $x$, let $S \subseteq T$ and $S' \subseteq T'$, and let $\ell(S) > \ell(S')$. The sets may be empty. Then

$$\ell(T') - \ell(S') \ge \ell(T) - \ell(S) .$$

In words: what is left of $T'$ is at least what is left of $T$.

*Proof.* Exchange $S$ and $S'$. This moves the net size $g = \ell(S) - \ell(S') > 0$ from $T$ to $T'$. The sum of squared loads changes by $2g(\ell(T') - \ell(T) + g)$. By optimality this is not negative. ∎

The case $S' = \emptyset$ and $S = \lbrace u \rbrace$ says: if $u$ is a job of $T$, then every other column has load at least $\ell(T) - u$.

**(2) What is left is below 1.** If $X > 1$, then $\ell(T) - u < 1$ for every column $T$ and every job $u$ of $T$. Also, no column is empty.

*Proof.* The total size is at most $m$, because of $y$. One column has load above 1, so another column has load below 1. If this column is $T$, the claim is clear. Otherwise use (1). If some column were empty, (1) would give $\ell(T) - u \le 0$ for every job $u$ of every other column $T$. Then every column would have at most one job, and $X \le 1$, because every single job fits into a bin. ∎

**(3) Three loads.** Suppose three loads are replaced by three loads with the same sum, and the three new loads all lie strictly between the smallest and the largest old load. Then the sum of squares becomes smaller.

*Proof.* Let $a_1 \le a_2 \le a_3$ be the old and $b_1 \le b_2 \le b_3$ the new loads. Put $u = b_1 - a_1 > 0$ and $v = a_3 - b_3 > 0$. Then $a_2 - b_2 = u - v$. The old sum of squares minus the new one is

$$-u(a_1+b_1) + (u-v)(a_2+b_2) + v(a_3+b_3) = u(a_2 - a_1 + b_2 - b_1) + v(a_3 - a_2 + b_3 - b_2) \ge 0 .$$

If this were 0, then $a_1 = a_2 = a_3$, and no number would lie strictly between the smallest and the largest old load. ∎

The number of machines and the total size never change in a rearrangement of a fixed set of jobs. So we may always compare costs instead of sums of squares.

## 4. Proof of Theorem A

Let $1/4 < c_0 \le 3/10$ and let every job have size at least $c_0$. Suppose $D > \Lambda(c_0)$. We derive a contradiction.

We have $\Lambda(c_0) - (1 - 3c_0) = (4c_0-1)^2/(2c_0) > 0$. The derivative $5 - 1/(2c^2)$ of $\Lambda$ is negative for $c \le 3/10$, so $\Lambda(c_0) \ge \Lambda(3/10) = 1/6$. Hence

$$D > 1 - 3c_0 \qquad \text{and} \qquad D > 1/6 .$$

Put $\theta = 1 - 2c_0$. Then $2/5 \le \theta < 1/2$. In sections 4.1 to 4.6 a job is *small* if its size is at most $\theta$ and *large* otherwise. In section 4.7 this threshold is changed once, and we say so there.

As $4c_0 > 1$, a bin has at most three jobs. A bin with exactly three jobs is called a *3-bin*. Every job of a 3-bin is at most $1 - 2c_0 = \theta$, so it is small.

### 4.1 Reduction to columns with at least two jobs

Let $B$ be the set of jobs larger than $1 - c_0$. Such a job is alone in its bin.

**A column has at most four jobs, and a column with a job of $B$ has at most two jobs.** If a column had at least five jobs, removing one would leave at least $4c_0 > 1$, against (2). If a column had a job of $B$ and at least two more jobs, removing one of the others would leave more than $(1-c_0) + c_0 = 1$, against (2).

**No column contains two jobs of $B$.** Suppose that exactly $i \ge 1$ columns contain two jobs of $B$. Let $\lbrace f, g \rbrace$ be one of them, with $f \ge g$. By (1) for the job $g$, every other column has load at least $f$. So a one-job column consists of a job of $B$. Suppose a column $\lbrace a, b \rbrace$ has no job of $B$. Then $f > a$, and (1) for $f$ and $a$ gives $b \ge g > 1 - c_0$, so $b$ is in $B$, a contradiction. No column is empty by (2). So every column without a job of $B$ has at least three jobs. There are $m - |B| + i$ such columns, and they contain at least $3(m - |B| + i)$ jobs, none of them in $B$. But in $y$ the jobs outside $B$ lie in $m - |B|$ bins with at most three jobs each. This is a contradiction.

So exactly $|B|$ columns contain a job of $B$. Each contains one job of $B$ and at most one other job, which we call a *partner*. We fix the following notation.

* $U$ is the set of all partners. No partner is in $B$.
* $m' = m - |B|$ is the number of the other columns, and $J'$ is the set of the jobs in these columns.
* $J = J' \cup U$. This is the set of all jobs outside $B$. The schedule $y$ packs $J$ into the $m'$ bins that contain no job of $B$.
* $y_3$ is the number of 3-bins. They are all among these $m'$ bins.
* $N$ is the number of columns of $J'$ with three or four jobs, and $n_4$ is the number of those with four jobs.
* $M$ is the number of columns of $J'$ with exactly two jobs. We call them *pair columns*.

A *column of* $J'$ always means one of the $m'$ columns. If $m' = 0$, then $J$ is empty, there are no partners, and every column has one job, so $X \le 1$. Hence $m' \ge 1$. The $m'$ columns form a least-squares schedule of $J'$ on $m'$ machines, because a better schedule of $J'$ would improve $x$.

**The pair columns are nested.** Let $r_1 \ge r_2 \ge \dots \ge r_{2M}$ be the jobs of the pair columns. We claim that, after renaming jobs of equal size, the pair columns are

$$\lbrace r_i, r_{2M+1-i} \rbrace, \qquad i = 1, \dots, M .$$

*Proof.* Let $\lbrace a, b \rbrace$ and $\lbrace f, g \rbrace$ be two pair columns. It is impossible that $a > f$ and $b > g$. Otherwise we replace them by $\lbrace a, g \rbrace$ and $\lbrace f, b \rbrace$, and the sum of squares changes by $-2(a-f)(b-g) < 0$. Now let $b$ be the job that shares a column with $r_1$. If $b$ has the same size as $r_{2M}$, we rename and the first pair is as claimed. Otherwise $b > r_{2M}$, and $r_{2M}$ lies in another column $\lbrace f, r_{2M} \rbrace$. Then $r_1 > f$ is impossible, so $r_1$ and $f$ have equal size, and we rename these two. Remove the first pair and repeat. ∎

Renaming jobs of equal size changes no load, and $x$ stays a least-squares schedule. We call $\lbrace r_i, r_{2M+1-i} \rbrace$ the pair column $i$, and we put $\delta_i = 1 - r_i - r_{2M+1-i}$. This number may be negative.

More generally, the *nested pairing* of an even number of jobs pairs the largest with the smallest, the second largest with the second smallest, and so on.

### 4.2 Counting

**Lemma 1 (two sizes).** Let $1/4 < c \le 1/3$. Let a set $A$ of jobs, all of size at least $c$, be packed into bins with loads at most 1. Let $\omega$ be the number of these bins that have at most two jobs. Let $a \ge b$ be two sizes with $b > 1 - 2c$ and $a + b > 1$. Then the number of jobs of $A$ of size at least $a$, plus the number of jobs of $A$ of size at least $b$, is at most $2\omega$.

*Proof.* If a bin has at least three jobs, each of them is at most $1-2c$. So all jobs counted here lie in the $\omega$ bins with at most two jobs. A bin with a job of size at least $a$ has no other job of size at least $b$, because $a + b > 1$. Let $i$ be the number of jobs of size at least $a$. They lie in $i$ different bins, and each of these bins has one job of size at least $b$. The other $\omega - i$ of these bins have at most two such jobs each. So the number of jobs of size at least $b$ is at most $i + 2(\omega - i)$. Add $i$. ∎

The numbers $a$ and $b$ need not be sizes of jobs.

**Consequences.** Let $\sigma$ be the number of small jobs in the pair columns. Suppose that *every column with only one job consists of a job of $B$*. Then $m' = M + N$, and the following hold.

$$y_3 \ge N + n_4 + |U| \tag{4}$$

$$\sigma \ge 3y_3 - 3N - n_4 - |U| \ge 2n_4 + 2|U| \tag{5}$$

**(6)** If both jobs of a pair column are large, its load is at most 1.

*Proof of (4).* The set $J$ has $2M + 3N + n_4 + |U| = 2m' + N + n_4 + |U|$ jobs. The $m'$ bins hold at most $2m' + y_3$ jobs.

*Proof of (5).* The 3-bins contain $3y_3$ small jobs of $J$. The columns of $J'$ with three or four jobs contain at most $3N + n_4$ small jobs, and $U$ contains at most $|U|$. The second inequality follows from (4).

*Proof of (6).* Suppose $r_i$ and $r_{2M+1-i}$ are large with sum above 1. Lemma 1 for $J$, with $c = c_0$, $\omega = m' - y_3$, $a = r_i$ and $b = r_{2M+1-i}$, gives $i + (2M+1-i) \le 2(m' - y_3)$. By (4) the right side is at most $2(m' - N) = 2M$. This is a contradiction. ∎

**The next two lemmas** are used with two different thresholds. Let $1/4 < c \le 1/3$. We assume:

* the columns of $J'$ are $M$ pair columns and $N$ columns with at least three jobs;
* $J^+$ is a set of jobs that contains $J'$, all its jobs have size at least $c$, and it is packed into $m'$ bins with loads at most 1, at least $N+1$ of which have exactly three jobs;
* at least two jobs of the pair columns have size at most $1-2c$. Let $\sigma$ be the number of these jobs.

**Lemma 2 (shifted pairs).** Under these assumptions let $\sigma \le M$. For $\sigma - 1 \le i \le M-1$ put $\delta_i' = 1 - r_i - r_{2M-1-i}$. Then $0 \le \delta_i' \le \delta_i$, and also $\delta_i' \le \delta_{i+1}$.

*Proof.* The jobs of size at most $1-2c$ in the pair columns are the last $\sigma$ in the order $r_1, \dots, r_{2M}$. We have $i < 2M-1-i \le 2M - \sigma$. So $r_i$ and $r_{2M-1-i}$ are both larger than $1-2c$. If their sum were above 1, Lemma 1 for $J^+$ would give $i + (2M-1-i) \le 2(m' - N - 1) = 2M - 2$, which is false. (Here $J^+$ has $\omega \le m' - N - 1$.) So $\delta_i' \ge 0$. Further

$$\delta_i - \delta_i' = r_{2M-1-i} - r_{2M+1-i} \ge 0, \qquad \delta_{i+1} - \delta_i' = (r_i - r_{i+1}) + (r_{2M-1-i} - r_{2M-i}) \ge 0 .$$

This proves the lemma. ∎

**Lemma 3 (making room).** Under the same assumptions let $\sigma \le M$. Let $e_1 \ge e_2$ be the two largest jobs of size at most $1-2c$ in the pair columns. Then the other $2M-2$ jobs of the pair columns can be put on $M-1$ machines, two on each, with cost at most the cost of the $M$ pair columns.

*Proof.* We have $e_1 = r_{2M-\sigma+1}$ and $e_2 = r_{2M-\sigma+2}$. Keep the pair columns $1, \dots, \sigma-2$. They use the indices $1, \dots, \sigma-2$ and $2M-\sigma+3, \dots, 2M$. Form the new pairs $\lbrace r_i, r_{2M-1-i} \rbrace$ for $\sigma-1 \le i \le M-1$. They use the indices $\sigma-1, \dots, M-1$ and $M, \dots, 2M-\sigma$. So every job except $e_1$ and $e_2$ is used once, and the number of machines is $(\sigma-2) + (M-\sigma+1) = M-1$. The new pair $i$ costs $(\delta_i')^2$. By Lemma 2 we have $0 \le \delta_i' \le \delta_i$. As these numbers are not negative, squaring gives $(\delta_i')^2 \le \delta_i^2$. The pair column $M$ is no longer needed, and its cost was at least 0. ∎

### 4.3 If all loads are above $1-c_0$, no column has four jobs

Suppose all loads of $x$ are above $1 - c_0$. Then a one-job column consists of a job of $B$, so (4), (5) and (6) hold.

Suppose a column $T = \lbrace v_1, v_2, v_3, v_4 \rbrace$ exists. Its load is $1 + \xi$ with $\xi \ge 4c_0 - 1 > 0$. By 4.1 it contains no job of $B$, so it is a column of $J'$ and $n_4 \ge 1$. By (4) and (5) we get $y_3 \ge N+1$ and $\sigma \ge 2$. So the assumptions of Lemmas 2 and 3 hold with $c = c_0$ and $J^+ = J$, and $M \ge 1$.

*Claim: $r_M \le 1/2$.* This is clear if $r_M$ is small. If $r_M$ is large, all small jobs of the pair columns come after it, so $\sigma \le M$. Then $M \ge 2$, and Lemma 2 with $i = M-1$ gives $r_{M-1} + r_M \le 1$. So $r_M \le 1/2$.

Now replace $T$ and the pair column $\lbrace r_M, r_{M+1} \rbrace$ by $\lbrace v_1, v_2, r_M \rbrace$ and $\lbrace v_3, v_4, r_{M+1} \rbrace$. Put $u = v_3 + v_4 - r_M$. Then $u \ge 2c_0 - 1/2 > 0$. The new loads are

$$v_1 + v_2 + r_M = 1 + \xi - u, \qquad v_3 + v_4 + r_{M+1} = u + r_M + r_{M+1} = 1 - \delta_M + u .$$

The cost changes by

$$(\xi - u)^2 + (u - \delta_M)^2 - \xi^2 - \delta_M^2 = -2u(\xi + \delta_M - u) .$$

Here $\xi + \delta_M - u = v_1 + v_2 - r_{M+1} \ge 2c_0 - 1/2 > 0$. So the cost drops, a contradiction. ∎

### 4.4 A column of load $X$ has exactly two jobs

Let $P$ be a column of load $X$. It has at least two jobs, because $X > 1$. Suppose it has at least three, and let $p$ be its smallest job. Then $p \le X/3$. By (1) every load is at least $X - p \ge 2X/3 > 7/9 > 3/4 > 1 - c_0$. So 4.3 applies: $n_4 = 0$ and $P = \lbrace p, v, w \rbrace$ with $p \le v \le w$. Also (4), (5) and (6) hold. By 4.1 the column $P$ contains no job of $B$, so it is a column of $J'$.

**Case $w$ small.** Call a job *low* if its size is at most $(1-c_0)/2$. This number is below $3/8$. We have $w \ge X/3 > 7/18 > 3/8$, so $w$ is not low. Also $p + v = X - w \ge X - \theta = D + 2c_0 > 1 - c_0$, so $p$ and $v$ are not both low.

* Every 3-bin has at least two low jobs. Otherwise its load is more than $2(1-c_0)/2 + c_0 = 1$.
* No pair column contains a low job. Suppose a low job $f$ lies in a pair column. As $f < w$, (1) for $w$ and $f$ shows that the other job of this column is at least $X - w > 1 - c_0$. Then it is in $B$, a contradiction.
* No column of $J'$ has three low jobs. Suppose it has, and $f$ is one of them. The column is not $P$, and $f < w$, so by (1) the other two have total size at least $X - w > 1 - c_0$. But two low jobs have total size at most $1 - c_0$.

So $P$ has at most one low job, the other $N-1$ columns with three jobs have at most two each, and $U$ has at most $|U|$. Hence $J$ has at most $1 + 2(N-1) + |U| < 2(N + |U|) \le 2y_3$ low jobs, by (4). But the 3-bins contain at least $2y_3$ low jobs. This is a contradiction.

**Case $w$ large.** Let $\lbrace a, b \rbrace$ with $a \ge b$ be a pair column. If $a < w$, then (1) for $w$ and $a$ gives $b \ge X - w = p + v \ge 2c_0 > 1/2 > \theta$. Then $a$ and $b$ are large with sum above 1, against (6). So every pair column contains a job of size at least $w$.

The column $P$ contains a large job, so the columns with three jobs contain at most $3N - 1$ small jobs. As in the proof of (5),

$$\sigma \ge 3y_3 - (3N-1) - |U| \ge 1 + 2|U| \ge 1 .$$

So the pair columns contain a small job, and $M \ge 1$. Each of the $M$ pair columns contains a job of size at least $w$, so $r_M \ge w$. Let $e = r_{2M-\sigma+1}$ be the largest small job in the pair columns. Then $e < w$. We exchange $e$ and $w$ and then pair again:

* $P$ is replaced by $P' = \lbrace p, v, e \rbrace$;
* the pair columns are replaced by the nested pairing of the $2M$ jobs that consist of $w$ and all $r_i$ except $e$.

Let $r_1' \ge \dots \ge r_{2M}'$ be these $2M$ jobs in order. Let $i_0$ be the number of $i$ with $r_i \ge w$. Then $M \le i_0 \le 2M - \sigma$, because $w$ is large. We have

* $r_j' = r_j$ for $j \le i_0$ and for $j \ge 2M - \sigma + 2$;
* $r_j' = w$ for $j = i_0 + 1$;
* $r_j' = r_{j-1}$ for $i_0 + 2 \le j \le 2M - \sigma + 1$.

Let $i \le M$ and $j = 2M+1-i$. Then $r_i' = r_i$, because $i \le M \le i_0$. If $r_j'$ is not simply $r_j$, then $i_0 + 1 \le j \le 2M-\sigma+1$, and $r_j'$ is $w$ or $r_{j-1}$ with $j - 1 \le 2M - \sigma$. So $r_j'$ is large and $r_j' \ge r_j$. We claim $r_i + r_j' \le 1$ in this case. Suppose not. We have $r_i \ge w \ge r_j'$. Apply Lemma 1 to $J$ with $c = c_0$, $\omega = m' - y_3$, $a = r_i$ and $b = r_j'$. At least $i$ jobs of $J$ have size at least $r_i$. The jobs $r_1', \dots, r_j'$ are $j$ different jobs of $J$ of size at least $r_j'$, because $w$ is a job of $J$ outside the pair columns. So $2M + 1 = i + j \le 2(m' - y_3) \le 2(m' - N) = 2M$, a contradiction.

So the load of each new pair is equal to the load of the old pair column $i$, or it is at least as large and at most 1. The pairs do not cost more than before. The load of $P'$ is at least $3c_0$, and it is $X - (w - e) < X$. As $1 - 3c_0 < D$, the cost of $P'$ is less than $D^2$, the cost of $P$. So the total cost drops, a contradiction. ∎

**Conclusion.** The column $P$ consists of two jobs. We write $P = \lbrace h, p \rbrace$ with $h \ge p$. By (1) every load is at least $X - p = h$, and $h \ge X/2 > 7/12$.

### 4.5 The larger job $h$ is above $1-c_0$

Suppose $h \le 1 - c_0$. Then $p = X - h \ge D + c_0 > 1 - 2c_0 = \theta$. So $h$ and $p$ are both large, and their sum is above 1. In this section we look at all $m$ columns and all $m$ bins. Bins with a job of $B$ have only one job, so $y_3$ is still the number of 3-bins. Let $n_1$ and $n_{3+}$ be the numbers of columns of $x$ with exactly one job and with at least three jobs. Let $y_1$ be the number of bins with exactly one job.

**Counting.** By Lemma 1 for all jobs and all $m$ bins, with $c = c_0$, $\omega = m - y_3$, $a = h$ and $b = p$, the number of jobs of size at least $h$ plus the number of jobs of size at least $p$ is at most $2(m - y_3)$. The column $P$ contributes at least 3 to this sum. Every other column with one or two jobs contributes at least 2:

* a one-job column $\lbrace a \rbrace$ has $a \ge h \ge p$, because every load is at least $h$;
* a column $\lbrace a, b \rbrace$ with $a \ge b$ and $a \ge h$ contributes at least 2 through $a$;
* a column $\lbrace a, b \rbrace$ with $h > a \ge b$ has $b \ge X - h = p$ by (1) for $h$ and $a$, so both jobs count for $p$.

No column is empty. So $3 + 2(m - n_{3+} - 1) \le 2(m - y_3)$, which gives $y_3 \le n_{3+} - 1$.

The number of jobs is at least $n_1 + 2(m - n_1 - n_{3+}) + 3n_{3+} = 2m + n_{3+} - n_1$. It is at most $y_1 + 2(m - y_1 - y_3) + 3y_3 = 2m + y_3 - y_1$. Hence $n_1 \ge y_1 + n_{3+} - y_3 \ge y_1 + 1$. Each job of $B$ is alone in its bin, so $|B| \le y_1 < n_1$. So some one-job column $\lbrace a \rbrace$ has $a \le 1 - c_0$. Also $n_{3+} \ge 1$. Let $T$ be a column with at least three jobs. (Columns with four jobs are not excluded at this point, and the count allows them.)

**Rearranging.** Let $f$ be the smallest job of $T$. By (1), $\ell(T) - f \le a \le 1 - c_0 < 3c_0$. So $T$ has at most three jobs. Write $T = \lbrace f, g, g' \rbrace$ with $f \le g \le g'$. Then $g + g' \le a \le 1 - c_0$. It follows that $f \le g \le (1-c_0)/2 < 3/8$ and $g' \le 1 - 2c_0$. Replace the columns $P$, $T$ and $\lbrace a \rbrace$ by

$$\lbrace h, f \rbrace, \qquad \lbrace p, g \rbrace, \qquad \lbrace a, g' \rbrace .$$

The largest old load is $X$. The smallest is $a$, since $\ell(T) \ge 3c_0 > 1 - c_0 \ge a$. The new loads lie strictly between them:

* $h + f < h + p = X$, since $f < 3/8 < \theta < p$; and $h + f > 7/12 + 1/4 > 3/4 > 1 - c_0 \ge a$.
* $p + g < p + h = X$, since $g < 3/8 < h$; and $p + g > (1 - 2c_0) + c_0 = 1 - c_0 \ge a$.
* $a + g' \le (1 - c_0) + (1 - 2c_0) = 2 - 3c_0 < 1 + D = X$; and $a + g' > a$.

By (3) the cost drops, a contradiction. So $h > 1 - c_0$.

**Consequences.** Now $h$ is in $B$, and $p$ is a partner, so $|U| \ge 1$. All loads are at least $h > 1 - c_0$. So 4.3 applies: $n_4 = 0$, and (4), (5), (6) hold. The columns of $J'$ are $M$ pair columns and $N$ columns with three jobs, which we call *triples*. Also $y_3 \ge N + |U|$ and $\sigma \ge 2|U| \ge 2$.

### 4.6 Every job of $J'$ is at least $p$, and $p \le 1/3$

**Two lemmas.** Let $E$ be a set of jobs outside $J'$, and let $J' \cup E$ be packed into $m'$ bins with loads at most 1. In Lemmas 4 and 5, $y_3$ is the number of 3-bins *of this packing*. Let $Y_3$ be the set of jobs in these 3-bins, $Z_3$ the set of jobs in the $N$ triples, and $R$ the set of jobs in the pair columns. For a set $S$ of jobs let $\nu(S, b)$ be the number of jobs of $S$ of size at least $b$. Put

$$\Delta(b) = \nu(Y_3, b) - \nu(Z_3, b) - \nu(E, b) - 2(y_3 - N - 1) .$$

**Lemma 4 (profile).** If $a \ge b$ and $a + b > 1$, then $\nu(R, a) + \nu(R, b) \le 2M - 2 + \Delta(b)$.

*Proof.* We have $a > 1/2 > \theta$. So jobs of size at least $a$ are not in 3-bins, and their bins have no other job of size at least $b$. Let $i$ be the number of jobs of $J' \cup E$ of size at least $a$. These $i$ jobs lie in $i$ different bins. The other $m' - y_3 - i$ bins that are not 3-bins have at most two jobs each. So

$$\nu(J' \cup E, b) \le i + 2(m' - y_3 - i) + \nu(Y_3, b) .$$

The left side is $\nu(R, b) + \nu(Z_3, b) + \nu(E, b)$. Insert this, $m' = M + N$ and $\nu(R, a) \le i$. ∎

**Lemma 5 (swap).** There are no triple $T = \lbrace u, v, w \rbrace$ of $J'$ with $u \le v \le w$ and job $g$ of $R$ that satisfy all of the following: $\ell(T) > 1$; $g < w$; $w - g < 2(\ell(T) - 1)$; and $\Delta(b) \le 1$ for all $b$ with $g < b \le w$.

*Proof.* Suppose there are. We construct a schedule of $J'$ on its $m'$ machines with smaller cost. This contradicts the optimality of the columns of $J'$.

First, $w \le r_M$. Suppose $w > r_M$. By (1) for $w$ and $r_M$ we get $r_{M+1} \ge u + v \ge 2c_0 > 1/2 > \theta$. Then $r_M$ and $r_{M+1}$ are large with sum above 1, against (6).

Now replace $w$ by $g$ in $T$. Replace the pair columns by the nested pairing of $w$ and all jobs of $R$ except $g$. Let $r_1' \ge \dots \ge r_{2M}'$ be these $2M$ jobs in order. Let $i_0 = \nu(R, w)$. Then $i_0 \ge M$. Let $j_0$ be the first index with $r_{j_0} = g$ (as sizes). As $g < w$, we have $j_0 > i_0 \ge M$. So

* $r_j' = r_j$ for $j \le i_0$ and for $j > j_0$;
* $r_j' = w$ for $j = i_0 + 1$;
* $r_j' = r_{j-1}$ for $i_0 + 2 \le j \le j_0$.

In particular the first $M$ jobs do not change. Let $i \le M$ and $j = 2M+1-i$. If $r_j'$ is not simply $r_j$, then $i_0 + 1 \le j \le j_0$, so $g < r_j' \le w$ and $r_j' \ge r_j$. We claim $r_i + r_j' \le 1$ in this case. Suppose not, and put $b = r_j'$. We have $r_i \ge w \ge b$. Clearly $\nu(R, r_i) \ge i$. At least $j$ of the new $2M$ jobs have size at least $b$. One of them is $w$, which is not in $R$. The removed job $g$ is smaller than $b$. So $\nu(R, b) \ge j - 1 = 2M - i$. Lemma 4 with $a = r_i$ gives $2M \le 2M - 2 + \Delta(b)$, so $\Delta(b) \ge 2$. But $g < b \le w$, so $\Delta(b) \le 1$, a contradiction.

So each new pair has the same load as the old pair column $i$, or a load that is at least as large and at most 1. The pairs do not cost more. The load of $T$ drops by $w - g$, and $0 < w - g < 2(\ell(T) - 1)$. So this load moves strictly closer to 1, and the total cost drops. ∎

**(7)** If a column $T$ of $J'$ contains a job $u < p$, then $\ell(T) - u \ge h$. This is (1) for $p$ in $P$ and $u$ in $T$. As a consequence, *every job of a pair column is at least $p$*. Otherwise the other job of that pair column would be at least $h > 1 - c_0$, so it would be in $B$.

**Case $p \le 1/3$.** We show that every job of $J'$ is at least $p$. Take $E = \lbrace p \rbrace$ and $J_1 = J' \cup \lbrace p \rbrace$. This is a subset of $J$. Restrict $y$ to $J_1$, that is, delete all other jobs from the bins. In this case $y_3$, $Y_3$ and $\Delta$ refer to this restricted packing. The set $J_1$ has $2M + 3N + 1 = 2m' + N + 1$ jobs, and the bins hold at most $2m' + y_3$. So $y_3 \ge N + 1$.

Suppose some job of $J'$ is smaller than $p$. Let $\mathcal H$ be the set of columns of $J'$ that contain such a job. By (7) they are triples. Let $T = \lbrace u, v, w \rbrace$ with $u \le v \le w$ be in $\mathcal H$. Then $u < p$, and we have the following.

* $v + w \ge h$ by (7). If $v < p$, then also $u + w \ge h$.
* $w \ge p$. Otherwise $v + w < 2p \le 2/3 < 7/10 \le 1 - c_0 < h$. So $T$ has at most two jobs smaller than $p$.
* $\ell(T) \ge h + u > (1 - c_0) + c_0 = 1$.
* $w > 1 - p - c_0$. If $v < p$, then $w \ge h - u > 1 - c_0 - p$. If $v \ge p$, then $2w \ge v + w \ge h = 1 + D - p > 2 - 3c_0 - p \ge 2(1 - p - c_0)$, where the last step uses $p \ge c_0$.

Choose $T$ in $\mathcal H$ with the smallest $w$. Let $1 - p - c_0 < b \le w$. Note that $b > 1 - 1/3 - 3/10 = 11/30 > 1/3 \ge p$. Consider a 3-bin with a job of size at least $b$. Its other two jobs have total size less than $p + c_0$, so each of them is smaller than $p$. So this 3-bin has exactly one job of size at least $b$ and two jobs smaller than $p$. The set $J_1$ has at most $2|\mathcal H|$ jobs smaller than $p$. So there are at most $|\mathcal H|$ such 3-bins, and $\nu(Y_3, b) \le |\mathcal H|$. The largest job of each triple in $\mathcal H$ is at least $w \ge b$, so $\nu(Z_3, b) \ge |\mathcal H|$. With $y_3 \ge N+1$ we get $\Delta(b) \le 0$.

At $b = c_0$ all jobs are counted, so

$$\Delta(c_0) = 3y_3 - 3N - 1 - 2(y_3 - N - 1) = y_3 - N + 1 \ge 2 .$$

The function $\Delta$ is constant for $b$ between two consecutive job sizes, the larger one included and the smaller one excluded. So there is a largest $g$ with $c_0 \le g \le w$ and $\Delta(g) \ge 2$. By the previous paragraph $g \le 1 - p - c_0 < w$. So $\Delta(b) \le 1$ for $g < b \le w$, and $\Delta$ drops just above $g$. This means that $Y_3$ contains more jobs of size $g$ than $Z_3$ and $E$ together. All jobs of $Y_3$ lie in $J_1$, and $J_1$ is the disjoint union of $R$, $Z_3$ and $E$. So $R$ contains a job of size $g$. By (7) $g \ge p$. Finally

$$2(\ell(T) - 1) - (w - g) = (v + w) + g + (2u + v) - 2 \ge h + p + 3c_0 - 2 = D + 3c_0 - 1 > 0 .$$

This contradicts Lemma 5. So every job of $J'$ is at least $p$.

**Case $p > 1/3$.** We show that this case is impossible. Take $E = U$. Then $J' \cup E = J$, and $y_3$ is the number of 3-bins of $y$ again, so $y_3 \ge N + |U|$. As $\sigma \ge 2$, some job of a pair column is at most $\theta$. By (7) it is at least $p$. So $p \le \theta$ and

$$h = 1 + D - p \ge D + 2c_0 > 1 - c_0 .$$

Call a job *very low* if its size is at most $1/3$. Very low jobs are smaller than $p$. Let $N_i$ be the number of triples with exactly $i$ very low jobs. So $N_0 + N_1 + N_2 + N_3 = N$.

* $N_3 = 0$. Otherwise two very low jobs have total size at least $h > 7/10$ by (7).
* $R$ has no very low job, by (7).
* $U$ has at most $|U| - 1$ very low jobs, because $p$ is in $U$.
* Every 3-bin has a very low job.

So $J$ has at most $N_1 + 2N_2 + |U| - 1$ very low jobs, and at least $y_3 \ge N + |U|$. Hence $N_1 + 2N_2 \ge N + 1 = N_0 + N_1 + N_2 + 1$, so $N_2 \ge N_0 + 1 \ge 1$.

Let $T = \lbrace u, v, w \rbrace$ with $u \le v \le w$ be a triple with exactly two very low jobs. These are $u$ and $v$. By (7) for $v$ we get $w \ge h - u \ge h - 1/3 > 2/3 - c_0$. By (7) for $u$ we get $v + w \ge h$ and $\ell(T) \ge h + u > 1$. Choose such a $T$ with the smallest $w$.

Let $2/3 - c_0 < b \le w$. Then $b > 11/30 > 1/3$. Consider a 3-bin with a job of size at least $b$. Its other two jobs have total size less than $1/3 + c_0$, so both are smaller than $1/3$. So it has exactly one job of size at least $b$ and two very low jobs. The number of these 3-bins is $\nu(Y_3, b)$. Counting very low jobs in 3-bins gives

$$y_3 + \nu(Y_3, b) \le N_1 + 2N_2 + |U| - 1 .$$

Every triple with exactly two very low jobs has a job of size at least $w \ge b$, so $\nu(Z_3, b) \ge N_2$. We drop $\nu(E, b) \ge 0$ and get

$$\Delta(b) \le (N_1 + 2N_2 + |U| - 1 - y_3) - N_2 - 2(y_3 - N - 1) = N_1 + N_2 + |U| + 1 + 2N - 3y_3 .$$

With $y_3 \ge N + |U|$ this is at most $N_1 + N_2 + 1 - N - 2|U| = 1 - N_0 - 2|U| < 0$.

At $b = c_0$ we have $\Delta(c_0) = 3y_3 - 3N - |U| - 2(y_3 - N - 1) = y_3 - N - |U| + 2 \ge 2$. As in the first case there is a largest $g$ with $c_0 \le g \le w$ and $\Delta(g) \ge 2$. It satisfies $g \le 2/3 - c_0 < w$, and $\Delta(b) \le 1$ for $g < b \le w$. The set $Y_3$ contains more jobs of size $g$ than $Z_3$ and $U$ together, and $J$ is the disjoint union of $R$, $Z_3$ and $U$. So $R$ contains a job of size $g$, and $g \ge p$ by (7). Again

$$2(\ell(T) - 1) - (w - g) = (v + w) + g + (2u + v) - 2 \ge h + p + 3c_0 - 2 = D + 3c_0 - 1 > 0 ,$$

and this contradicts Lemma 5.

**Conclusion.** We have $c_0 \le p \le 1/3$, and all jobs of $J_1 = J' \cup \lbrace p \rbrace$ are at least $p$. The restriction of $y$ to $J_1$ has at least $N+1$ 3-bins.

### 4.7 The end

**From here on, a job is called small if its size is at most $1-2p$.** We use Lemmas 2 and 3 with $c = p$ and $J^+ = J_1$, and $y_3$ is the number of 3-bins of the restricted packing. We count $\sigma$ again with the new threshold. Each job of a 3-bin of $J_1$ is at most $1 - 2p$. So $J_1$ has at least $3y_3 \ge 3N + 3$ small jobs. At most $3N$ of them are in triples, and one may be $p$ itself. So $\sigma \ge 2$, and the assumptions of the two lemmas hold.

Make a new schedule as follows. Leave $h$ alone on its machine. Put $p$ into a new triple:

* If $\sigma \le M$, use Lemma 3 with the new $\sigma$, $e_1$ and $e_2$. It frees one machine. Put $\lbrace p, e_1, e_2 \rbrace$ on this machine.
* If $\sigma \ge M+1$, then $r_M$ and $r_{M+1}$ are small. Put $p$ on the pair column $\lbrace r_M, r_{M+1} \rbrace$.

In both cases the other pairs do not cost more than the old pair columns. The new triple consists of $p$ and two jobs between $p$ and $1 - 2p$. So its load is between $3p$ and $2 - 3p$, and its cost is at most $(1-3p)^2$. The column $P$ had cost $D^2$, and the machine with $h$ alone has cost $(1-h)^2 = (p-D)^2$. So the total cost changes by at most

$$(1-3p)^2 + (p-D)^2 - D^2 = (1-3p)^2 - p(2D - p) = 2p\ (\Lambda(p) - D) .$$

As $\Lambda$ is convex and $c_0 \le p \le 1/3$, we have $\Lambda(p) \le \max(\Lambda(c_0), \Lambda(1/3))$. Since $\Lambda(1/3) = 1/6 \le \Lambda(c_0)$, this gives $\Lambda(p) \le \Lambda(c_0) < D$. So the cost drops. This contradicts the choice of $x$ and proves Theorem A. ∎

## 5. Proof of Lemma K and Theorem 1

### Proof of Lemma K

If a machine of $z$ has load at most $1-p$, put $p$ there. The load stays at most 1 and comes closer to 1, so the cost does not grow. So we may assume that **all loads of $z$ are above $1-p$**.

**Weights.** Let $1 - 2p < \lambda \le 1/2$. Such numbers exist, because $1 - 2p < 1/2$. As $p \le 1/3$, we have $p \le 1 - 2p < \lambda$. Give a job of size $a \ge p$ the weight

* $1/3$ if $a < \lambda$;
* $1/2$ if $\lambda \le a \le 1 - \lambda$;
* $2/3$ if $1 - \lambda < a \le 1 - p$;
* $1$ if $a > 1 - p$.

*(i) A set of jobs of $A$ with total size at most 1 has weight at most 1.* It has at most three jobs, because $4p > 1$. If it has three jobs, each is at most $1 - 2p < \lambda$, and the weight is 1. If it has two jobs, none is above $1 - p$. If one of them is above $1 - \lambda$, the other is below $\lambda$, and the weight is $2/3 + 1/3$. Otherwise the weight is at most $1/2 + 1/2$. A single job has weight at most 1.

*(ii) A set of jobs of $A$ with total size above $1-p$ and weight below 1 consists of exactly two jobs $u$ and $v$ with $u < \lambda$ and $v \le 1 - \lambda$.* Every job weighs at least $1/3$, so there are at most two jobs. The set is not empty. A single job would be above $1-p$ and would weigh 1. So there are two jobs. If one of them were above $1 - \lambda$, the weight would be at least $2/3 + 1/3$. If both were at least $\lambda$, the weight would be at least $1/2 + 1/2$.

By (i) and the packing of $A$, the total weight of $A$ is at most $m$. The job $p$ has weight $1/3$. So

$$\text{in every schedule of } A \setminus \lbrace p \rbrace \text{ the total weight of the machines is at most } m - 1/3 . \tag{8}$$

**Start.** Take $\lambda = 1/2$. By (8) some machine of $z$ has weight below 1. By (ii) it has exactly two jobs, both at most $1/2$. We mark this machine and keep the mark on it.

**States.** A *state* is a schedule of $A \setminus \lbrace p \rbrace$ on the $m$ machines with these properties:

* the marked machine has exactly two jobs, both at most $1/2$;
* every other machine has load above $1-p$;
* the total cost of the other machines is at most their total cost in $z$.

The schedule $z$ is a state. There are finitely many schedules. So we can choose a state with the smallest possible load on the marked machine. Let $a_1 \ge a_2$ be the two jobs on this machine.

**Claim: $a_1 \le 1 - 2p$.** Suppose $a_1 > 1 - 2p$. Use the weights with $\lambda = a_1$. This is allowed because $a_1 \le 1/2$. The job $a_1$ weighs $1/2$, so the marked machine weighs at least $1/2 + 1/3 = 5/6$. By (8) the other $m-1$ machines have total weight at most $m - 1/3 - 5/6 < m - 1$. So one of them has weight below 1. By (ii) it consists of two jobs $u < a_1$ and $v \le 1 - a_1$. Exchange $a_1$ and $u$. That machine now has the jobs $a_1$ and $v$. Its load has grown and is at most 1, so it is still above $1-p$ and its cost is smaller than before. The marked machine now has the jobs $u$ and $a_2$, both at most $1/2$. So we have a state with a smaller load on the marked machine, a contradiction.

**End.** Put $p$ on the marked machine. Its load is now between $3p$ and $p + 2(1-2p) = 2 - 3p$, so its cost is at most $(1-3p)^2$. The other machines cost at most as much as in $z$. The old cost of the marked machine in $z$ was at least 0, and we ignore it. So we have a schedule of $A$ with cost at most $\text{cost}(z) + (1-3p)^2$. ∎

Nothing was assumed about $z$. In particular it need not have least cost.

### Proof of Theorem 1

Let $C = 1$. Let $z$ be the schedule $x$ without the job $p$. The machine of $p$ has load $1 + D$ in $x$ and $1 + D - p$ in $z$. So $\text{cost}(x) - \text{cost}(z) = D^2 - (D-p)^2 = p(2D-p)$. As $x$ has least cost, $\text{cost}(x) = G(A)$ for the set $A$ of all jobs. Lemma K gives $p(2D - p) \le (1-3p)^2$. So

$$D \le \frac{p}{2} + \frac{(1-3p)^2}{2p} = \Lambda(p) .$$

The function $\Lambda$ is convex. On $[3/10, 1/3]$ it is at most $1/6$, its value at both ends. On $[4/15, 1/3]$ it is at most $5/24$, the larger of its values $5/24$ and $1/6$ at the ends. ∎

## 6. Proof of Theorem 2

Here the jobs can have any sizes. The set $A$ in the definition of $\Gamma$ is the set of all jobs. Suppose $D > D_0$. We derive a contradiction. Note that $(1-D_0)/2 > 1/3$, because $D_0 < 1/3$.

**Step 1. $\Gamma(s) < s(2D-s)$ for every job $s \le 1/3$.** If $s > D_0$, this follows from the assumption $\Gamma(s) < F(s) = s(2D_0 - s)$. Let $s \le D_0$. Take a schedule of $A \setminus \lbrace s \rbrace$ of least cost. Its total size is at most $m$, so its least load is at most 1. Put $s$ on a machine of least load. The cost changes by $s^2 - 2s(1 - \text{load}) \le s^2$. So $\Gamma(s) \le s^2 < s(2D-s)$, because $s \le D_0 < D$.

**Step 2. Every job in a column of load $X$ is larger than $1/3$.** Let $s$ be a job in a column of load $X = 1+D$. Without $s$, the schedule $x$ costs $G(A) + (D-s)^2 - D^2 = G(A) - s(2D-s)$. So $\Gamma(s) \ge s(2D-s)$. By Step 1, $s > 1/3$.

Now fix a column $P$ of load $X$. It has at least two jobs, because $X > 1$. Let $p$ be its smallest job, let $H$ be the set of its other jobs, and put $h = \ell(H) = X - p$. Then $h \ge p > 1/3$. (In section 4 the set $H$ was a single job, which we called $h$.)

**Step 3.** Let $T$ be a column other than $P$, and let $S \subseteq T$. By (1), used with $\lbrace p \rbrace$ or $H$ in the column $P$:

$$\ell(T) \ge h; \tag{9}$$

$$\text{if } \ell(S) < p, \text{ then } \ell(T) - \ell(S) \ge h; \tag{10}$$

$$\text{if } \ell(S) < h, \text{ then } \ell(T) - \ell(S) \ge p . \tag{11}$$

**Step 4.** Let $T$ be a column other than $P$, let $S \subseteq T$ with $a = \ell(S) < p$ ($S$ may be empty, and then $a = 0$), and let $f$ be a job of $T$ outside $S$. Then

$$\Gamma(f) \ge f(2D - f) - 2(p - a - f)(\ell(T) - h - a) . \tag{12}$$

*Proof.* Exchange $p$ and $S$. This moves the net size $p - a$ from $P$ to $T$. The cost changes by $2(p-a)(\ell(T) - X + p - a) = 2(p-a)(\ell(T) - h - a)$. Now $T$ has load $\ell(T) + p - a = 1 + D + (\ell(T) - h - a)$. Then delete $f$ from this column. The cost changes by $f^2 - 2f(D + \ell(T) - h - a)$. The sum of the two changes is $-f(2D-f) + 2(p-a-f)(\ell(T) - h - a)$. The result is a schedule of $A \setminus \lbrace f \rbrace$, so its cost is at least $G(A) - \Gamma(f)$. ∎

If $f \le 1/3$, then (12) and Step 1 give

$$(p - a - f)(\ell(T) - h - a) > 0 . \tag{13}$$

**Step 5.** Let $T$ be a column other than $P$ and $S \subseteq T$ with $\ell(S) < p$. The set $S$ may be empty. Then $S$ together with any jobs of $T$ of size at most $1/3$ has total size less than $p$.

*Proof.* Add these jobs to $S$ one at a time. Let $a < p$ be the total size before a job $f \le 1/3$ is added. By (10), $\ell(T) - h - a \ge 0$. By (13) the product is positive, so both factors are positive. So $a + f < p$. ∎

**Step 6. The case $h > 2/3$.** Give weight 1 to jobs above $2/3$, weight $1/2$ to jobs above $1/3$ and at most $2/3$, and weight 0 to all other jobs. A bin has at most two jobs above $1/3$, and a job above $2/3$ excludes another job above $1/3$. So every bin has weight at most 1, and the total weight is at most $m$.

The column $P$ has weight at least $3/2$: the job $p > 1/3$ weighs at least $1/2$. The set $H$ weighs at least 1, because it contains a job above $2/3$, or all its jobs are at most $2/3$ and then it has at least two jobs, all above $1/3$ by Step 2.

Every other column $T$ has weight at least 1. Suppose not. Then $T$ has no job above $2/3$ and at most one job above $1/3$. By Step 5 with $S = \emptyset$, the jobs of $T$ of size at most $1/3$ have total size less than $p$. If $T$ has no job above $1/3$, then $\ell(T) < p \le h$, against (9). If $T$ has one job $b$ with $1/3 < b \le 2/3 < h$, then (11) gives $\ell(T) - b \ge p$, a contradiction.

So the total weight is at least $m + 1/2$, a contradiction.

**Step 7. The case $h \le 2/3$.** Then $p = 1 + D - h \ge 1/3 + D > 1/2$, since $D > D_0 \ge 1/6$. So $H$ is a single job, because two jobs of size at least $p$ would have total size above $1 > h$. Also $h \ge X/2 > 1/2$, so $1 - h < 1/2 < p$.

Give weight 1 to jobs of size at least $h$, weight $1/2$ to jobs above $1-h$ and below $h$, and weight 0 to all other jobs. As $1 - h \ge 1/3$, a bin has at most two jobs above $1-h$. A job of size at least $h$ excludes another job above $1-h$. So every bin has weight at most 1, and the total weight is at most $m$. The column $P$ has weight at least $3/2$, because $p > 1-h$. So some other column $T$ has weight below 1. All jobs of $T$ are smaller than $h$, and at most one job of $T$ is above $1-h$. All other jobs of $T$ are at most $1 - h < p$.

Let $n$ be the number of jobs of $T$ above $1/3$.

* **Case n = 0.** Step 5 with $S = \emptyset$ gives $\ell(T) < p \le h$, against (9).
* **Case n = 1.** Let $b$ be the job above $1/3$. If $b < p$, Step 5 with $S = \lbrace b \rbrace$ gives $\ell(T) < p$, against (9). If $b \ge p$, then $b < h$ and (11) gives $\ell(T) - b \ge p$. But Step 5 with $S = \emptyset$ gives $\ell(T) - b < p$.
* **Case n = 2.** Let $b_1 \ge b_2$ be the two jobs above $1/3$. Then $b_2 \le 1 - h < p$. Step 5 with $S = \lbrace b_2 \rbrace$ gives $\ell(T) - b_1 < p$. But $b_1 < h$, and (11) gives $\ell(T) - b_1 \ge p$.
* **Case n at least 3.** At least two of these $n$ jobs are at most $1-h$. Let $b$ be the smallest of the $n$ jobs. Let $b'$ be another one with $b' \le 1 - h$, and let $b''$ be a third one. Then $b'$ and $b''$ are at least $b$. We have

$$\tfrac{1}{3} < b \le 1 - h \le 1 - \tfrac{1+D}{2} = \tfrac{1-D}{2} < \tfrac{1-D_0}{2} .$$

So the assumption of the theorem applies to $b$, and $\Gamma(b) < F(b)$. On the other hand use (12) with $f = b$ and $S = \lbrace b' \rbrace$, which is allowed because $b' < p$. It gives

$$\Gamma(b) \ge b(2D-b) + 2(b + b' - p)(\ell(T) - h - b') .$$

Here $\ell(T) \ge b + b' + b''$, so $\ell(T) - h - b' \ge 2b - h$. Also $b + b' - p \ge 2b - p$. As $p \le h \le 2/3 < 2b$, both lower bounds are positive. Hence $\Gamma(b) \ge b(2D-b) + 2(2b-p)(2b-h)$. Now

$$(2b-p)(2b-h) = 4b^2 - 2b(1+D) + ph .$$

The sum $p + h = 1 + D$ is fixed. For $h \ge p$ the product $ph$ falls when $h$ grows. We have $h \le 1-b$, so the expression is at least its value at $h = 1-b$, $p = D + b$. This value is $(b-D)(3b-1)$. So

$$\Gamma(b) \ge b(2D-b) + 2(b-D)(3b-1) .$$

As a function of $D$ the right side has derivative $2b - 2(3b-1) = 2 - 4b > 0$, because $b < 1/2$. As $D > D_0$, it is larger than its value at $D_0$, which is $F(b)$. So $\Gamma(b) > F(b)$, a contradiction.

This proves Theorem 2. ∎

## 7. Proof of Lemma G and Theorem Q

### 7.1 Proof of Lemma G

A job is *tiny* if its size is at most $\mu$ and *core* if its size is at least $t$. Every job of $A$ is tiny or core. We have $\kappa = 4t - 1$, and we put $q = s - \kappa$. Since $1/4 < t \le 1/3$,

$$0 < \kappa \le t, \qquad q \ge t - \kappa = 1 - 3t \ge 0 .$$

Let $z$ be a schedule of $A \setminus \lbrace s \rbrace$ on the $m$ machines of least cost. So $\text{cost}(z) = G(A \setminus \lbrace s \rbrace)$ and $\Gamma(s) = G(A) - \text{cost}(z)$. It is enough to build a schedule of $A$ whose cost exceeds $\text{cost}(z)$ by at most the bound of the lemma. "The cost grows by" always means: compared with $\text{cost}(z)$. In this section, "column" means a machine of $z$, and "bin" means a machine of a fixed packing of $A$ with loads at most 1. Columns may have loads above 1 and may have four or more core jobs. For a column $T$ let

* $d_T = 1 - \ell(T)$ (the *room*, which may be negative),
* $\varphi_T$ be the total size of its tiny jobs,
* $\alpha_T = d_T + \varphi_T$, which is 1 minus the total size of its core jobs.

We leave out the index $T$ when only one column is discussed.

**(14) Re-inserting tiny jobs.** Let $V$ be a set of tiny jobs. If there is a schedule of $A \setminus V$ of cost $K$, then $G(A) \le K + \mu\ \ell(V)$.

*Proof.* Insert the jobs of $V$ one at a time, each on a machine of least load. The total size of $A$ is at most $m$, so this load is at most 1. A job $f$ changes the cost by $f^2 - 2f(1 - \text{load}) \le f^2 \le \mu f$. ∎

**(15)** If $\varphi_T > 0$, then $d_T > -\mu$.

*Proof.* The total size of $A \setminus \lbrace s \rbrace$ is below $m$, so some column $T'$ has $d_{T'} > 0$. If $T' = T$, we are done. Otherwise move a tiny job $f$ from $T$ to $T'$. The cost changes by $2f(d_T - d_{T'} + f)$, and this is not negative. So $d_T \ge d_{T'} - f > -\mu$. ∎

Apart from the equation $\text{cost}(z) = G(A \setminus \lbrace s \rbrace)$, this is the only place where we use that $z$ has least cost.

**Step 0. We may assume $\alpha_T < \kappa$ for every column $T$.** Suppose a column $T$ has $\alpha \ge \kappa$. We show that the lemma holds.

* *If $\varphi \le s$:* delete the tiny jobs of $T$, put $s$ on $T$, and re-insert the tiny jobs by (14). The room of $T$ is $\alpha - s$ after the first two steps. So the cost grows by at most $(\alpha-s)^2 - d^2 + \mu\varphi$. If $\alpha \le s$, then $(\alpha - s)^2 \le (s-\kappa)^2 = q^2$. If $\alpha > s$, then $0 < \alpha - s \le \alpha - \varphi = d$, and $(\alpha-s)^2 - d^2 \le 0$. In both cases the cost grows by at most $q^2 + \mu s$.
* *If $\varphi > s$:* collect tiny jobs of $T$ as long as their total size stays at most $s$. All tiny jobs of $T$ together have size above $s$, and each has size at most $\mu$. So we get a set $V$ with $s - \mu < \ell(V) \le s$. Put $g = s - \ell(V)$, so $0 \le g < \mu$. Replace $V$ by $s$ in $T$, and re-insert $V$ by (14). The room of $T$ becomes $d - g$. By (15), $d > -\mu$. So the cost grows by at most $g^2 - 2gd + \mu\ \ell(V) \le 3\mu^2 + \mu s$.

Both bounds are at most the bound of the lemma. So from now on $\alpha_T < \kappa$ for every column $T$.

**Weights.** Let $1 - 2t \le \beta < 1/2$. Then $t \le 1 - 2t \le \beta$, so $1 - \beta \le 1 - t$. Tiny jobs have weight 0. A core job of size $u$ has weight

* $1/3$ if $u \le \beta$;
* $1/2$ if $\beta < u < 1 - \beta$;
* $2/3$ if $1 - \beta \le u \le 1 - t$;
* $1$ if $u > 1 - t$.

*Every bin has weight at most 1.* It has at most three core jobs, because $4t > 1$. If it has three, each is at most $1 - 2t \le \beta$, and the weight is 1. If it has two, none is above $1 - t$. If one of them is at least $1 - \beta$, the other is at most $\beta$, and the weight is $2/3 + 1/3$. Otherwise the weight is at most $1/2 + 1/2$. A single core job weighs at most 1.

So $A$ has total weight at most $m$. The job $s$ weighs at least $1/3$. Call 1 minus the weight of a column its *deficit*. The columns of $z$ contain the jobs of $A$ except $s$, so

$$\text{the deficits of the } m \text{ columns of } z \text{ add up to at least } 1/3 . \tag{16}$$

Call a column *deficient* if its deficit is positive.

**(17)** *A deficient column has exactly two core jobs, $a$ and $u$, with $a \le \beta$ and $u < 1 - \beta$. Its deficit is $1/3$ if $u \le \beta$, and $1/6$ if $u > \beta$.*

*Proof.* Three or more core jobs weigh at least 1. With no core job we would have $\alpha = 1 \ge \kappa$. With one core job of size at most $1-t$ we would have $\alpha \ge t \ge \kappa$. Both are excluded by Step 0. One core job above $1-t$ weighs 1. Two core jobs weigh less than 1 only if the weights are $1/3$ and $1/3$, or $1/3$ and $1/2$. ∎

**Step 1. Two columns.** Take $\beta = 1 - 2t = (1-\kappa)/2$. Suppose both core jobs of a deficient column are at most $1-2t$. Then $\alpha \ge 1 - 2(1-2t) = \kappa$, which is excluded. So every deficit is at most $1/6$. By (16) there are two deficient columns $T_1$ and $T_2$. For $i = 1, 2$ let $a_i$ and $u_i$ be the core jobs of $T_i$, with

$$t \le a_i \le 1 - 2t < u_i < 2t .$$

Write $d_i, \varphi_i, \alpha_i$ for the room, the tiny size and the number $\alpha$ of $T_i$. Put

$$\varepsilon = (1 - 2t - a_1) + (1 - 2t - a_2), \qquad \alpha' = \alpha_1 + \alpha_2 .$$

Both terms of $\varepsilon$ are between 0 and $1 - 3t$. So $0 \le \varepsilon \le 2(1-3t) \le 2q$. Also $\alpha_i = 1 - a_i - u_i > 1 - 2t - a_i \ge 0$, so $\alpha' > \varepsilon$, and each $\alpha_i$ is larger than its own term of $\varepsilon$.

We take the jobs off the two machines of $T_1$ and $T_2$. On one of them we put the *new triple* $\lbrace s, a_1, a_2 \rbrace$. Its load is $s + 2(1-2t) - \varepsilon = 1 + q - \varepsilon$. Its cost is $(q - \varepsilon)^2$. As $0 \le \varepsilon \le 2q$, this is at most $q^2$, and therefore

$$(q-\varepsilon)^2 + \mu\varepsilon \le q^2 + 2(1-3t)\mu . \tag{18}$$

The other machine is *free*. The jobs $u_1$ and $u_2$ and the tiny jobs of $T_1$ and $T_2$ must still be placed. The old cost $d_1^2 + d_2^2$ of the two columns is saved. We have

$$u_1 + u_2 - 1 = (1 - a_1 - \alpha_1) + (1 - a_2 - \alpha_2) - 1 = \kappa + \varepsilon - \alpha' . \tag{19}$$

Also $\varphi_i < \alpha_i + \mu$. This follows from (15) if $\varphi_i > 0$, because $\varphi_i = \alpha_i - d_i$. It is clear if $\varphi_i = 0$.

**Case a: $u_1 + u_2 \le 1$.** Put $u_1$ and $u_2$ on the free machine. Its room is now $g = 1 - u_1 - u_2 = \alpha' - \varepsilon - \kappa \ge 0$. As $\alpha_2 < \kappa$, we have $g < \alpha_1$. Go through the tiny jobs of $T_1$ and $T_2$ one after the other. Place each of them on this machine if its load stays at most 1.

* *If all of them fit,* the final room is at least 0 and at most $g - \varphi_1 < \alpha_1 - \varphi_1 = d_1$. So this machine costs at most $d_1^2$, which is saved. The cost grows by at most $(q-\varepsilon)^2 \le q^2$.
* *If some do not fit,* the final room is less than $\mu$. So the placed jobs have total size above $g - \mu$. The jobs that were not placed have total size less than $\varphi_1 + \varphi_2 - g + \mu < \alpha' + 2\mu - g + \mu = \kappa + \varepsilon + 3\mu$. Re-insert them by (14). With (18) the cost grows by less than

$$(q-\varepsilon)^2 + \mu^2 + \mu(\kappa + \varepsilon + 3\mu) \le q^2 + (2 - 6t + \kappa)\mu + 4\mu^2 = q^2 + (1-2t)\mu + 4\mu^2 .$$

As $t > 1/4$, we have $1 - 2t < 6t - 1$. So the lemma holds in Case a.

**Case b: $u_1 + u_2 > 1$.** Set all tiny jobs of $T_1$ and $T_2$ aside. Their total size is less than $\alpha' + 2\mu$. All jobs that are set aside, here and later, are re-inserted together at the very end by (14). A job $f$ that is set aside adds at most $\mu f$ to the cost, and we count this amount at the moment when we set it aside.

We now change further columns of $z$, one at a time. At each moment there are

* two *pending* core jobs $b \ge b'$ with $b + b' > 1$, which are on no machine;
* one empty machine;
* some *used* columns of $z$. The columns $T_1$ and $T_2$ are used from the start. For each used column, the larger core job $u$ that it had in $z$ is pending or has been placed, and every placed one is at least $b$. The smaller core job stays on its machine, or, for $T_1$ and $T_2$, is in the new triple.

We do not count the cost of the empty machine while it is empty. It is filled in (ii), and its cost is counted there. The saved cost $d_1^2 + d_2^2$ of $T_1$ and $T_2$ is not used in Case b.

At the start the pending jobs are $u_1$ and $u_2$. The number $b$ will never increase. So always $1/2 < b < 2t$.

*There is an unused deficient column.* Use the weights with $\beta = 1 - b$. This is allowed, because $1 - 2t < 1 - b < 1/2$. We look at the columns as they were in $z$. Consider a used column with core jobs $a$ and $u$ in $z$. If $u \ge b = 1 - \beta$, it weighs at least $2/3 + 1/3 = 1$, so it is not deficient. This covers all used columns whose job $u$ has been placed or is the pending job $b$, and also the column of $b'$ if $b' = b$. Only the column of $b'$ remains, when $b' < b$. As $b' > 1 - b = \beta$, it weighs at least $1/2 + 1/3$, and its deficit is at most $1/6$. By (16) there is a deficient column $T$ that is not used. By (17) it has exactly two core jobs $a$ and $u$ with

$$a \le 1 - b, \qquad u < b .$$

Let $d$, $\varphi$ and $\alpha$ belong to this column $T$. Put $\eta = b - u > 0$. As $a + b \le 1$, we have $\alpha = 1 - a - u \ge \eta$.

**(i) Suppose $u + b' > 1$.** Then $u > 1 - b' \ge 1 - b \ge a$, so $u$ is the larger core job of $T$. Put $b$ on $T$ in place of $u$. Now $u$ is pending instead of $b$. The empty machine stays empty. If all tiny jobs of $T$ stay, the room of $T$ becomes $d - \eta$. We choose which of them stay as follows.

* *If $d \ge \eta$:* all tiny jobs stay. The cost changes by $(d-\eta)^2 - d^2 \le 0$.
* *If $0 \le d < \eta$:* the load of $T$ would be $1 + (\eta - d)$. Set tiny jobs of $T$ aside, one at a time, as long as the load stays at least 1. In the end the load is $1 + g$ with $0 \le g$. If a tiny job is left on $T$, then $g$ is smaller than its size, so $g < \mu$. If no tiny job is left, the load is $a + b \le 1$, so $g = 0$. In both cases $g^2 \le \mu g$. The jobs set aside have total size $\eta - d - g$. The cost changes by $g^2 - d^2 + \mu(\eta - d - g) \le \mu\eta$. (If $\mu = 0$, there are no tiny jobs, so $d = \alpha \ge \eta$, and this case does not occur.)
* *If $d < 0$:* then $\varphi = \alpha - d > \eta > 0$, and $|d| < \mu$ by (15). Collect tiny jobs of $T$ as long as their total size stays at most $\eta$. This gives a set $V$ with $\eta - \mu < \ell(V) \le \eta$. Set $V$ aside. Put $g = \eta - \ell(V)$, so $0 \le g < \mu$ and $g \le \eta$. The room of $T$ becomes $d - g$. The cost changes by $(|d| + g)^2 - d^2 + \mu(\eta - g) = \mu\eta + g(g + 2|d| - \mu) \le \mu\eta + 2\mu g \le 3\mu\eta$.

So this step costs at most $3\mu\eta$, and the sum of the two pending jobs drops by $\eta$. The new pending jobs $u$ and $b'$ are both at most $b$, and their sum is above 1. The job $b$ is now placed, and $T$ is used. So the description above holds again.

**(ii) Suppose $u + b' \le 1$.** Then we finish. Put $b$ on $T$ in place of $u$, and put $b'$ and $u$ on the empty machine. Without tiny jobs the rooms of these two machines are $g_1 = 1 - a - b \ge 0$ and $g_2 = 1 - b' - u \ge 0$. Their sum is $g_1 + g_2 = 1 + \alpha - (b + b') < \alpha$. Go through the tiny jobs of $T$. Place each of them on one of the two machines if the load there stays at most 1. Set the others aside.

* *If all are placed,* the final rooms are not negative, and their sum is $g_1 + g_2 - \varphi < \alpha - \varphi = d$. So their squares add up to less than $d^2$, and the two machines together cost less than $T$ did.
* *If some are not placed,* both final rooms are less than $\mu$. So the placed jobs have total size above $g_1 + g_2 - 2\mu$. The jobs set aside have total size less than $\varphi - (g_1 + g_2) + 2\mu = (b + b' - 1) - d + 2\mu < (b + b' - 1) + 3\mu$, where the last step uses (15). The two final rooms cost less than $2\mu^2$. So the cost grows by less than $\mu(b + b' - 1) + 5\mu^2$.

Every step uses a new column of $z$, so there are finitely many steps. An unused deficient column always exists. So the process can only end with (ii). The sum $b + b' - 1$ starts at $u_1 + u_2 - 1$ and drops by $\eta$ in each step (i). So all steps together cost at most

$$3\mu(u_1 + u_2 - 1) + 5\mu^2 .$$

Now add the new triple, the tiny jobs of $T_1$ and $T_2$, and these steps. By (19), by $\alpha' > \varepsilon$ and by (18), the total growth of the cost is at most

$$(q-\varepsilon)^2 + \mu(\alpha' + 2\mu) + 3\mu(\kappa + \varepsilon - \alpha') + 5\mu^2$$

$$= (q-\varepsilon)^2 + \mu(3\kappa + 3\varepsilon - 2\alpha') + 7\mu^2 \le (q-\varepsilon)^2 + \mu(3\kappa + \varepsilon) + 7\mu^2$$

$$\le q^2 + (3\kappa + 2 - 6t)\mu + 7\mu^2 = q^2 + (6t-1)\mu + 7\mu^2 .$$

This proves Lemma G. ∎

### 7.2 Proof of Theorem Q

Let $C = 1$.

**Sizes of the parameters.** First, $t \ge 1/6$. Suppose $t < 1/6$. Then $16(1/3-t)^2 > 16/36$ and $(1-6t)\mu \le \mu < 1/6$. So $\Psi > 4/9 - 1/6 > 1/36$, against the assumption. So $6t - 1 \ge 0$, and all three terms of $\Psi$ are nonnegative. Put $\tau = 1/3 - t$. From $16\tau^2 \le 1/36$ we get $0 \le \tau \le 1/24$. So $t \ge 7/24 > 1/4$ and $6t - 1 \ge 3/4$. Then $\tfrac{3}{4}\mu + 7\mu^2 \le 1/36$. At $\mu = 1/30$ the left side is $59/1800 > 1/36$. So $\mu < 1/30$.

**Use of Theorem 2.** Put $D_1 = 1/6 + 3\Psi/2$. Then $1/6 \le D_1 \le 5/24$. Let $D_0$ be any number with $D_1 < D_0 < 1/3$. We check the assumption of Theorem 2 for $D_0$. Let $s$ be a job with $D_0 < s \le (1-D_0)/2$. Then $s > 1/6 > \mu$, so $s \ge t$. Also $s \le 5/12 < 3/4 \le 6t-1$. So Lemma G gives

$$\Gamma(s) \le (s-\kappa)^2 + (6t-1)\mu + 7\mu^2 = (s-\kappa)^2 + \Psi - 16\tau^2 . \tag{20}$$

For fixed $s < 1/2$ the number $F(s)$ increases strictly with $D_0$: its derivative in $D_0$ is $2s$ for $s \le 1/3$ and $2s - 2(3s-1) = 2 - 4s$ for $s > 1/3$. Let $F_1(s)$ be the value of $F(s)$ with $D_1$ in place of $D_0$. So $F_1(s) < F(s)$. It is enough to show that the right side of (20) is at most $F_1(s)$ for $t \le s \le (1-D_1)/2$. Note that $1/3 - \kappa = 4\tau$ and $2D_1 - 1/3 = 3\Psi$.

*Let $t \le s \le 1/3$.* The difference $s(2D_1 - s) - (s-\kappa)^2 - \Psi + 16\tau^2$ is concave in $s$. At $s = 1/3$ it is $\Psi - 16\tau^2 - \Psi + 16\tau^2 = 0$. At $s = t$ we have $s - \kappa = 1 - 3t = 3\tau$ and $2D_1 - s = \tau + 3\Psi$, so it is

$$t(\tau + 3\Psi) - 9\tau^2 - \Psi + 16\tau^2 = t\tau + 7\tau^2 - (1-3t)\Psi = \tau(t + 7\tau - 3\Psi) \ge 0,$$

because $3\Psi \le 1/12 < t$. A concave function that is nonnegative at both ends of an interval is nonnegative on it. (If $t = 1/3$, the interval is one point.)

*Let $s = 1/3 + \zeta$ with $\zeta > 0$.* Then

$$F_1(s) = \left(\tfrac{1}{3} + \zeta\right)(3\Psi - \zeta) + 6\zeta\left(\tfrac{1}{6} + \zeta - \tfrac{3}{2}\Psi\right) = \Psi + \left(\tfrac{2}{3} - 6\Psi\right)\zeta + 5\zeta^2 .$$

The right side of (20) is $(4\tau + \zeta)^2 + \Psi - 16\tau^2 = \Psi + 8\tau\zeta + \zeta^2$. The difference is $\zeta(2/3 - 6\Psi - 8\tau) + 4\zeta^2$. This is positive, because $6\Psi + 8\tau \le 1/6 + 1/3 = 1/2$.

So $\Gamma(s) \le F_1(s) < F(s)$ for all these jobs $s$. Theorem 2 gives $X \le 1 + D_0$. This holds for every $D_0$ slightly above $D_1$. So $X \le 1 + D_1 = 7/6 + 3\Psi/2 \le 29/24$. ∎

**The two examples.** For $\mu = 1/100$ and $t = 3/10$ we get $\Psi = 16/900 + 0.008 + 0.0007 = 0.0264777\dots$ and $7/6 + 3\Psi/2 = 1.20638\dots < 1.2064$. For $\mu = 1/50$ and $t = 1/3$ we get $\Psi = 0.02 + 0.0028 = 0.0228$ and $7/6 + 3\Psi/2 = 1.20086\dots < 1.2009$.

## 8. Exact counterexamples to the two shortcuts

In this section the sizes are integers and $C$ is not scaled to 1. The cost of a schedule is the sum of $(C - \text{load})^2$ over the $m$ machines. The program [`check_examples.py`](check_examples.py) checks the job sets, the best makespans, the certificates and the resulting inequalities of all four examples with exact arithmetic. The remaining remarks are short hand calculations. The program uses only the Python standard library and finishes in about a second.

### How the lower bounds are proved

An upper bound for a least cost needs only one schedule. A lower bound has to cover all schedules. We use a *certificate*: a price $\pi(a)$ for each job size $a$ and one number $\pi_0$, such that for every collection $S$ of jobs of these sizes

$$\sum_{a \in S} \pi(a) + \pi_0 \le (C - \ell(S))^2 . \tag{21}$$

In any schedule, add (21) over the $m$ machines. The right sides add up to the cost. So every schedule costs at least the sum of the prices of all jobs plus $m\pi_0$.

The program checks (21) as follows. It allows any number of jobs of each size, which is more than needed. For each load $L$ it computes the largest total price of a collection with load $L$. It does this step by step, starting from $L = 0$. It compares this price with $(C-L)^2 - \pi_0$ for all $L$ up to a bound $L_0$. Larger loads need an argument. Let $\rho$ be the largest ratio of price to size, or 0 if this is negative. The price of a collection with load $L$ is at most $\rho L$. The program chooses $L_0$ such that $(L_0 - C)^2 \ge \rho L_0 + \pi_0$ and $2(L_0 - C) \ge \rho$. Beyond $L_0$ the square $(L-C)^2$ grows at least as fast as $\rho L$, so (21) holds there too.

### 8.1 Removing a job can lower the least cost

Each example gives a packing of the job set $A$ with makespan $C$, a schedule of $A$ without one job $p$, and a certificate for $A$. In all three cases the average load of $A$ is above $C - 1$, so $C$ is the best makespan of $A$. "4 x (11, 11, 20)" means four machines with these jobs.

**Example with $m = 24$, $C = 40$, $p = 11$.**

* Packing of $A$: 16 x (34, 6), 6 x (27, 11), 2 x (5, 5, 5, 5, 5, 5, 5, 5).
* Schedule of $A$ without one job 11: 16 x (34, 5), 6 x (27, 6, 6), 1 x (11, 11, 11, 6), 1 x (11, 11, 6, 6, 6). There are 23 machines of load 39 and one of load 40. The cost is 23.
* Prices for the sizes 34, 27, 11, 6, 5: 8, 9, 3, 0, 1. The number $\pi_0$ is $-8$. The bound is $216 - 24 \cdot 8 = 24$.

So $G(A) \ge 24 > 23 \ge G(A \setminus \lbrace p \rbrace)$. The packing itself has cost $6 \cdot 2^2 = 24$, so $G(A) = 24$.

**Example with $m = 23$, $C = 43$, $p = 10$.**

* Packing of $A$: 3 x (20, 20), 8 x (11, 32), 9 x (10, 33), 3 x (8, 8, 9, 9, 9).
* Schedule of $A$ without one job 10: 4 x (11, 11, 20), 8 x (10, 32), 9 x (9, 33), 2 x (8, 8, 8, 20). There are 21 machines of load 42 and two of load 44. The cost is 23.
* Prices for the sizes 8, 9, 10, 11, 20, 32, 33: 0, 2, 1, 0, 8, 7, 6. The number $\pi_0$ is $-7$. The bound is $185 - 23 \cdot 7 = 24$.

So $G(A) \ge 24 > 23 \ge G(A \setminus \lbrace p \rbrace)$.

**Example with $m = 42$, $C = 60$, $p = 20 = C/3$.**

* Packing of $A$: 11 x (29, 29), 7 x (20, 20, 20), 4 x (6, 9, 9, 9, 9, 9, 9), 20 x (6, 6, 9, 39).
* Schedule of $A$ without one job 20: 20 x (20, 39), 22 x (6, 6, 9, 9, 29). All loads are 59. The cost is 42.
* Prices for the sizes 6, 9, 20, 29, 39: 0, 1, 2, 5, 5. The number $\pi_0$ is $-6$. The bound is $296 - 42 \cdot 6 = 44$.

So $G(A) \ge 44 > 42 \ge G(A \setminus \lbrace p \rbrace)$.

None of these three instances is a counterexample to $7/6$. The packings of $A$ have cost 27 ($m = 23$), 24 ($m = 24$) and 44 ($m = 42$). So in a least-squares schedule of $A$ no load is above $43 + \sqrt{27} < 48.2$, $40 + \sqrt{24} < 44.9$ or $60 + \sqrt{44} < 66.7$. In all three cases the ratio is below $1.13$.

The third example also shows a limit of Theorem 2. For $D_0 = 1/6$ we have $F(1/3) = 0$, but here $\Gamma(1/3) \ge 2/60^2 > 0$ in the scale $C = 1$. The assumption of Theorem 2 then forces $D_0 > 67/400 = 0.1675$ for this instance. So a bound on the gaps that holds for all instances cannot give $7/6$ through Theorem 2. This does not say that the instance has a large makespan ratio.

### 8.2 The makespan can exceed $C + p/2$

**Example with $m = 20$, $C = 540$, $p = 81$.**

* Packing: 1 x (500), 5 x (261, 261), 2 x (108, 108, 108, 108, 108), 3 x (81, 153, 153, 153), 9 x (81, 81, 81, 297). The loads are 500, 522, 540, 540, 540.
* Another schedule of the same jobs: 1 x (500, 81), 9 x (81, 153, 297), 10 x (81, 81, 108, 261). The loads are 581, 531, 531. The cost is $41^2 + 19 \cdot 9^2 = 3220$.
* Prices for the sizes 81, 108, 153, 261, 297, 500: 81, 162, 243, 567, 567, 2410. The number $\pi_0$ is $-810$. The bound is $19420 - 20 \cdot 810 = 3220$.

So the second schedule is a least-squares schedule. Its busiest machine has load $X = 581$ and contains a job $p = 81$. But $C + p/2 = 580.5 < 581$.

*The best makespan is 540.* Suppose a schedule has makespan below 540. Then the job 500 is alone, because $500 + 81 > 540$. All other sizes are multiples of 9, so the other 19 loads are at most 531. But the other jobs have total size $10170 > 19 \cdot 531 = 10089$.

The ratio here is $581/540 < 1.08$. So this is far from a counterexample to $7/6$.

## 9. What was checked, and how

**Lean.** The file [`lean/LemmaK.lean`](lean/LemmaK.lean) contains formal proofs of Lemma K (`lemmaK`), of Theorem 1 (`theorem1`) and of its two special cases (`theorem1_seven_sixths`, `theorem1_29_24`). The file [`lean/Check.lean`](lean/Check.lean) states them again with separate copies of all definitions and prints the axioms used. These are only the standard ones: `propext`, `Classical.choice`, `Quot.sound`. Both files compile with Lean 4.37.1 and Mathlib v4.37.1. To repeat this, install [elan](https://github.com/leanprover/elan) and run `lake exe cache get` and `lake build` in the folder `lean`. This downloads several gigabytes of Lean and Mathlib. The formal statements do not scale $C$ to 1.

**Examples.** Run `python -I check_examples.py`. The last line should be `All examples verified.`

**Everything else.** Theorem A, Theorem 2, Lemma G and Theorem Q have only the written proofs above. AI referees re-derived the arguments line by line from the working notes on which this text is based, and tested the constructions on random instances. AI proofreaders then checked this text. The tests support the lemmas but do not prove them. No human expert has checked them.

## 10. Credits

* Akaki Mamageishvili and Paolo Penna found the family with ratio tending to $7/6$ and proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). It is not used here.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) explains why bounded exchanges cannot give $7/6$ in general.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
