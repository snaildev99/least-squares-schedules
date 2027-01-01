# Least-squares schedules: two jobs on the busiest machine, the smaller one between 3/10 and 1/3

**Status.** This note, its proofs and its code were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99). They were checked by AI referees only and are **not peer reviewed**. The theorems are computer-assisted: a part of their proof is a finite list of inequalities in a few real variables, which a small exact program proves. Nothing in this note is formally proved in Lean.

**The 7/6 question is still open.** This note proves $7/6$ for some busiest machines with exactly two jobs, for every number of machines. It does not prove $7/6$ for all instances, and it gives no new bound for all instances.

This is a sequel to [PROOF.md](PROOF.md), which we call *the first note*. The question, its history and the definitions are explained there. We also use the chain of [SMALL_JOBS.md](SMALL_JOBS.md), two results of [TWO_JOBS.md](TWO_JOBS.md) and one lemma of [BIG_JOBS.md](BIG_JOBS.md). They are stated again in sections 2 and 4. Theorem Z1 of [THIRD_JOB.md](THIRD_JOB.md) treats the single value $C/3$ of the smaller job in a similar way.

## 1. Results

Finitely many jobs are put on $m$ identical machines. The *load* of a machine is the total size of its jobs, and the *makespan* of a schedule is its largest load. $C$ is the best (smallest possible) makespan. $x$ is a *least-squares schedule*, that is, a schedule whose sum of squared loads is as small as possible. $X$ is the makespan of $x$. The conjecture is $X \le 7C/6$.

All results hold for every number $m$ of machines and for all positive real job sizes.

### The easiest statement

**Theorem N1 (computer-assisted).** Suppose that a machine of load $X$ in $x$ has exactly two jobs, that the smaller one has a size between $3C/10$ and $C/3$ (both included), and that some machine has load at most $11C/12$ in $x$. Then $X \le 7C/6$.

There is no condition on any other job. The other machines may have any number of jobs of any sizes. The simplest argument gives only $X \le 5C/4$ under these conditions: moving the smaller job to a machine of least load does not help, so $X - C/3 \le 11C/12$.

**What it means.** For these busiest machines a ratio above $7/6$ is possible only if *every* machine is nearly full. This is the situation in the family of Mamageishvili and Penna with ratio tending to $7/6$ (section 2 of the first note). There $C = 3k$ for an odd number $k \ge 3$, the busiest machine has two jobs, the smaller one is $k = C/3$, and all other machines have load $3k - 1 = C - 1$. So for $k \ge 5$ all loads are above $11C/12$, and Theorem N1 says nothing about this family. The family itself is covered by other theorems: by Theorem 1 of the first note, because $C/3$ is the smallest job of the instance, and by Theorem Z2 of [THIRD_JOB.md](THIRD_JOB.md).

### Any least load

**Theorem N2 (computer-assisted).** Suppose that a machine of load $X$ in $x$ has exactly two jobs, and that the smaller one has a size between $3C/10$ and $C/3$ (both included). Let $t$ be the least load of $x$. Then

$$X \le \max\left(\tfrac{7}{6}\ C,\ \tfrac{14}{11}\ t\right) .$$

If $t \le 11C/12$, then $14t/11 \le 7C/6$. So Theorem N1 is a part of Theorem N2.

**What it says about a counterexample.** Suppose $X > 7C/6$, and a busiest machine has exactly two jobs, the smaller one between $3C/10$ and $C/3$. Then every machine has load at least $11X/14$. This is more than $11C/12$. So all loads lie between $11X/14$ and $X$.

For example, if some machine has load at most $14C/15$, then $X \le 196C/165 < 1.188\ C$.

### The idea of the proof

Suppose that Theorem N2 is false, and let $h \ge p$ be the two jobs on the busiest machine. We take $p$ off this machine and put it on a machine with two other large jobs. To make room there, we pass large jobs along a chain of machines, each time a somewhat smaller one. The existence of this chain follows by counting: all jobs also fit into the machines of a best schedule. The jobs smaller than $p$ on these machines are in the way. We leave them where they are, or we put some of them next to $h$, on a machine of least load or on another machine. We show that one of these rearrangements makes the sum of squares smaller, which is impossible. Which one it is depends on the sizes. Sections 2 to 7 reduce this to inequalities in a few real variables, and the program of section 8 proves them.

### What is new, and what is not

* *With Theorem Z1 of [THIRD_JOB.md](THIRD_JOB.md).* Theorem Z1 is the special case of Theorem N1 in which the smaller job is exactly $C/3$. It is proved there by hand. The new part is the range from $3C/10$ to $C/3$, and the bound $14t/11$ for higher loads.
* *With Theorems Z2 and Z3 of THIRD_JOB.md and Theorem 6 of [SHARP_SMALL_JOBS.md](SHARP_SMALL_JOBS.md).* These give $7/6$ for the smaller job $C/3$ (Theorem Z2) or for the same range as here (Theorems Z3 and 6), and for all loads. But they need a gap in the job sizes. For example, Theorem 6 assumes that no job lies strictly between $C/30$ and the smallest job of the busiest machine. Theorems N1 and N2 have no such condition. In return they need a condition on the least load, or give a weaker number.
* *With Theorem H of [TWO_JOBS.md](TWO_JOBS.md) and Theorem U1 of [TWO_JOBS_MORE.md](TWO_JOBS_MORE.md).* These give $7/6$ for two jobs $h \ge p$ with $p \le C/3$ and some load at most $11C/12$ (Theorem H) or $23C/24$ (Theorem U1). They assume that some best schedule has no machine with three jobs of size at least $p$. Theorem N1 drops this last condition, but it needs $p \ge 3C/10$.
* *With Theorem Y of [MEDIUM_JOBS.md](MEDIUM_JOBS.md).* Theorem Y gives $X < 1.205\ C$ for two jobs with $2C/7 < p \le C/3$ and no other condition. Theorem N2 is better only if the least load is below about $0.9467\ C$.
* *With the anonymous preprint.* An anonymous, computer-assisted preprint that is not peer reviewed ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)) gives $X \le 29C/24 = 1.20833\dots C$ for all instances. We have not checked it and do not use it. Our number $7/6 = 1.1666\dots$ is smaller, but it holds only under our conditions. The bound $14t/11$ is smaller than $29C/24$ only if $t < 319C/336 = 0.9494\dots C$.

### What is not proved

* Nothing here says anything about a smaller job above $C/3$ or below $3C/10$.
* If all loads are close to $C$, Theorem N2 gives only a number near $14/11 = 1.2727\dots$, which is weaker than the bounds named above.
* We do not claim that the numbers $3/10$, $11/12$ and $14/11$ are best possible. They are the limits of this proof.

## 2. Notation and facts used

We write a job and its size with the same letter. For a set $Z$ of jobs, $\ell(Z)$ is its total size. The machines of $x$ are called *columns*. We identify a column with the set of its jobs.

We assume $X > C$, because otherwise there is nothing to prove. Let $P = \lbrace h, p \rbrace$ with $h \ge p$ be a column of load $X$ with exactly two jobs, and let $t$ be the least load of $x$. The total size is at most $mC$ and one load is above $C$, so $t < C$.

**The bin size.** We fix a number $B$ with $C \le B < X$. There is a schedule of all jobs with all loads at most $B$, for example every best schedule. We fix one and call its machines *bins*. The proof never uses that $B$ is the best makespan. We will choose $B$ in section 3, and this choice is an important part of the proof.

The *deviation* of a machine is its load minus $B$. The number of machines and the total size do not change when we rearrange jobs. So the sum of the squares of the deviations and the sum of the squares of the loads change by the same amount. We call this amount the *change* of a rearrangement. A rearrangement of $x$ never has a negative change. We put

$$D = X - B > 0, \qquad \lambda = p - D, \qquad d = B - t > 0 .$$

So $h = X - p = B - \lambda$.

**Two facts about columns.** Let $T$ be a column other than $P$, and let $Z \subseteq T$. Then

$$\text{if } \ell(Z) < p , \text{ then } \ell(T) - \ell(Z) \ge h ; \tag{301}$$

$$\text{every job of a column of deviation } e \text{ has size at least } e + d . \tag{302}$$

Fact (301) is (2) in section 2 of TWO_JOBS.md for the part $\lbrace p \rbrace$ of $P$, and (302) is (3) there. The number $e + d$ is the load minus $t$. So both are statements about loads, and the value of $B$ does not matter. Fact (302) also holds for $P$. It gives $p \ge D + d$, so $\lambda \ge d > 0$ and $h < B$.

**Pad Lemma.** Add one machine and one job of size $B$, and let the new job be alone on the new machine. If the old schedule is a least-squares schedule, then so is the new one.

This is Lemma 2 in section 4 of BIG_JOBS.md, where the bin size is 1. That section assumes that the smallest job on the busiest machine is larger than a third. But the proof of the lemma does not use this. It uses only that the total size of the old jobs is at most $mB$. So the lemma holds here, for every $B \ge C$.

We call such a new machine a *pad*. Its deviation is 0. We may add as many pads as we like.

**Cores and small jobs.** Jobs of size at least $p$ are called *cores*, and jobs smaller than $p$ are called *small*. A column other than $P$ is *exposed* if it has at most two cores, all smaller than $h$. (Here "at most two" includes "none".) The *hole* of a column is $B$ minus the total size of its cores. So if a column has hole $A$ and small jobs of total size $r$, its deviation is $r - A$.

**Theorem S of TWO_JOBS.md.** Suppose $X > 7C/6$, $p \le 2X/7$ and $t \le 11X/14$. Put $\Delta = X - t$. Then $\Delta \le p$, and for every column $T$ other than $P$:

* (i) $T$ has at most one job of size at least $\Delta$ and below $p$;
* (ii) $T$ has a job of size at least $h$ or at least two cores;
* (iii) if $T$ has a job $g$ with $p - \Delta < g < p$, then all its other jobs are at least $\Delta$.

**Corollary E1 of TWO_JOBS.md**, in the case that we need. In a column other than $P$, the jobs smaller than $\Delta$ have total size less than $p$.

## 3. The choice of the bin size

**Proposition N3.** Let $B \ge C$, let $X > 7B/6$ and $\tfrac{3}{10} B \le p \le \tfrac13 B$. Then neither of the following two conditions holds.

* (I) $t \le \tfrac{11}{12} B$.
* (II) $p = \tfrac{3}{10} B$, and $\tfrac{11}{12} B < t < B$, and $X > \tfrac{14}{11} t$.

*Theorem N2 follows.* Let $3C/10 \le p \le C/3$, and suppose $X > 7C/6$ and $X > 14t/11$. We choose $B$ in two different ways.

* *Let* $t \le 55p/18$. Put $B = \max(C, 12t/11)$. We have $12t/11 \le 10p/3$ and $C \le 10p/3$. So $B \le 10p/3$, that is, $p \ge 3B/10$. Also $p \le C/3 \le B/3$, and $t \le 11B/12$. Further $7B/6 = \max(7C/6, 14t/11) < X$. So (I) holds, which is impossible.
* *Let* $t > 55p/18$. Put $B = 10p/3$. So $B \ge C$ and $p = 3B/10$. Also $11B/12 = 55p/18 < t$, and $t < C \le B$. Further $X > 14t/11 > \tfrac{14}{11} \cdot \tfrac{11}{12} B = 7B/6$. So (II) holds, which is impossible. ∎

So for least loads above $11B/12$ we need only the single value $p = 3B/10$. This makes the proof much shorter: case (I) has one parameter, $p/B$, and case (II) has one parameter, $t/B$.

The rest of the note proves Proposition N3. We suppose that its assumptions and (I) or (II) hold, and we derive a contradiction.

### The unit and the parameters

We scale all sizes such that $p - B/6 = 1$. We define $\varepsilon$ by $B = 6 + 6\varepsilon$. Then

$$p = 2 + \varepsilon, \qquad B - 3p = 3\varepsilon, \qquad \frac{p}{B} = \frac{2 + \varepsilon}{6 + 6\varepsilon} .$$

The last number decreases from $1/3$ at $\varepsilon = 0$ to $3/10$ at $\varepsilon = 1/4$. So $0 \le \varepsilon \le 1/4$. Now we define two numbers $\zeta \ge 0$ and $\delta$ as follows.

* In case (I) let $\zeta = 0$ and $\delta = \tfrac12(1+\varepsilon)$.
* In case (II) we have $\varepsilon = \tfrac14$. Let $\delta = d$, and define $\zeta$ by $d = \tfrac12(1+\varepsilon) - \tfrac{11}{14}\zeta$.

As $B/12 = \tfrac12(1+\varepsilon)$, case (I) means $d \ge \delta$. In case (II) we have $0 < d < \tfrac12(1+\varepsilon) = \tfrac58$, so $0 < \zeta < \tfrac{35}{44}$. So in both cases

$$d \ge \delta = \tfrac12(1+\varepsilon) - \tfrac{11}{14}\zeta \ge 0, \qquad D > D_0, \quad \text{where } D_0 = 1 + \varepsilon + \zeta . \tag{303}$$

*Proof of* $D > D_0$. In case (I) $X > 7B/6 = B + 1 + \varepsilon$. In case (II) $X > \tfrac{14}{11}(B - d)$, and

$$\tfrac{14}{11}(B - d) - B = \tfrac{1}{11}(3B - 14d) = \tfrac{1}{11}\left(18(1+\varepsilon) - 7(1+\varepsilon) + 11\zeta\right) = 1 + \varepsilon + \zeta .$$

This proves (303). ∎

We speak of two *families* of parameters: family I with $\zeta = 0$ and $0 \le \varepsilon \le \tfrac14$, and family II with $\varepsilon = \tfrac14$ and $0 \le \zeta \le \tfrac{35}{44}$. We often use

$$\lambda = p - D < p - D_0 = 1 - \zeta, \qquad 1 - \zeta - \delta = \tfrac12(1 - \varepsilon) - \tfrac{3}{14}\zeta > 0 . \tag{304}$$

The last number is positive, because it is at least $\tfrac38$ in family I and at least $\tfrac38 - \tfrac{15}{88}$ in family II.

### Why it is enough to compute with the smallest possible D

In all our rearrangements the job $h$ stays on its machine, the job $p$ goes to another machine, and some small jobs of total size $s$ are put on the machine of $h$. So the change is

$$(\text{a number that does not depend on } D) + (s + D - p)^2 - D^2 ,$$

if we keep the sizes of all jobs except $h = B + D - p$ fixed. If $s < p$, this is strictly decreasing in $D$, because its derivative is $2(s - p)$. As $D_0 < D$, we get the following rule.

**(305)** Let $s < p$. Compute the change with $D_0$ in place of $D$. If the result is at most 0, then the true change is negative, which is impossible.

If a weighted mean of such results is at most 0, then one of them is at most 0. So this is impossible, too. All facts about the columns that we use (the sizes of cores, of holes and of sets of small jobs) are facts about the true schedule $x$ with the true $D$.

## 4. The chain

### 4.1 Small jobs in one column

**(306)** *The small jobs of every column other than* $P$ *have total size less than* $p$.

*Proof.* Theorem S applies. Indeed $X > 7B/6 \ge 7C/6$ and $p \le B/3 < 2X/7$. In case (I) $t \le \tfrac{11}{12}B < \tfrac{11}{14}X$, and in case (II) $t < \tfrac{11}{14}X$ is assumed. So $\Delta = X - t \ge \tfrac{3}{14}X > \tfrac14 B$. As $p \le B/3$, we have $p < 2\Delta$, that is, $p - \Delta < \Delta$. So if a column has a small job of size at least $\Delta$, then by (iii) and (i) it has no other small job, and the claim is clear. Otherwise all its small jobs are smaller than $\Delta$, and Corollary E1 gives the claim. ∎

**(307)** *Every exposed column has a hole* $A \le \lambda < 1 - \zeta$. *If it has small jobs, of total size* $r > 0$, *then* $A \ge d \ge \delta$. *If it has at least two small jobs, then* $r \le 1 - \varepsilon$.

*Proof.* By (306) and (301) the cores have total size at least $h = B - \lambda$. So $A \le \lambda$. The deviation is $r - A$. By (302) every small job is at least $r - A + d$. If there is one, then $r \ge r - A + d$, that is, $A \ge d$. If there are two, then $r \ge 2(r - A + d)$, so

$$r \le 2(A - d) \le 2(1 - \zeta - \delta) = 1 - \varepsilon - \tfrac37 \zeta \le 1 - \varepsilon .$$

This proves (307). ∎

### 4.2 Positions and the Chain Lemma

The *position* of a core of size $2 + 4\varepsilon + y$ is the number $y$. So the size $B - 2p = 2 + 4\varepsilon$ has position 0, the size $p$ has position $-3\varepsilon$, and the size $B/2$ has position $1 - \varepsilon$. All cores have positions of at least $-3\varepsilon$. A column with exactly two cores, at positions $y$ and $y'$, has the hole $2 - 2\varepsilon - y - y'$.

The next lemma is Lemma C of SMALL_JOBS.md (section 5 there) for a column $P$ with two jobs, together with a bound for the small jobs. This bound, the last item, is the part that needs a new proof.

**Lemma N4 (chain with short bundles).** There is a column $T_0 \ne P$ with exactly two cores, at positions $z_1 \ge z_2$, where $-\varepsilon \le z_2 \le z_1 \le 1 - \varepsilon$. For $i = 1$ and for $i = 2$ there is a finite list of columns, called the *rows* of *branch* $i$, with the following properties. Let $N \ge 0$ be the number of rows of the branch, and let $b_0 = z_i$.

* Row $k$ has exactly two cores, for $1 \le k \le N$. One of them is called its *outgoing* core. Let $b_k$ be the position of the outgoing core.
* We have $b_0 > b_1 > \dots > b_N$ and $-3\varepsilon \le b_N \le 0$. If $N \ge 1$, then $b_{N-1} > 0$. So $N = 0$ means $z_i \le 0$.
* The *own step* $b_{k-1} - b_k$ and the hole $A_k$ of row $k$ satisfy $0 < b_{k-1} - b_k \le A_k \le \lambda$. The hole $a = 2 - 2\varepsilon - z_1 - z_2$ of $T_0$ satisfies $0 \le a \le \lambda$.
* $T_0$ and the rows of both branches are all different, they are exposed, and none of them is $P$.
* The small jobs of row $k$ have total size at most $\max(1 + 2\varepsilon,\ 2 - 2\varepsilon - 2b_{k-1})$.

*Proof.* We repeat the construction in the proof of Lemma C of SMALL_JOBS.md with other weights. Let $0 < \tau \le 1 - \varepsilon$, and put

$$\theta = 2 + 4\varepsilon + \tau, \qquad \rho = \max\left(1 + \tfrac12\varepsilon,\ 2 - 2\varepsilon - 2\tau,\ 3\varepsilon + \tau\right) .$$

So $\theta$ is the core size with position $\tau$, and $p < \theta \le B/2$. Every job gets a weight that depends only on its size:

| job | weight |
|---|---|
| small, at most $\rho$ | 0 |
| small, above $\rho$ | 1 |
| core below $\theta$ | 2 |
| core from $\theta$ to $B - \theta$ | 3 |
| core above $B - \theta$, at most $B - p$ | 4 |
| core above $B - p$, below $h$ | 5 |
| core of size at least $h$ | 6 |

Note that $h = B - p + D > B - p$. We call a small job *counted* if it is larger than $\rho$. We use

$$p = 2 + \varepsilon \le 2\rho, \qquad B - 2\theta = 2 - 2\varepsilon - 2\tau \le \rho, \qquad \theta - p = 3\varepsilon + \tau \le \rho, \qquad \theta = p + (\theta - p) \le 3\rho .$$

*Every bin has weight at most 6.* Its load is at most $B$. Let $u$ be the largest core of the bin. We say how much room is left beside the cores that are named.

* $u \ge h$: at most $B - h = \lambda < 1$ is left. So there is no other core and no counted job. The weight is 6.
* $B - p < u < h$: less than $p \le 2\rho$ is left. So there is no other core and at most one counted job. The weight is at most $5 + 1$.
* $B - \theta < u \le B - p$: less than $\theta$ is left. If there is another core, it is smaller than $\theta$, and less than $\theta - p \le \rho$ is left for other jobs. Here $\theta - p \le 1 + 2\varepsilon < p$. So there is no third core and no counted job, and the weight is $4 + 2$. If there is no other core, there are at most two counted jobs, because $\theta \le 3\rho$. The weight is at most $4 + 2$.
* $\theta \le u \le B - \theta$, and another core is at least $\theta$: at most $B - 2\theta \le \rho$ is left, and $B - 2\theta < 2 \le p$. So there is no third core and no counted job. The weight is $3 + 3$.
* $\theta \le u \le B - \theta$, and there is another core, but no other one is at least $\theta$: at most $B - \theta - p = 2 + \varepsilon - \tau < p \le 2\rho$ is left. So there is no third core and at most one counted job. The weight is at most $3 + 2 + 1$.
* $\theta \le u \le B - \theta$, and there is no other core: at most $B - \theta = 4 + 2\varepsilon - \tau < 2p \le 4\rho$ is left. So there are at most three counted jobs. The weight is at most $3 + 3$.
* $u < \theta$: there are at most three cores, because $4p = 8 + 4\varepsilon > B$. With three cores at most $B - 3p = 3\varepsilon \le \rho$ is left, so no job is counted, and the weight is 6. With two cores at most $B - 2p = 2 + 4\varepsilon \le 3 \le 3\rho$ is left, so at most two jobs are counted, and the weight is at most 6. With one core at most $B - p = 4 + 5\varepsilon \le 5 + \tfrac52\varepsilon \le 5\rho$ is left, so at most four jobs are counted, and the weight is at most 6.
* There is no core: $B = 6 + 6\varepsilon \le 7 + \tfrac72\varepsilon \le 7\rho$. So at most six jobs are counted, and the weight is at most 6.

So all jobs together weigh at most $6m$. The job $p$ weighs 2, and $h$ weighs 6. Call 6 minus the weight of a column its *deficit*, and call a column *deficient* if its deficit is positive. The $m - 1$ columns other than $P$ have total weight at most $6m - 8$. So their deficits add up to at least 2.

*Which columns are deficient?* By (ii) of Theorem S a column other than $P$ has a job of size at least $h$ or at least two cores. A job of size at least $h$ weighs 6, and three cores weigh at least 6. So a deficient column has exactly two cores $g \le g'$, both smaller than $h$. It is exposed. If $g \ge \theta$, the cores weigh at least 6. If $g' > B - \theta$, they weigh at least $2 + 4$. So $g < \theta$ and $g' \le B - \theta$. If moreover $g' \ge \theta$, the cores weigh 5. Then the column has no counted job, and its deficit is 1.

*Start.* Take $\tau = 1 - \varepsilon$, so $\theta = B/2$. There is a deficient column, so there are columns other than $P$ with exactly two cores, both at most $B/2$. Among all such columns let $T_0$ be one whose larger core is as small as possible. Let $z_1 \ge z_2$ be the positions of its cores. We call these two jobs *loose*, and we call $T_0$ *used*. As $B/2 < B - p < h$, the column $T_0$ is exposed. So $0 \le a \le \lambda < 1$ by (307). Hence $z_2 = 2 - 2\varepsilon - a - z_1 \ge 2 - 2\varepsilon - 1 - (1 - \varepsilon) = -\varepsilon$.

*Steps.* Let $\tau$ be the position of the larger loose job at the present moment. If $\tau \le 0$, we stop. Otherwise we take the weights for this $\tau$. The larger loose job never grows, as we will see. So by the choice of $T_0$ no column other than $P$ has exactly two cores that are both smaller than $\theta$. So every deficit is at most 1, and at least two columns are deficient.

*At most one used column is deficient.* When a row was used, one of its cores became loose. Its other core was at least the larger loose job of that moment, as we will see, so it is at least $\theta$. For $T_0$ the larger core is at least $\theta$. So a used column can be deficient only if the core that became loose (for $T_0$: the smaller core) is smaller than $\theta$. If this core is not loose any more, it was replaced at a moment when it was the larger loose job, so it is at least $\theta$. So it is still loose, and it is smaller than the larger loose job. So it is the smaller loose job. Only one column contains this job in $x$.

So there is an unused deficient column $T$. It has two cores $g < \theta \le g' \le B - \theta$ and no counted job. We use $T$ as the next row of the branch to which the larger loose job belongs. This job is replaced by $g$, the outgoing core of $T$. The larger loose job has not grown. The hole of $T$ is $B - g - g' \ge \theta - g$, and $\theta - g$ is the own step of $T$. As $T$ is exposed, the hole is at most $\lambda$. Every step uses a new column, so the process stops. At the end both loose jobs have positions of at most 0. A loose job is replaced only while its position is positive.

*The small jobs of the new row.* If $T$ has at most one small job, this job is not counted, so the total is at most $\rho$. If $T$ has at least two small jobs, the total is at most $1 - \varepsilon \le \rho$ by (307). Here $\tau = b_{k-1}$ is the position before the row. As $1 + \tfrac12\varepsilon \le 1 + 2\varepsilon$ and $3\varepsilon + \tau \le 1 + 2\varepsilon$, we have $\rho \le \max(1 + 2\varepsilon,\ 2 - 2\varepsilon - 2\tau)$. ∎

From now on we use such a chain. We call the set of all small jobs of $T_0$ or of a row its *bundle*. A bundle is always moved as a whole, like one job, and we use the same letter for a bundle and its size. By (306) every bundle is smaller than $p = 2 + \varepsilon$. A row with a nonempty bundle is called *heavy*, and a row without small jobs is called *free*.

**Row data.** For a row let $b$ be the position of its outgoing core, $A$ its hole and $r \ge 0$ its bundle. The position before the row is positive and larger than $b$, and the own step is at most $A$. So

$$-3\varepsilon \le b, \qquad \max(0, -b) \le A < 1 - \zeta, \qquad 0 \le r \le \max\left(1 + 2\varepsilon,\ 2 - 2\varepsilon - 2\max(b, 0)\right) \le 2 - 2\varepsilon . \tag{308}$$

The last inequality uses $\varepsilon \le \tfrac14$. If the row is heavy, then also $A \ge d \ge \delta$ by (307).

### 4.3 Moving along the chain

Take $p$ off $P$, and take the two cores off $T_0$. They are now *loose*. Let the present loose job of a branch be at the position $b_k$, and let $n > k$. *Giving* it *to row* $n$ means: row $n$ receives this job and gives away its outgoing core, which is now the loose job of the branch. We call this a *jump* of length $S = b_k - b_n$ onto row $n$. The rows between are skipped and stay as they are. If all small jobs stay on row $n$, its deviation grows by $S$. For $k = n - 1$ the length is the own step.

We can move along each of the two branches independently and stop at any time. At the end let $y_1$ and $y_2$ be the positions of the two loose jobs. We put these jobs and $p$ on the machine of $T_0$ and call this machine the *triple*. Its deviation is $y_1 + y_2 + 3\varepsilon$. The bundle of $T_0$ must be placed elsewhere. The job $h$ stays on its machine. We call it *the machine of* $h$. Later we may put one bundle on it.

If all rows of branch $i$ have been used or skipped and the last one is used, or if the branch has no rows, the final position is $-\beta_i$ with $0 \le \beta_i \le 3\varepsilon$. We say that the branch goes *to its end*. The number $\beta_i$ depends only on the branch.

## 5. Costs

All changes are computed with $D_0$ in place of $D$. In each rearrangement at most one bundle goes to the machine of $h$. It is smaller than $p$. So by (305) it is enough to find in every case a rearrangement, or a weighted mean of rearrangements, with a value of at most 0.

Let $L$ be a column of least load. So its deviation is $-d$, and $L \ne P$. We call it the *light column*.

**The constant part.** Before, $P$ has the deviation $D_0$. Afterwards the machine of $h$ has the deviation $D_0 - p = -(1 - \zeta)$, before a bundle is put on it. Put

$$q(y) = y^2 + 6\varepsilon y, \qquad \sigma = 2\varepsilon - 8\varepsilon^2 \ge 0, \qquad Q(y) = q(y) - \sigma, \qquad \gamma = 2\zeta(2 + \varepsilon) .$$

Then $P$, the machine of $h$ and the triple contribute, for $y = y_1 + y_2$,

$$(1-\zeta)^2 + (y + 3\varepsilon)^2 - D_0^2 = Q(y) - \gamma .$$

Indeed $(1-\zeta)^2 - D_0^2 = (1 - \zeta - D_0)(1 - \zeta + D_0) = -(\varepsilon + 2\zeta)(2 + \varepsilon) = -2\varepsilon - \varepsilon^2 - \gamma$.

The functions $q$ and $Q$ increase for $y \ge -3\varepsilon$.

**The first column.** Let $v \ge 0$ be the bundle of $T_0$. The old deviation of $T_0$ is $v - a$. So $T_0$ and the place of its bundle contribute the following.

* If $v$ goes to the machine of $h$, it is $-(v-a)^2 + (v - 1 + \zeta)^2 - (1-\zeta)^2 = -a^2 - 2v(1 - \zeta - a)$.
* If $v$ goes to $L$ (for $L \ne T_0$), it is $-(v-a)^2 + (v-d)^2 - d^2 \le -a^2 + 2v(a - \delta)$.
* If $v$ goes to a pad, it is $-(v-a)^2 + v^2 = -a^2 + 2va$.
* If $v = 0$, it is $-a^2$.

With the constant $-\gamma$ we get the three numbers

$$f_h = -a^2 - 2v(1 - \zeta - a) - \gamma, \qquad f_L = -a^2 + 2v(a - \delta) - \gamma, \qquad f_0 = -a^2 + 2va - \gamma . \tag{309}$$

**A heavy row.** Let a heavy row with data $(b, A, r)$ receive a loose job by a jump of length $S$. Put $Y = S^2 - 2SA$. The row and the place of its bundle change the sum of squares by at most

$$\kappa = Y + 2Sr, \qquad \eta = Y - 2r(1 - \zeta - A), \qquad \mu = Y + 2r(A - \delta), \qquad \pi = Y + 2rA , \tag{310}$$

if the bundle stays on the row ($\kappa$), goes to the machine of $h$ ($\eta$), goes to $L$ ($\mu$), or goes to a pad ($\pi$). For example, $\eta$ is $(S - A)^2 - (r - A)^2 + (r - 1 + \zeta)^2 - (1 - \zeta)^2$. For $\mu$ we used $d \ge \delta$. The column $L$ can receive a bundle only if it is not $T_0$ and is not used as a row in the same rearrangement, and it receives at most one bundle.

**A free row** that receives its own step $S \le A$ changes the sum of squares by $S^2 - 2SA \le -S^2 \le 0$.

**The light column as a row.** If $L$ is a row, we can jump onto it and leave its bundle there. Its deviation $-d$ becomes $S - d$. So the change is

$$S^2 - 2Sd \le S^2 - 2S\delta . \tag{311}$$

**End part.** If branch $i$ has a heavy row, let $R_i$ be the last one. The *end part* of branch $i$ is $R_i$ together with all rows after it. If the branch has no heavy row, its end part consists of all its rows. So all rows of the end part, except $R_i$, are free. *Running* branch $i$ means: jump from $z_i$ onto $R_i$, and then use the free rows after it one by one, up to the end. If there is no heavy row, running means using all rows one by one, and this costs at most 0. In both cases the final position is $-\beta_i$.

A row with $b < 0$ is the last row of its branch, and then $b = -\beta_i$.

**Functions for the end.** For $0 \le \beta \le 3\varepsilon$ put

$$w(\beta) = 2\beta(3\varepsilon - \beta) \ge 0, \qquad w_2(\beta) = \min\left(\beta(6\varepsilon - \beta),\ 8\varepsilon^2\right) \ge 0 ,$$

and put $w_2(\beta) = 0$ for $\beta < 0$. The function $w_2$ does not decrease for $\beta \le 3\varepsilon$. For $0 \le \beta, \beta' \le 3\varepsilon$ we have

$$q(-\beta - \beta') \le -w(\beta) - w(\beta') , \tag{312}$$

$$q(z - \beta) \le q(z) - w(\beta) \quad \text{for } z \ge 0 , \tag{313}$$

$$q(z - \beta) \le q(\max(z, 0)) - w_2(\beta) \quad \text{for } z \ge -\varepsilon . \tag{314}$$

*Proof.* (312) follows from $(\beta + \beta')^2 \le 2\beta^2 + 2\beta'^2$. For $z \ge 0$ we have $q(z - \beta) = q(z) - 2z\beta - \beta(6\varepsilon - \beta)$, and $\beta(6\varepsilon - \beta)$ is at least $w(\beta)$ and at least $w_2(\beta)$. This gives (313) and the first half of (314). Let $-\varepsilon \le z < 0$, and put $\beta'' = \beta - z$. Then $\beta \le \beta'' \le 4\varepsilon$ and $q(z - \beta) = -\beta''(6\varepsilon - \beta'')$. The function $\beta''(6\varepsilon - \beta'')$ is concave. So it takes its minimum on $[\beta, 4\varepsilon]$ at an end, and its value at $4\varepsilon$ is $8\varepsilon^2$. ∎

**The cases.** They are complete:

| sections | case |
|---|---|
| 6.1, 6.2, 6.3 | $v > 0$ and $L \ne T_0$, and $L$ is not in the end part of a branch |
| 6.1, 6.4 | $v > 0$ and $L \ne T_0$, and $L$ is in the end part of a branch |
| 6.5 | $L = T_0$ |
| 7.1, 7.2, 7.3 | $v = 0$ and $L \ne T_0$, and $L$ is not in the end part of a branch |
| 7.1, 7.2, 7.4 | $v = 0$ and $L \ne T_0$, and $L$ is in the end part of a branch |

## 6. The first column has a bundle, or it has the least load

If $v > 0$, then (307) for $T_0$ gives $\delta \le a \le 1 - \zeta$. If $L = T_0$, then $v - a = -d$. So $a = v + d \ge \delta$, and $0 \le v \le a - \delta$.

In sections 6.1 to 6.4 let $v > 0$ and $L \ne T_0$.

### 6.1 Going down to a middle level

Here $v$ goes to the machine of $h$, and the branches go down only to the level

$$c = \tfrac{7}{16}(1 - 4\varepsilon) \ge 0 .$$

Put $\bar r = 2 - 2\varepsilon - 2c = \tfrac98 + \tfrac32\varepsilon$. This is at least $1 + 2\varepsilon$, because $\varepsilon \le \tfrac14$. Put $\varphi(y) = 2y^2 + 6\varepsilon y$. Then $q(y_1 + y_2) \le \varphi(y_1) + \varphi(y_2)$. The function $\varphi$ is convex and $\varphi(-3\varepsilon) = 0 \le \varphi(c)$. So $\varphi(y) \le \varphi(c)$ for $-3\varepsilon \le y \le c$.

**The way of a branch.** A branch with $z_i \le c$ does not move. Let $z_i > c$. As $c \ge 0$, the branch has rows, and the last one has $b \le 0 \le c$. Let $W_i$ be its first row with $b \le c$. For all rows up to and including $W_i$ the position before the row is above $c$. So by Lemma N4 their bundles are at most $\max(1 + 2\varepsilon,\ 2 - 2\varepsilon - 2c) = \bar r$. If there is a heavy row among them, let $U_i$ be the last one. The *way* of branch $i$ is: jump from $z_i$ onto $U_i$, then use the free rows one by one up to $W_i$. If there is no heavy row among them, the way uses all rows up to $W_i$ one by one, and it costs at most 0.

Let $(b, A, r)$ be the data of $U_i$, and let $S = z_i - b$. If $U_i = W_i$, then $b \le c$, the final position is $b$, and $A$ is at least the own step, so $A \ge c - b$. Otherwise $b > c$, and the final position is between $-3\varepsilon$ and $c$. In both cases $\varphi$ at the final position is at most $\varphi(\min(b, c))$. Branch $i$ can also stay at $z_i$. So branch $i$ contributes, together with its share of $q(y_1 + y_2)$, at most

$$\kappa^\ast = \min\left(\varphi(z_i),\ Y + 2S\bar r + \varphi(\min(b,c))\right) \quad \text{if no bundle of the branch goes to } L ,$$

$$\mu^\ast = \min\left(\kappa^\ast,\ Y + 2\bar r(A - \delta) + \varphi(\min(b,c))\right) \quad \text{if } L \text{ may receive its bundle} .$$

For a number $\nu \in [0,1]$ we define a function $\Phi_\nu(z)$ as follows. For $z \le c$ let $\Phi_\nu(z) = \varphi(z)$. For $z > c$ let $\Phi_\nu(z)$ be the maximum of $\min(\varphi(z), \varphi(c))$ and of

$$\sup\ \left(\nu \kappa^\ast + (1 - \nu)\mu^\ast\right) , \qquad z_i \text{ replaced by } z,$$

over all $b$ and $A$ with $-3\varepsilon \le b \le z$ and $\delta \le A \le 1 - \zeta$ such that $b \ge c$ or $A \ge c - b$.

**If** $L$ **is not on the way of a branch,** we take the mean of two rearrangements. In the first one, with weight $\nu$, branch 1 contributes $\kappa^\ast$ and branch 2 contributes $\mu^\ast$. In the second one, with weight $1 - \nu$, it is the other way round. In each of them at most one bundle goes to $L$. So the mean is at most

$$f_h - \sigma + \Phi_\nu(z_1) + \Phi_{1-\nu}(z_2) .$$

**If** $L$ **is on the way of branch** $i$, let $j$ be the other branch. Here $L = U_i$, or $L$ is a free row that is used after $U_i$, or there is no $U_i$. So all rows after $L$ up to $W_i$ are free. We have two choices.

* Branch $i$ jumps from $z_i$ onto $L$, the bundle of $L$ stays there, and then the free rows up to $W_i$ are used. By (311) this contributes at most $S^2 - 2S\delta + \varphi(\min(b, c))$, where $b$ is the position of the outgoing core of $L$ and $S = z_i - b$. Or branch $i$ stays. Branch $j$ contributes $\kappa^\ast$.
* Branch $i$ stays, and branch $j$ contributes $\mu^\ast$.

Put $J(z) = \varphi(z)$ for $z \le c$, and for $z > c$

$$J(z) = \min\left(\varphi(z),\ \sup_{-3\varepsilon \le b \le z} \left(S^2 - 2S\delta + \varphi(\min(b, c))\right)\right), \qquad S = z - b .$$

Then one of the choices has a change of at most $f_h - \sigma + \Lambda_{ij}$, where

$$\Lambda_{ij} = \min\left(J(z_i) + \Phi_1(z_j),\ \varphi(z_i) + \Phi_0(z_j)\right) .$$

**Together.** Put

$$V = f_h - \sigma + \max\left(\min_{\nu \in \lbrace 0, 1/2, 1 \rbrace} \left(\Phi_\nu(z_1) + \Phi_{1-\nu}(z_2)\right),\ \Lambda_{12},\ \Lambda_{21}\right) .$$

So wherever $L$ is (but $L \ne T_0$), some rearrangement or some mean has a value of at most $V$.

### 6.2 The bundle goes to the light column

Let $L$ not be in an end part. Here $v$ goes to $L$. Consider two rearrangements. In the first one, with weight $\nu$, branch 1 runs and sends the bundle of $R_1$ to the machine of $h$. Branch 2 stays at $z_2$, or it runs and its bundle stays on $R_2$ or goes to a pad. In the second one, with weight $1 - \nu$, the branches change their roles.

By (312) and (313) we can split $q(y_1 + y_2)$: a branch that runs gets the share $-w(\beta_i)$, and a branch that stays at $z_i > 0$ gets the share $q(z_i)$. (It does not happen that both stay.) If $z_i \le 0$, the branch has no rows, its final position is $z_i = -\beta_i$, and its share is $-w(\beta_i) \le 0$.

Put $\Psi_\nu(z) = 0$ for $z \le 0$. For $z > 0$ let $\Psi_\nu(z)$ be the maximum of 0 and of

$$\sup\ \left(\nu(\eta - w(\beta)) + (1-\nu)\min\left(q(z),\ \kappa - w(\beta),\ \pi - w(\beta)\right)\right), \qquad \beta = \max(0, -b),$$

over all $b, A, r$ with $b \le z$ and $A \ge \delta$ that satisfy (308), where $A = 1 - \zeta$ is also allowed. Here $\eta, \kappa, \pi$ are the numbers (310) for $S = z - b$. If $b < 0$, then $\beta = \beta_i$. If $b \ge 0$, then $w(\beta) = 0$, and we use only $w(\beta_i) \ge 0$. The maximum with 0 covers a branch without a heavy row. So the mean is at most

$$f_L - \sigma + \Psi_\nu(z_1) + \Psi_{1-\nu}(z_2) .$$

We use this for $\nu \in \lbrace 0, \tfrac14, \tfrac12, \tfrac34, 1 \rbrace$.

### 6.3 One branch runs

Let $\lbrace i, j \rbrace = \lbrace 1, 2 \rbrace$, and let $L$ not be in the end part of branch $i$. (It may be anywhere in branch $j$.) Branch $i$ runs, and branch $j$ does not move. Suppose first that branch $i$ has a heavy row $R_i$, with data $(b, A, r)$, and let $S = z_i - b$. We use four rearrangements. In the table we leave out the common term $Q(z_j - \beta_i)$.

| name | $v$ goes to | $r$ goes to | change at most |
|---|---|---|---|
| $G_1$ | machine of $h$ | stays | $f_h + Y + 2Sr$ |
| $G_2$ | the row $R_i$ | machine of $h$ | $f_0 + 2v(S - A) + Y - 2r(1 - \zeta - A)$ |
| $G_3$ | machine of $h$ | $L$ | $f_h + Y + 2r(A - \delta)$ |
| $G_4$ | $L$ | machine of $h$ | $f_L + Y - 2r(1 - \zeta - A)$ |

For $G_2$: the row $R_i$ gets the deviation $S - A + v$, and $(S - A + v)^2 = (S - A)^2 + 2v(S - A) + v^2$. The four bounds satisfy

$$G_2 - G_1 = 2(v - r)(1 - \zeta + S - A), \qquad G_4 - G_3 = 2(v - r)(1 - \zeta - \delta) .$$

The last factors are at least 0. As functions of $r$ the bounds $G_1$ and $G_3$ do not decrease, and $G_2$ and $G_4$ do not increase. At $r = v$ we have $G_1 = G_2$ and $G_3 = G_4$. So, for every $r$, the smaller one of $G_1$ and $G_2$ is at most the value of $G_1$ at $r = v$, and the smaller one of $G_3$ and $G_4$ is at most the value of $G_3$ at $r = v$. So some rearrangement has a change of at most

$$f_h + Y + 2v\min(S, A - \delta) + Q(z_j - \beta_i) .$$

By (314) $Q(z_j - \beta_i) \le q(\max(z_j, 0)) - w_2(\beta_i) - \sigma$. We have $\beta_i \ge -b = S - z_i \ge S - 1 + \varepsilon$, and $S \le 1 - \varepsilon + 3\varepsilon$. So $w_2(\beta_i) \ge w_2(S - 1 + \varepsilon)$. Put

$$\Omega(v) = \sup\ \left(S^2 - 2SA + 2v\min(S, A - \delta) - w_2(S - 1 + \varepsilon)\right)$$

over $0 \le S \le 1 + 2\varepsilon$ and $\delta \le A \le 1 - \zeta$. So some rearrangement has a change of at most

$$f_h - \sigma + q(\max(z_j, 0)) + \Omega(v) . \tag{315}$$

If branch $i$ has no heavy row, or no row at all, send $v$ to the machine of $h$. Then the same bound holds, because $\Omega(v) \ge 0$ (take $S = 0$).

### 6.4 The light column in an end part

Now let $L$ be in the end part of branch $i$, and let $j$ be the other branch. So $z_i > 0$. We have five ways.

* The bound $V$ of section 6.1 still holds.
* The bound (315) holds with $i$ and $j$ exchanged: branch $j$ runs and branch $i$ stays. This gives $f_h - \sigma + q(z_i) + \Omega(v)$.
* Send $v$ to $L$, let branch $i$ stay, and let branch $j$ run with its bundle to the machine of $h$. As in section 6.2 this gives at most $f_L - \sigma + q(z_i) + \Psi_1(z_j)$.

For the other two ways we use that all rows after $L$ in its branch are free. So branch $i$ can jump from $z_i$ onto $L$, leave the bundle of $L$ there, and then use the free rows up to the end. Let $b$ be the position of the outgoing core of $L$, let $S = z_i - b$ and $\beta = \max(0, -b)$. The final position is $-\beta_i$ with $\beta_i \ge \beta$, and $\beta_i = \beta$ if $b < 0$.

* The bundle $v$ goes to the machine of $h$, and branch $j$ does not move. By (311) and (314) the change is at most

$$\Theta_1 = f_h - \sigma + S^2 - 2S\delta + q(\max(z_j, 0)) - w_2(\beta) .$$

* The bundle $v$ goes to $L$, too, and branch $j$ runs with its bundle to the machine of $h$. The deviation of $L$ is now $S + v - d$. We have $(S + v - d)^2 - d^2 - (v - a)^2 = -a^2 + 2v(S + a - d) + S^2 - 2Sd$. So with (312) the change is at most

$$\Theta_2 = -a^2 - \gamma - \sigma + 2v(S + a - \delta) + S^2 - 2S\delta - w(\beta) + \Psi_1(z_j) .$$

### 6.5 The first column has the least load

Here $L = T_0$ and $0 \le v \le a - \delta$. No bundle goes to $L$.

*First way.* We use the two rearrangements of section 6.2, but $v$ goes to a pad. The mean is at most $f_0 - \sigma + \Psi_\nu(z_1) + \Psi_{1-\nu}(z_2)$.

*Second way.* Branch $i$ runs and branch $j$ does not move, for $\lbrace i, j \rbrace = \lbrace 1, 2 \rbrace$. Let branch $i$ have a heavy row, with the same notation as in section 6.3. We use $G_1$ and $G_2$ from there, and

$$G_5 = f_h + Y + 2rA \qquad (v \text{ goes to the machine of } h, \text{ and } r \text{ goes to a pad}) .$$

The smaller one of $G_1$ and $G_2$ is at most $f_h + Y + 2vS$. Further

$$G_2 - G_5 = 2v(1 - \zeta + S - A) - 2r(1 - \zeta) .$$

This is 0 for $r = v(1 - \zeta + S - A)/(1 - \zeta)$. The bound $G_5$ does not decrease in $r$, and $G_2$ does not increase. So the smaller one of them is at most the common value at this $r$, which is $f_h + Y + 2v\tfrac{A}{1-\zeta}(1 - \zeta + S - A)$. Here

$$\frac{A}{1 - \zeta} \le A + \zeta , \quad \text{because} \quad A + \zeta - \frac{A}{1-\zeta} = \zeta\left(1 - \frac{A}{1-\zeta}\right) \ge 0 .$$

For $z > 0$ put

$$\Omega'(z, v) = \sup\ \left(S^2 - 2SA + 2v\min\left(S,\ (A + \zeta)(1 - \zeta + S - A)\right) - w_2(S - z)\right)$$

over $0 \le S \le z + 3\varepsilon$ and $\delta \le A \le 1 - \zeta$, and put $\Omega'(z, v) = 0$ for $z \le 0$. We have $\beta_i \ge S - z_i$. So, by (314), some rearrangement has a change of at most $f_h - \sigma + q(\max(z_j, 0)) + \Omega'(z_i, v)$. This also holds if branch $i$ has no heavy row or no row.

### 6.6 The inequalities

Let the following three statements hold for both families of parameters and for all $z_1, z_2$ with $-\varepsilon \le z_2 \le z_1 \le 1 - \varepsilon$ and $\delta \le a \le 1 - \zeta$, where $a = 2 - 2\varepsilon - z_1 - z_2$. Here $\nu$ runs over $0, \tfrac14, \tfrac12, \tfrac34, 1$.

**(M1)** For $0 \le v \le 2 + \varepsilon$, the smallest of these four numbers is negative:

$$V, \quad f_L - \sigma + \min_\nu\left(\Psi_\nu(z_1) + \Psi_{1-\nu}(z_2)\right), \quad f_h - \sigma + q(\max(z_1, 0)) + \Omega(v), \quad f_h - \sigma + q(\max(z_2, 0)) + \Omega(v) .$$

**(M2)** For $0 \le v \le 2 + \varepsilon$ and $\lbrace i, j \rbrace = \lbrace 1, 2 \rbrace$ with $z_i > 0$, the smallest of these four numbers is negative:

$$V, \quad f_L - \sigma + q(z_i) + \Psi_1(z_j), \quad f_h - \sigma + q(z_i) + \Omega(v), \quad \sup_{-3\varepsilon \le b \le z_i} \min(\Theta_1, \Theta_2) .$$

**(M3)** For $0 \le v \le a - \delta$, the smallest of these three numbers is negative:

$$f_0 - \sigma + \min_\nu\left(\Psi_\nu(z_1) + \Psi_{1-\nu}(z_2)\right), \quad f_h - \sigma + q(\max(z_2, 0)) + \Omega'(z_1, v), \quad f_h - \sigma + q(\max(z_1, 0)) + \Omega'(z_2, v) .$$

Then in all cases of section 6 some rearrangement or some mean has a negative value: by (M1) if $L$ is in no end part, by (M2) if $L$ is in the end part of branch $i$, and by (M3) if $L = T_0$. This is the contradiction that we want. The program proves (M1), (M2) and (M3), see section 8.

## 7. No bundle on the first column

Here $v = 0$ and $L \ne T_0$. So $T_0$ contributes $-a^2$. Put $\alpha_i = 1 - \varepsilon - z_i \ge 0$. Then $\alpha_1 + \alpha_2 = a$, and so $\alpha_1^2 + \alpha_2^2 \le a^2$. The idea is to let branch $i$ contribute at most $\alpha_i^2$.

### 7.1 The mean of two costs

**(316)** *For* $0 \le S \le 1 + \varepsilon$ *we have* $S^2 - 2S\delta \le \tfrac{11}{7}(1+\varepsilon)\zeta \le \tfrac12\gamma$.

*Proof.* As $2\delta = 1 + \varepsilon - \tfrac{11}{7}\zeta$, the left side is $S(S - 1 - \varepsilon) + \tfrac{11}{7}S\zeta$. This gives the first inequality. The second one holds because $\tfrac12\gamma = \zeta(2 + \varepsilon)$ and $\varepsilon \le \tfrac14$. ∎

Let a branch start at $z = 1 - \varepsilon - \alpha$ with $\alpha \ge 0$, and let it jump onto a heavy row with data $(b, A, r)$. So $S = z - b = 1 - \varepsilon - \alpha - b$. We call the row an *overshoot row* (for this jump) if

$$S > 1 + \varepsilon \quad \text{and} \quad A < \tfrac12 S .$$

If $S > 1 + \varepsilon$, then $b = -\beta$ with $\beta > 2\varepsilon + \alpha$. In particular $b < 0$, so the row is the last one of its branch.

**Lemma N5.** If the row is not an overshoot row, then

$$\tfrac12\left(\eta + \min(\kappa, \mu)\right) \le \alpha^2 + \tfrac12\gamma \qquad \text{and} \qquad \eta \le \tfrac{11}{7}(1+\varepsilon)\zeta \le \tfrac12\gamma .$$

*Proof.* *The second claim.* We have $\eta \le Y = S^2 - 2SA$. If $S \le 1 + \varepsilon$, use $A \ge \delta$ and (316). If $S > 1 + \varepsilon$, then $A \ge \tfrac12 S$ and $Y \le 0$.

*The first claim.* We use

$$\tfrac12(\eta + \mu) = S^2 - 2SA + r(2A - 1 + \zeta - \delta), \qquad \tfrac12(\eta + \kappa) = S^2 - 2SA + r(S + A - 1 + \zeta) .$$

We subtract $\tfrac12\gamma$ from one of them, and we call the result *the value*. We show that it is at most $\alpha^2$. Both formulas are linear in $A$. So it is enough to look at the two ends of an interval that contains $A$.

**First let** $S \ge \tfrac12$. We use $\tfrac12(\eta + \mu)$. If $S \le 1 + \varepsilon$, the interval is $[\delta, 1 - \zeta]$. If $S > 1 + \varepsilon$, it is $[\tfrac12 S, 1 - \zeta]$.

*The end* $A = \delta$, for $S \le 1 + \varepsilon$. The value is $S^2 - 2S\delta - r(1 - \zeta - \delta) - \tfrac12\gamma \le 0$ by (316) and (304).

*The end* $A = \tfrac12 S$, for $S > 1 + \varepsilon$. The value is $r(S - 1 + \zeta - \delta) - \tfrac12\gamma$. We have $S \le 1 + 2\varepsilon$. In family I the bracket is at most $2\varepsilon - \tfrac12(1+\varepsilon) < 0$. In family II the bracket is $S - \tfrac{13}{8} + \tfrac{25}{14}\zeta$, and $r \le \tfrac32$, and $\tfrac12\gamma = \tfrac94\zeta$. So it is enough that $\tfrac{75}{28}\zeta - \tfrac94\zeta = \tfrac37\zeta \le \tfrac32(\tfrac{13}{8} - S)$, that is, $\zeta \le \tfrac72(\tfrac{13}{8} - S)$. As $\tfrac12 S \le A \le 1 - \zeta$ for the given row, we have $\zeta \le 1 - \tfrac12 S$. And $1 - \tfrac12 S \le \tfrac72(\tfrac{13}{8} - S)$ holds for $S \le \tfrac{25}{16}$. Here $S \le \tfrac32$.

*The end* $A = 1 - \zeta$. By (304) the value is

$$\Xi + \zeta(2S - 2 - \varepsilon) - \tfrac{3}{14}\zeta r, \qquad \Xi = S^2 - 2S + \tfrac12(1-\varepsilon)r = (1 - S)^2 - 1 + \tfrac12(1-\varepsilon)r .$$

We first show $\Xi \le \alpha^2$. We have $1 - S = \alpha + \varepsilon + b$. By (308) one of the following holds.

* *Let* $b = -\beta \le 0$. Then $r \le 2 - 2\varepsilon$, so $\Xi - \alpha^2 \le 2\alpha(\varepsilon - \beta) + (\varepsilon - \beta)^2 - 2\varepsilon + \varepsilon^2$. If $\beta \ge \varepsilon$, this is at most $(\beta - \varepsilon)^2 - 2\varepsilon + \varepsilon^2 \le 5\varepsilon^2 - 2\varepsilon \le 0$. If $\beta < \varepsilon$, put $\omega = \varepsilon - \beta$. As $S \ge \tfrac12$, we have $\alpha \le \tfrac12 - \omega$. So the number is at most $\omega - \omega^2 - 2\varepsilon + \varepsilon^2 \le \varepsilon - \varepsilon^2 - 2\varepsilon + \varepsilon^2 = -\varepsilon \le 0$.
* *Let* $b > 0$ *and* $r \le 2 - 2\varepsilon - 2b$. Then $\tfrac12(1-\varepsilon)r \le (1-\varepsilon)^2 - b(1-\varepsilon)$. As $S \ge \tfrac12$, we have $\alpha \le \tfrac12 - \varepsilon - b$, so $2\alpha(\varepsilon + b) + (\varepsilon + b)^2 \le (\varepsilon + b) - (\varepsilon + b)^2$. So $\Xi - \alpha^2 \le (\varepsilon + b) - (\varepsilon + b)^2 - 2\varepsilon + \varepsilon^2 - b + \varepsilon b = -\varepsilon - \varepsilon b - b^2 \le 0$.
* *Let* $b > 0$ *and* $r \le 1 + 2\varepsilon$. Then $\tfrac12(1-\varepsilon)r \le \tfrac12(1 + \varepsilon - 2\varepsilon^2)$. In the same way $\Xi - \alpha^2 \le (\varepsilon + b) - (\varepsilon + b)^2 - \tfrac12 + \tfrac12\varepsilon - \varepsilon^2 \le -\tfrac14 + \tfrac12\varepsilon - \varepsilon^2 < 0$.

This settles family I. It also settles family II for $S \le 1 + \tfrac12\varepsilon$, because then $\zeta(2S - 2 - \varepsilon) \le 0$. There remains family II with $S > \tfrac98$. Here $\varepsilon = \tfrac14$ and $S = \tfrac34 - \alpha - b$, so $b = -\beta < 0$ with $\beta > \tfrac38 + \alpha$. The value does not decrease in $r$, because the coefficient of $r$ is $1 - \zeta - \delta > 0$. So we may take $r = 2 - 2\varepsilon = \tfrac32$. By the first item $\Xi - \alpha^2 \le (\beta - \tfrac14)^2 - \tfrac{7}{16}$. With $S \le \tfrac34 + \beta$ the terms with $\zeta$ are at most $\zeta(2\beta - \tfrac34 - \tfrac{9}{28}) = \zeta(2\beta - \tfrac{15}{14})$. If $2\beta \le \tfrac{15}{14}$, then the value minus $\alpha^2$ is at most $\tfrac14 - \tfrac{7}{16} < 0$, because $\beta \le 3\varepsilon = \tfrac34$. Otherwise we use $\beta \le A \le 1 - \zeta$ for the given row, that is, $\zeta \le 1 - \beta$. So the value minus $\alpha^2$ is at most

$$(\beta - \tfrac14)^2 - \tfrac{7}{16} + (1 - \beta)(2\beta - \tfrac{15}{14}) = -\beta^2 + \tfrac{18}{7}\beta - \tfrac{81}{56} .$$

This increases for $\beta \le \tfrac34$, and at $\beta = \tfrac34$ it is $-\tfrac{9}{112} < 0$.

**Now let** $S < \tfrac12$. We use $\tfrac12(\eta + \kappa)$ and the interval $[\delta, 1 - \zeta]$.

*The end* $A = \delta$. The value is

$$S^2 - S(1 + \varepsilon) + r\left(S - \tfrac12(1-\varepsilon)\right) + \zeta\left(\tfrac{11}{7}S + \tfrac{3}{14}r - 2 - \varepsilon\right) .$$

As $S < \tfrac12$ and $r \le 2$, the last bracket is negative. The rest is at most 0 if $S \le \tfrac12(1-\varepsilon)$. Otherwise it is at most its value for $r = 2$, which is $S^2 + S(1 - \varepsilon) - 1 + \varepsilon$. This increases with $S$, and at $S = \tfrac12$ it is $-\tfrac14 + \tfrac12\varepsilon < 0$.

*The end* $A = 1 - \zeta$. The value is $S^2 - 2S + rS + \zeta(2S - 2 - \varepsilon) \le S(S - 2 + r)$.

* *Let* $b \le 0$. Then $r \le 2 - 2\varepsilon$, and the value is at most $S^2 - 2\varepsilon S$. Here $\alpha = 1 - \varepsilon - S - b \ge 1 - \varepsilon - S > 0$, and $(1 - \varepsilon - S)^2 - S^2 + 2\varepsilon S = (1-\varepsilon)^2 - 2S(1 - 2\varepsilon) \ge (1 - \varepsilon)^2 - (1 - 2\varepsilon) = \varepsilon^2 \ge 0$. So the value is at most $\alpha^2$.
* *Let* $b > 0$ *and* $r \le 1 + 2\varepsilon$. The value is at most $S(S - 1 + 2\varepsilon) \le 0$.
* *Let* $b > 0$ *and* $r \le 2 - 2\varepsilon - 2b$. As $b = 1 - \varepsilon - \alpha - S$, the value is at most $S(3S - 2 + 2\alpha)$. If $\alpha \ge \tfrac12$, then $S < 1 - \alpha$, so $3S - 2 + 2\alpha \le S$, and the value is at most $S^2 \le (1 - \alpha)^2 \le \alpha^2$. If $\alpha < \tfrac12$, the number $S(3S - 2 + 2\alpha)$ is convex in $S$. At $S = 0$ it is 0, and at $S = \tfrac12$ it is $\alpha - \tfrac14 \le \alpha^2$. So it is at most $\alpha^2$ for $0 \le S \le \tfrac12$. ∎

### 7.2 Plans for a branch

Let $L$ not be in the end part of branch $i$. We consider one or three *plans* for this branch. In each plan at most one bundle, called the *open* bundle, can still be placed: it can stay on its row, or go to the machine of $h$, or go to $L$. All other bundles of the branch stay where they are. Each plan has a final position $y_i$ and a number $k_i$, its *extra cost*.

* *Branch* $i$ *has no heavy row.* The only plan is to run. There is no open bundle, $y_i = -\beta_i$ and $k_i = 0$.
* *There is a last heavy row* $R_i$, *and it is not an overshoot row for the jump from* $z_i$. The only plan is to run. The bundle of $R_i$ is open, $y_i = -\beta_i$ and $k_i = 0$.
* *The row* $R_i$ *is an overshoot row for the jump from* $z_i$. Let $(-\beta_i, A_i, r_i)$ be its data. It is the last row. Let $\tau_i > 0$ be the position before it. Its own step is $\tau_i + \beta_i \le A_i$, so $0 < \tau_i \le A_i - \beta_i$. There are three plans.
  * *Plan 1:* run. The bundle of $R_i$ is open, $y_i = -\beta_i$ and $k_i = E_i$.
  * *Plan 2:* stop before $R_i$. Jump onto the last heavy row before $R_i$, and then use the free rows up to the position $\tau_i$. The bundle of this heavy row is open. If there is no heavy row before $R_i$, use all rows before $R_i$ one by one. If $R_i$ is the first row, do nothing. Here $y_i = \tau_i$ and $k_i = 0$.
  * *Plan 3:* do the same as in plan 2, and then give the loose job to $R_i$ by its own step. The bundle of $R_i$ stays on $R_i$. The open bundle is the one of plan 2. Here $y_i = -\beta_i$ and $k_i = K_i$.

The numbers $E_i$ and $K_i$ are, with $\bar S_i = 1 - \varepsilon + \beta_i$,

$$E_i = \bar S_i(\bar S_i - 2A_i) + r_i(2A_i - 1 + \zeta - \delta) - \tfrac12\gamma , \tag{317}$$

$$K_i = \max\left(2A_ir_i - A_i^2,\ \beta_i^2 - 2\beta_i(A_i - r_i)\right) . \tag{318}$$

**(319)** Consider one plan of branch $i$.

* (a) If the open bundle goes to the machine of $h$, or if there is no open bundle, the rows of the branch contribute at most $\tfrac12\gamma + k_i$.
* (b) Suppose that $L$ is not used in the plan. Take the mean of two contributions: in the first one the open bundle goes to the machine of $h$, and in the second one it stays or goes to $L$, whichever is better. This mean is at most $\alpha_i^2 + \tfrac12\gamma + k_i$.
* (c) If $L$ is used in the plan, the plan can be changed such that there is no open bundle and the final position is the same, and then the rows of the branch contribute at most $\tfrac12\gamma + k_i$.

*Proof of (a) and (b).* If there is no open bundle, the contribution without the extra cost is at most 0, because only free rows are used. Now let there be one.

*Run without overshoot.* Both are Lemma N5.

*Plan 1.* The mean in (b) is at most $\tfrac12(\eta + \mu) = S(S - 2A_i) + r_i(2A_i - 1 + \zeta - \delta)$ with $S = \bar S_i - \alpha_i$. The function $S^2 - 2SA_i$ increases for $S \ge A_i$. So we may replace $S$ by $\bar S_i$ and get $E_i + \tfrac12\gamma$. In (a) the contribution is $\eta = \tfrac12(\eta + \mu) - r_i(1 - \zeta - \delta)$, which is not larger than $\tfrac12(\eta + \mu)$.

*Plan 2.* The last heavy row before $R_i$ has $b \ge \tau_i > 0$. So it is not an overshoot row, and Lemma N5 gives both claims.

*Plan 3.* The last step has the length $S = \tau_i + \beta_i$ with $\beta_i \le S \le A_i$, and it costs $S^2 - 2SA_i + 2Sr_i$. This is convex in $S$, so it is at most the larger one of its values at $S = A_i$ and $S = \beta_i$, which is $K_i$. The rest is plan 2.

*Proof of (c).* The rows that are used in a run belong to the end part. So only plans 2 and 3 can use $L$. Then $L$ is the last heavy row before $R_i$, or a free row after it, or there is no heavy row before $R_i$. So all rows between $L$ and $R_i$ are free. Jump from $z_i$ directly onto $L$, leave the bundle of $L$ there, and then use the free rows up to $\tau_i$. Let $b$ be the position of the outgoing core of $L$. Then $b \ge \tau_i > 0$, so the jump has a length of at most $z_i \le 1 - \varepsilon$. By (311) and (316) it costs at most $\tfrac12\gamma$. In plan 3 the last step onto $R_i$ follows, with the bundle of $R_i$ staying, for at most $K_i$. ∎

### 7.3 The light column is not in an end part

**Lemma N6.** Let $L$ be in no end part. Choose a plan for each branch. Then some rearrangement has a value of at most

$$k_1 + k_2 + Q(y_1 + y_2) .$$

*Proof.* Suppose that none of the two plans uses $L$. Take the mean of two rearrangements. In the first one the open bundle of branch 1 goes to the machine of $h$, and the open bundle of branch 2 stays or goes to $L$, whichever is better. In the second one the branches change their roles. By (319)(b) the mean is at most

$$-a^2 - \gamma + \alpha_1^2 + \alpha_2^2 + \gamma + k_1 + k_2 + Q(y_1 + y_2) ,$$

and $\alpha_1^2 + \alpha_2^2 \le a^2$. Now suppose that the plan of one branch uses $L$. Change this plan as in (319)(c), and send the open bundle of the other branch, if there is one, to the machine of $h$. By (c) and (a) the value is at most $-a^2 - \gamma + \gamma + k_1 + k_2 + Q(y_1 + y_2)$. ∎

If both branches go to their ends, then (312) gives

$$Q(-\beta_1 - \beta_2) \le -\sigma - w(\beta_1) - w(\beta_2) \le -\sigma . \tag{320}$$

For an overshoot row let $k_i^\ast = \min(E_i, K_i)$. This is the smaller one of the extra costs of plans 1 and 3, which both go to the end. We need the following.

**(O1)** Let $\varepsilon \ge \tfrac{1}{16}$. Then every overshoot row satisfies $k_i^\ast < \tfrac{9}{64}$. Moreover, $k_i^\ast - w(\beta_i) < \tfrac12\sigma$, or the following two statements both hold:

* $k_i^\ast - w(\beta_i) < \sigma$ or $Q(A_i - \beta_i) < 0$;
* $Q(A_i - \beta_i - 2\varepsilon) + \tfrac{9}{64} < 0$.

The program proves (O1), see section 8. For $\varepsilon \le \tfrac{1}{10}$ in family I we have a proof by hand:

**(321)** *Let* $\zeta = 0$ *and* $\varepsilon \le \tfrac{1}{10}$. *Then every overshoot row has* $k_i^\ast \le \tfrac12\sigma$.

*Proof.* We drop the index $i$. We have $\gamma = 0$ and $\delta = \tfrac12(1+\varepsilon)$ and $\beta \le A$. If $r \le \tfrac12A$, then $K \le \max(0, \beta(\beta - A)) \le 0$. Let $r \ge \tfrac12A$. Then $E = \bar S(\bar S - 2A) - r(1 + \delta - 2A)$. Here $2A < \bar S \le 1 + 2\varepsilon \le 1 + \delta$. So

$$E \le \bar S^2 - 2\bar SA - \tfrac12A(1 + \delta) + A^2 .$$

The right side decreases in $A$ for $A \le \bar S$. So it is at most its value at $A = \delta$, which is

$$\bar S(\bar S - 1 - \varepsilon) - \tfrac12\delta(1 - \delta) \le \varepsilon(1 + 2\varepsilon) - \tfrac18(1 - \varepsilon^2) .$$

This is at most $\tfrac12\sigma = \varepsilon - 4\varepsilon^2$, because $\tfrac{49}{8}\varepsilon^2 \le \tfrac18$. ∎

**End of the case.** Let $L$ be in no end part. We show that Lemma N6 gives a value of at most 0.

* *No overshoot row.* Both branches run. The value is at most $-\sigma \le 0$ by (320).
* *Family I with* $\varepsilon \le \tfrac{1}{10}$. In every branch with an overshoot row we take the better one of plans 1 and 3. By (321) and (320) the value is at most $\tfrac12\sigma + \tfrac12\sigma - \sigma = 0$.
* *Exactly one overshoot row, in branch* $i$, *and* $\varepsilon \ge \tfrac{1}{16}$. Let $j$ be the other branch. If $k_i^\ast - w(\beta_i) < \sigma$, take the better one of plans 1 and 3 for branch $i$. By (320) the value is negative. Otherwise (O1) gives $Q(A_i - \beta_i) < 0$. Take plan 2 for branch $i$. The value is at most $Q(\tau_i - \beta_j)$. As $-3\varepsilon \le \tau_i - \beta_j \le A_i - \beta_i$ and $Q$ increases there, it is negative.
* *Two overshoot rows, and* $\varepsilon \ge \tfrac{1}{16}$. If $k_i^\ast - w(\beta_i) < \tfrac12\sigma$ for $i = 1$ and $i = 2$, take the better one of plans 1 and 3 for both branches. The value is negative by (320). Otherwise let $i$ be a branch for which this fails, and let $j$ be the other one. Take plan 2 for branch $i$, and the better one of plans 1 and 3 for branch $j$. The value is at most $Q(\tau_i - \beta_j) + k_j^\ast$. As $\beta_j > 2\varepsilon$, we have $-3\varepsilon \le \tau_i - \beta_j \le A_i - \beta_i - 2\varepsilon$. So the value is less than $Q(A_i - \beta_i - 2\varepsilon) + \tfrac{9}{64} < 0$.

### 7.4 The light column in an end part

Let $L$ be in the end part of branch $i$, and let $j$ be the other branch. Then $L$ is not a row of branch $j$, so the plans of section 7.2 are available for branch $j$, and they do not use $L$. All rows after $L$ in branch $i$ are free. Let $b$ be the position of the outgoing core of $L$, and let $S_i = z_i - b$.

**A short jump:** $S_i \le 1 + \varepsilon$. Branch $i$ jumps from $z_i$ onto $L$, the bundle of $L$ stays there, and then the free rows are used up to the end. By (311) and (316) this costs at most $\tfrac12\gamma$, and no bundle moves. Branch $j$ follows any plan, and its open bundle goes to the machine of $h$. By (319)(a) the value is at most $-a^2 + k_j + Q(-\beta_i + y_j)$. This is at most the bound of Lemma N6 with $k_i = 0$ and $y_i = -\beta_i$. So we can choose the plan of branch $j$ as at the end of section 7.3, where branch $i$ counts as a branch without an overshoot row. The value is at most 0.

**A long jump:** $S_i > 1 + \varepsilon$. Then $b = -\beta_i$ with $\beta_i > 2\varepsilon + \alpha_i$, and $L$ is the last row of its branch. Let $A_i$ be the hole of $L$. The bundle of $L$ is $A_i - d \ge 0$, because $L$ has the deviation $-d$. So $A_i \ge d \ge \delta$. Put again $\bar S_i = 1 - \varepsilon + \beta_i \ge S_i$. There are two possibilities for branch $i$.

*Over* $L$. Branch $i$ jumps from $z_i$ onto $L$. The bundle of $L$ stays there, which costs $S_i^2 - 2S_id$, or it goes to a pad, which costs $S_i^2 - 2S_iA_i + 2A_i(A_i - d)$ by (310). Both increase with $S_i$, because $S_i > 1 > A_i \ge d$. So the cost is at most

$$F_i = \min\left(\bar S_i(\bar S_i - 2\delta),\ \bar S_i^2 - 2\bar S_iA_i + 2A_i(A_i - \delta)\right) . \tag{322}$$

Branch $j$ goes to its end, and its open bundle goes to the machine of $h$. Let $\chi_j$ be a bound for the contribution of its rows. Then the value is at most

$$F_i + \chi_j - \gamma + Q(-\beta_i - \beta_j) . \tag{323}$$

*Before* $L$. Branch $i$ stops before $L$. This is plan 2 with $L$ in place of $R_i$. So its final position $\tau_i$ satisfies $0 < \tau_i \le A_i - \beta_i$. Now $L$ is not used, and it can receive a bundle. The bounds (319)(a) and (b) hold with $k_i = 0$: the last heavy row before $L$ has $b \ge \tau_i > 0$, so it is not an overshoot row, and Lemma N5 applies. So, as in the first part of the proof of Lemma N6, for every plan of branch $j$ there is a rearrangement with a value of at most

$$k_j + Q(\tau_i + y_j) . \tag{324}$$

**Branch** $j$ **has no overshoot row.** Then it runs. By Lemma N5 we can take $\chi_j = \tfrac{11}{7}(1+\varepsilon)\zeta$. (If there is no heavy row, its contribution is at most 0.) In (324) we have $k_j = 0$ and $y_j = -\beta_j$, and $-3\varepsilon \le \tau_i - \beta_j \le A_i - \beta_i - \beta_j$. So it is enough that the following holds.

**(O2)** Let $\varepsilon \ge \tfrac{1}{16}$. Then

$$F_i + \tfrac{11}{7}(1+\varepsilon)\zeta - \gamma + Q(-\beta_i - \beta_j) < 0 \qquad \text{or} \qquad Q(A_i - \beta_i - \beta_j) < 0 .$$

**Branch** $j$ **has an overshoot row** with data $(-\beta_j, A_j, r_j)$. In plan 1 we can take $\chi_j = \bar\eta_j$, and in plan 3 we can take $\chi_j = K_j + \xi$, where

$$\bar\eta_j = \bar S_j(\bar S_j - 2A_j) - 2r_j(1 - \zeta - A_j), \qquad \xi = \max\left(0,\ (1-\varepsilon)(\tfrac{11}{7}\zeta - 2\varepsilon)\right) . \tag{325}$$

For plan 1 this is the number $\eta$ of (310), with $\bar S_j$ in place of the length of the jump. For plan 3 the heavy row before $R_j$, if there is one, receives a jump of a length $S \le 1 - \varepsilon$ and sends its bundle to the machine of $h$. This costs at most $S^2 - 2S\delta = S(S - 1 - \varepsilon + \tfrac{11}{7}\zeta)$. It is convex in $S$, and the larger one of its values at $S = 0$ and at $S = 1 - \varepsilon$ is $\xi$. In (324) we take the better one of plans 1 and 3, so $k_j = \min(E_j, K_j)$ and $y_j = -\beta_j$. So it is enough that the following holds.

**(O3)** Let $\varepsilon \ge \tfrac{1}{16}$. Then

$$F_i - \gamma + Q(-\beta_i - \beta_j) + \min(\bar\eta_j,\ K_j + \xi) < 0 \qquad \text{or} \qquad Q(A_i - \beta_i - \beta_j) + \min(E_j, K_j) < 0 .$$

The program proves (O2) and (O3), see section 8.

**Small** $\varepsilon$ **by hand.** In family I with $\varepsilon \le \tfrac{1}{10}$ we show that (323) is at most 0. Here $\gamma = \zeta = \xi = 0$ and $2\delta = 1 + \varepsilon$, and $Q(-\beta_i - \beta_j) \le -\sigma$ by (320). We have

$$F_i \le \bar S_i(\bar S_i - 1 - \varepsilon) \le \varepsilon(1 + 2\varepsilon) \le 2\varepsilon - 8\varepsilon^2 = \sigma ,$$

because $10\varepsilon^2 \le \varepsilon$.

* If branch $j$ has no overshoot row, then $\chi_j = 0$, and (323) is at most $F_i - \sigma \le 0$.
* If it has one and $r_j \le \tfrac12A_j$, then $K_j \le 0$, as in the proof of (321). So plan 3 gives $\chi_j \le 0$, and (323) is at most 0.
* If it has one and $r_j \ge \tfrac12A_j$, then $\bar\eta_j \le \bar S_j(\bar S_j - 2\delta) - A_j(1 - A_j) \le \varepsilon(1 + 2\varepsilon) - A_j(1 - A_j)$. Here $\tfrac12 \le \delta \le A_j < \tfrac12\bar S_j \le \tfrac12 + \varepsilon$. So $A_j(1 - A_j) \ge \tfrac14 - \varepsilon^2$. With plan 1 the number (323) is at most $2\varepsilon(1 + 2\varepsilon) - \tfrac14 + \varepsilon^2 - 2\varepsilon + 8\varepsilon^2 = 13\varepsilon^2 - \tfrac14 < 0$.

So in every case some rearrangement, or some mean, has a value of at most 0. By (305) this is a contradiction. This proves Proposition N3, if the statements (M1), (M2), (M3), (O1), (O2) and (O3) hold. ∎

## 8. The finite inequalities

### 8.1 What the program proves

The program [`check_near_third.cpp`](check_near_third.cpp) proves these six statements for both families of parameters:

* family I: $\zeta = 0$ and $0 \le \varepsilon \le \tfrac14$ (for (O1), (O2) and (O3) only $\tfrac{1}{16} \le \varepsilon \le \tfrac14$);
* family II: $\varepsilon = \tfrac14$ and $0 \le \zeta \le \tfrac{35}{44}$.

| statement | variables and region |
|---|---|
| (M1), (M2), (M3) of section 6.6 | $-\varepsilon \le z_2 \le z_1 \le 1 - \varepsilon$ with $\delta \le 2 - 2\varepsilon - z_1 - z_2 \le 1 - \zeta$, and $0 \le v \le 2 + \varepsilon$; in (M3) only $v \le a - \delta$ |
| (O1) of section 7.3 | $2\varepsilon \le \beta_i \le 3\varepsilon$, and $\max(\delta, \beta_i) \le A_i \le \min(\tfrac12\bar S_i, 1 - \zeta)$, and $0 \le r_i \le 2 - 2\varepsilon$ |
| (O2) of section 7.4 | $2\varepsilon \le \beta_i \le 3\varepsilon$ with $\bar S_i \ge 2\delta$, and $0 \le \beta_j \le 3\varepsilon$, and $\max(\delta, \beta_i) \le A_i \le 1 - \zeta$ |
| (O3) of section 7.4 | $\beta_i$ and $A_i$ as in (O2), and $\beta_j$, $A_j$, $r_j$ as $\beta_i$, $A_i$, $r_i$ in (O1) |

**These regions cover everything that sections 6 and 7 need.**

* The parameters are in one of the two families by section 3.
* The bounds for $z_1$ and $z_2$ are in Lemma N4, and $v < p = 2 + \varepsilon$ is (306). The bounds for $a$, and the bound for $v$ in (M3), are at the beginning of section 6.
* The suprema in $\Phi_\nu$, $J$, $\Psi_\nu$, $\Omega$, $\Omega'$ and (M2) are taken over all row data that are possible by (307), (308) and Lemma N4.
* An overshoot row has $\beta > 2\varepsilon$ and $A < \tfrac12 S \le \tfrac12\bar S$ by definition. The bounds $\beta \le 3\varepsilon$, $\beta \le A$ and $r \le 2 - 2\varepsilon$ are in (308), and $A \ge \delta$ is (307), because the row is heavy.
* In the long jump onto $L$ we have $\bar S_i \ge S_i > 1 + \varepsilon \ge 2\delta$ and $\beta_i > 2\varepsilon$ and $A_i \ge \delta$.
* In family I with $\varepsilon \le \tfrac{1}{10}$ the statements (O1), (O2) and (O3) are not needed, because this part is done by hand. So the two parts overlap for $\tfrac{1}{16} \le \varepsilon \le \tfrac{1}{10}$.

### 8.2 How it proves them

**Corners.** Let a function on a box be convex in each single variable when the others are fixed. Then it takes its maximum over the box at a corner: move one coordinate after the other to one of its ends, without making the value smaller. So the largest corner value is an upper bound for the function on the whole box.

**Repair.** All functions above are built by sums, minima, maxima and suprema from polynomials that have degree at most 2 in each single variable. Here we count $\varepsilon$ and $\zeta$ as variables, too. (Where a formula changes, for example at $b = c$ or at $b = 0$, the program treats the two parts separately.) If such a polynomial has a term $-nu^2$ in a variable $u$ with $n > 0$, we add $n'(u - u_0)^2$ with $n' \ge n$ and a fixed number $u_0$. The new function is not smaller than the old one, and it is convex in $u$. If $u_0$ is the centre of a short interval, we lose little. In the variable $\varepsilon$ the coefficient of the square is at least $-8$ in all our polynomials, and the program adds $16(\varepsilon - u_0)^2$. The other repaired terms are $-a^2$, where $a = 2 - 2\varepsilon - z_1 - z_2$, the term $-A^2$ in (318), and the term with $-(A + \zeta)^2$ in $\Omega'$. A maximum of convex functions is convex. So $-w_2$ and (318) can be treated in this way, too.

**Minima.** An upper bound for the minimum of several functions on a box is the smallest one of their upper bounds.

**Suprema.** To bound a supremum the program starts with one box for all row data. It always splits the box with the largest bound in the middle of its longest side, until all sides of this box are at most $1/64$ or the bound is small enough. Boxes without possible row data are left out. The largest bound that remains is an upper bound for the supremum.

**Cells.** Family I is cut into 64 intervals of length $1/256$ for $\varepsilon$, and family II into 59 intervals of length $1/1024$ for $\zeta/14$. As $59/1024 > 5/88$, they cover all $\zeta \le 35/44$. For each of these 123 parameter cells the program computes upper bounds of $\Phi_\nu$, $J$ and $\Psi_\nu$ on intervals of length $1/256$ for $z$, and of $\Omega$ and $\Omega'$ on intervals of length $1/64$ for $v$. In place of $\Omega'(z, v)$ with $z > 0$ it uses $\Omega'(z', v)$, where $z'$ is a multiple of $1/32$ with $z \le z'$. This is allowed, because $\Omega'(z, v)$ does not decrease in $z$. Then it checks (M1), (M2) and (M3) on all pairs of $z$-intervals, and it splits the range of $v$ where necessary. For (O1), (O2) and (O3) it splits the region into boxes until one of the alternatives holds on the whole box. In (O2) and (O3) it uses the variable $A_i - \delta$ in place of $A_i$.

**Integers.** Every coordinate is a multiple of $2^{-14}$ at the corners of every box. All function values are stored as multiples of $2^{-30}$. The program computes with 64-bit integers only. Values are exact, except for one division in $\Omega'$, which is rounded up. There are no floating-point numbers.

### 8.3 How to run it

```sh
g++ -O2 -std=c++17 -o check_near_third check_near_third.cpp && ./check_near_third
```

It needs a C++17 compiler, uses one thread and no input files, and takes about one minute. The output is:

```text
family I   (zeta = 0, 0 <= eps <= 1/4):     64 parameter cells, ok
family II  (eps = 1/4, 0 <= zeta <= 35/44): 59 parameter cells, ok
boxes 21646498, final cells 5960135
ALL INEQUALITIES PROVED
```

The program can fail. Three controls are built in, and each of them must end with `NOT PROVED`:

* `./check_near_third control 1` raises all bounds in (M1), (M2) and (M3) by $0.06$.
* `./check_near_third control 2` lowers $\delta$ by $1/8$ and changes nothing else. So the light column may be less light than we know.
* `./check_near_third control 3` allows bundles of any size up to $2 + \varepsilon$ in (M1), (M2) and (M3). So it does not use the last item of Lemma N4 there.

In all three controls the program fails in both families. A control stops in each family at the first parameter cell that fails.

## 9. What is missing

* **High loads on all machines.** Suppose $X > 7C/6$, and a busiest machine has two jobs, the smaller one $p$ between $3C/10$ and $C/3$. Then all loads are at least $11X/14$. By Theorem 6 of SHARP_SMALL_JOBS.md the instance has a job strictly between $C/30$ and $p$. By Theorem Y of MEDIUM_JOBS.md $X < 1.205\ C$. If some load is at most $23C/24$, then by Theorem U1 of TWO_JOBS_MORE.md every best schedule has a machine with three jobs of size at least $p$. We cannot exclude this.
* **Where the proof stops.** For $t > 11X/14$ Theorem S of TWO_JOBS.md is not available. So there may be columns with at most one core and several jobs just below $p$, and the count in Lemma N4 does not work. Even without such columns the rearrangements of sections 6 and 7 need a light column: many of the bounds use that $d$ is not small.
* **Other values of the smaller job.** We have no such proof for $p < 3C/10$. For $\varepsilon > \tfrac14$ the constant $-\sigma$ is positive, and the level $c$ of section 6.1 is negative. For $p > C/3$ the chain of Lemma N4 is not available.
* **All instances.** Nothing here gives a bound below $29/24$ for all instances. The 7/6 question is open.

## 10. What was checked, and how

**The program.** We ran it and the three controls, with the results of section 8.3. The command `./check_near_third selftest` tests the corner rule: it takes every 16th parameter cell, and for every box it compares the bound with the values at two random inner points. None of about 14.6 million values was above the bound. This is a test of the program and not a part of the proof.

**Tests of the inequalities.** With separate floating-point code, which is not included here, we evaluated (M1), (M2) and (M3) directly from the definitions in section 6, on grids for 13 values of the parameters. The largest value that we found was about $-0.05$. We also tested (O1), (O2), (O3) and Lemma N5 at random points. There was no violation.

**A second program for the same inequalities.** The last referee of this text wrote another program for (M1), (M2), (M3), (O1), (O2) and (O3), from the text alone and with a different method: on each box it uses the value at the centre and interval bounds for the derivatives, and not the corner rule. It uses floating-point numbers with a safety margin of $10^{-7}$. It confirmed all six statements for both families, and it failed, as it should, under the same three controls. It is not included here, and the proof does not depend on it.

**Tests of the rearrangements.** Another program, also not included, builds random chains with the properties of section 4, with up to 42 small jobs in a row and with $L$ at any place. It carries out the rearrangements of sections 6 and 7 with the lists of jobs, and computes all loads again for $D = D_0$. Then it changes the chain step by step to make the best rearrangement as bad as possible. In several million chains the best rearrangement never had a positive change. These chains are abstract. They are not parts of least-squares schedules that were solved. So this tests the rearrangements and not the theorems.

The last referee repeated this test with a new program, on about 26 million random and step by step worsened chains. It also compared the true changes with most of the bounds stated in sections 6.3 to 7.4 (not with those of sections 6.1 and 6.2). The best change was always negative, and no bound was violated. Without the bound for the bundles in Lemma N4, or with a light column that is less light by $1/8$, the program does find chains for which the best change is positive.

**The written proofs.** An AI referee re-derived the argument line by line from the working notes on which this text is based, completed it, and wrote the exact program. The text itself was written afterwards, and all steps were derived again for it. Then another AI referee checked this text: it derived every step again from the text and the cited notes, read the program line by line, ran it with its controls, and tested the weights and the chain of Lemma N4 and the bounds of Lemma N5 with separate code. It found no error and no gap in this version, and it made only small changes of wording. No human expert has checked the proofs.

**What comes from elsewhere.** The proof depends on Theorem S, Corollary E1 and facts (301) and (302) from TWO_JOBS.md, and on the Pad Lemma from BIG_JOBS.md. The proof of Lemma N4 follows the proof of Lemma C of SMALL_JOBS.md, and it is complete here.

## 11. Credits

* Akaki Mamageishvili and Paolo Penna found the family with ratio tending to $7/6$ and proved the upper bound $4/3$ for every $m$ ([arXiv 1512.03484](https://arxiv.org/abs/1512.03484)). The ratio they study is the "inefficiency ratio of stable equilibria" of Asadpour and Saberi. One of the authors asked for the exact value on MathOverflow ([MathOverflow 249345](https://mathoverflow.net/questions/249345)).
* An anonymous, computer-assisted preprint that is not peer reviewed gives the bound $29/24$ for all $m$ ([alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers)). It is not used here.
* The proof uses Theorem S of [TWO_JOBS.md](TWO_JOBS.md). Some steps of its proof were already in Lean code of PythonProgrammer77 ([pull request 422963](https://github.com/lefttosolve2/open-math-agents/pull/422963)), which builds on a reduction by nikcron ([pull request 422792](https://github.com/lefttosolve2/open-math-agents/pull/422792)). See the credits there.
* Anders Houlberg's $r$-machine barrier ([github.com/joangorting/ainders-l2-makespan-barrier](https://github.com/joangorting/ainders-l2-makespan-barrier)) explains why rearrangements of a bounded number of machines cannot give $7/6$ in general. The chains used here have no bound on the number of machines.
* This note was produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99).
