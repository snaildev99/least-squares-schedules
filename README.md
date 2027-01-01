# Least-squares schedules: how much later can they finish?

Split jobs between identical machines so that the sum of squared loads is as small as possible. That "fairest" split can still finish later than
the best schedule. For 4, 5 and 6 machines this repository proves exactly how much later, for any number of jobs of any nonnegative real sizes:

| Machines | Worst ratio | Best earlier upper bound we know of | Jobs that reach it |
|---:|---:|---:|---|
| 4 | **10/9** | 29/25 | 7, 5, 5, 4, 4, 3, 3, 3 |
| 5 | **9/8** | 29/24 | 19, 14, 14, 12, 12, 10, 10, 8, 8, 8 |
| 6 | **17/15** | 29/24 | 12, 9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 5 |

For example, (7) (5,4) (5,4) (3,3,3) finishes at 9 and (7,3) (5,3) (5,3) (4,4) finishes at 10, and both have the least possible sum of squares, 292.
Read the [paper](paper/paper.pdf) for the argument and credits.

For any number of machines the worst ratio is conjectured to be **7/6**. That is **still open**. [any-number-of-machines/PROOF.md](any-number-of-machines/PROOF.md) and its sequels prove part of it, for every number of machines:

- The ratio is at most 7/6 if every job is at least 3/10 of the best makespan. So a counterexample would need a smaller job.
- It is at most 29/24 if no job has a size in a certain range below 1/3 of the best makespan. For example, it is at most 1.2064 if no job is between 1/100 and 3/10.
- The same 7/6 bound has a short proof, also checked in Lean 4, when a smallest job is on the busiest machine and is between 3/10 and 1/3 of the best makespan.
- The number of jobs on the busiest machine matters. The ratio is at most 7/6 with six or more jobs there, 85/72 with five, 6/5 with four and 577/480 (about 1.202) with three. This is computer-assisted; see [PEAKS.md](any-number-of-machines/PEAKS.md) and [THREE_JOBS.md](any-number-of-machines/THREE_JOBS.md), which also excludes most shapes of a smallest counterexample with three jobs there. Two jobs is the hard case.
- With two jobs there, the ratio is at most 7/6 if the smaller one is between 3/10 and 1/3 of the best makespan and some machine has load at most 11/12 of it, with no condition on the other jobs. So above 7/6 every machine would have to be nearly full. See [NEAR_THIRD.md](any-number-of-machines/NEAR_THIRD.md) (computer-assisted) and [THIRD_JOB.md](any-number-of-machines/THIRD_JOB.md) (by hand, for exactly 1/3).
- With two jobs there, it is also at most 7/6 if the smaller one is at most 1/3 of the best makespan, some machine has load at most 23/24 of it, and some best schedule has no machine with three jobs at least as large as the smaller one; see [TWO_JOBS_MORE.md](any-number-of-machines/TWO_JOBS_MORE.md) (computer-assisted) and [TWO_JOBS.md](any-number-of-machines/TWO_JOBS.md) (by hand, with 11/12).
- If every job on the busiest machine is larger than 1/3 of the best makespan, there are bounds near 1.21 for some ranges; see [BIG_JOBS.md](any-number-of-machines/BIG_JOBS.md).
- It is at most 7/6 if all sizes are whole numbers and the best makespan is at most 26 (also in PEAKS.md).
- It is at most 7/6 if the smallest job on the busiest machine is between 3/10 and 1/3 of the best makespan and no job is strictly between 1/30 of it and that job. The known examples with ratio tending to 7/6 are of this kind; see [SHARP_SMALL_JOBS.md](any-number-of-machines/SHARP_SMALL_JOBS.md).
- It is below 1.205, with no condition on the other jobs, if the busiest machine has two jobs and the smaller one is between 2/7 and 1/3 of the best makespan. This is computer-assisted; see [MEDIUM_JOBS.md](any-number-of-machines/MEDIUM_JOBS.md).
- It is below 6/5 if every job is at least 1/3 or at most 2/25 of the best makespan; see [SMALL_JOBS.md](any-number-of-machines/SMALL_JOBS.md).
- It is at most 2899/2400, just below 29/24, unless the busiest machine has exactly two jobs that are both larger than 1/3 of the best makespan. This is computer-assisted and does not use the 29/24 preprint; see [BELOW_29_24.md](any-number-of-machines/BELOW_29_24.md).
- Two natural shortcuts to a full proof are false. There are exact counterexamples with 20 to 42 machines.

> Status: computer-assisted and **not peer reviewed**. Four machines and one of the results for any number of machines are also formally proved in Lean 4; the rest is not. The method, code and
> text were produced by Claude (Anthropic) under the direction of [Snail](https://github.com/snaildev99), and refereed only by other AI agents. No
> human expert has checked it yet. Corrections are welcome as issues.

## Check four machines

Python 3.9 or newer, no packages. Each command takes well under a minute.

```sh
python -I check.py 4 10/9 certs/m4_high.txt certs/m4_low.txt
python -I check2.py certs/m4_high.txt 0 1
python -I check2.py certs/m4_low.txt 0 1
```

The first should end with `VERIFIED: 4 machines, ratio <= 10/9`. The others should report `FAILED 0`, with 1 and 7424 leaves.
`check2.py` was written from the statement and file format without sight of the code in `check.py`.

The Lean proof needs [elan](https://github.com/leanprover/elan) and about 10 GB for Lean and Mathlib. Building this project then takes a few minutes.

```sh
cd lean
lake exe cache get
lake build
lake env lean tools/Restate.lean
```

The last file restates the theorem using only Mathlib terms. It should print the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Check five and six machines

Each result uses the ones before it, starting with three machines. Up to five machines this takes a few minutes:

```sh
cd five-six
python -I check5.py 3 13/12 certs/m3.txt
python -I check5.py 4 10/9 certs/m4.txt r3=13/12
python -I check5.py 5 9/8 certs/m5.txt r3=13/12 r4=10/9
```

Six machines has 39 million final cases. Its seven certificate files (1.7 GB, compressed) are too large for git. Download them from the
[release page](https://github.com/snaildev99/least-squares-schedules/releases) into `five-six/certs/m6/`. Then, with g++ and xz installed, run these in `five-six`:

```sh
sha256sum -c SHA256SUMS.txt           # checks the downloads
bash verify6.sh TMPDIR 8              # everything, about 20 minutes
python independent/run.py TMPDIR 6    # the independent verifier, also needs numpy and scipy
```

They should end with `ALL SIX-MACHINE REGIONS VERIFIED` and `ALL VERIFIED`.

## What is here

| Path | Contents |
|---|---|
| `paper/` | The argument, with source |
| `check.py`, `check2.py`, `certs/`, `search/` | Four machines: two exact verifiers, the case tree, and the floating-point search that found it |
| `lean/` | Four machines: a complete Lean 4 proof, including the example. See `lean/README.md` |
| `five-six/` | Three to six machines: verifiers, certificates and search. Start with `RESULT.md` |
| `five-six/independent/` | A verifier written from the file format alone, and separate proofs of every rule used |
| `any-number-of-machines/` | Partial results for every number of machines: twelve notes with proofs, exact checkers with their certificates, and a Lean 4 proof of one case |

The search programs are not trusted and not needed for the proofs.

## Credit

Akaki Mamageishvili and Paolo Penna posed the problem and found the examples, which are the lower bounds
([arXiv 1512.03484](https://arxiv.org/abs/1512.03484), [MathOverflow 249345](https://mathoverflow.net/questions/249345)). Zixuan He proved the exact value 13/12 for three
machines and six jobs ([preprint](https://doi.org/10.5281/zenodo.25030239)). Anders Houlberg proved 13/12 for three machines and any number of jobs, 29/25 for four, and the values 10/9 and 9/8 when some best schedule has least load at least 7/9 or 19/24 of its makespan
([repository](https://github.com/joangorting/ainders-quadratic-load-makespan)). An anonymous, unrefereed
[preprint](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers) gives 29/24 for any number of machines. Independently, nikcron has Lean 4 code
([pull request](https://github.com/lefttosolve2/open-math-agents/pull/423597)) showing that a smallest counterexample to 7/6 cannot have 4, 5 or 6 jobs on its busiest machine. The unrestricted upper bounds for four, five and six machines, and the
results for any number of machines, are new here, as far as we know. We last searched for earlier claims on 1 January 2027.

## Licence

[MIT](LICENSE).
