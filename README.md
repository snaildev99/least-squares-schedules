# Least-squares schedules: exact makespan ratios for 4, 5 and 6 machines

Split jobs between identical machines so that the sum of squared loads is as small as possible. That "fairest" split can still finish later than
the best schedule. This repository proves exactly how much later, for any number of jobs of any nonnegative real sizes:

| Machines | Worst ratio | Best earlier upper bound we know of | Jobs that reach it |
|---:|---:|---:|---|
| 4 | **10/9** | 29/25 | 7, 5, 5, 4, 4, 3, 3, 3 |
| 5 | **9/8** | 29/24 | 19, 14, 14, 12, 12, 10, 10, 8, 8, 8 |
| 6 | **17/15** | 29/24 | 12, 9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 5 |

For example, (7) (5,4) (5,4) (3,3,3) finishes at 9 and (7,3) (5,3) (5,3) (4,4) finishes at 10, and both have the least possible sum of squares, 292.
Read the [paper](paper/paper.pdf) for the argument and credits.

> Status: computer-assisted and **not peer reviewed**. Four machines is also formally proved in Lean 4; five and six are not. The method, code and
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

The search programs are not trusted and not needed for the proofs.

## Credit

Akaki Mamageishvili and Paolo Penna posed the problem and found the examples, which are the lower bounds
([arXiv 1512.03484](https://arxiv.org/abs/1512.03484), [MathOverflow 249345](https://mathoverflow.net/questions/249345)). Zixuan He proved the exact value 13/12 for three
machines and six jobs ([preprint](https://doi.org/10.5281/zenodo.25030239)). Anders Houlberg proved 13/12 for three machines and any number of jobs, 29/25 for four, and the values 10/9 and 9/8 when some best schedule has least load at least 7/9 or 19/24 of its makespan
([repository](https://github.com/joangorting/ainders-quadratic-load-makespan)). An anonymous, unrefereed
[preprint](https://www.alphaxiv.org/abs/2612.makespan-quadratic-load-minimizers) gives 29/24 for any number of machines. The unrestricted upper bounds for four, five and six machines are new
here, as far as we know. We last searched for earlier claims on 31 December 2026.

## Licence

[MIT](LICENSE).
