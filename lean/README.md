# Four machines: 10/9, proved in Lean 4

Lean 4 (v4.37.1) and Mathlib (v4.37.1) proof that for four identical machines every schedule with the least sum of
squared loads has makespan at most 10/9 of any schedule's makespan, and that 10/9 cannot be improved.
Job sizes are real numbers >= 0 and the set of jobs is any finite type. Nothing is left unproved.

## Statements

Definitions are in `FourMachines/Schedule.lean`: `load p x i` is the total size of the jobs that `x` puts on machine `i`,
`energy p x` is the sum of the four squared loads, `makespan p x` is the largest load.

```lean
theorem four_machine_bound {J : Type*} [Fintype J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (x : J → Fin 4)
    (hx : ∀ z, energy p x ≤ energy p z) (y : J → Fin 4) (C : ℝ) (hy : ∀ i, load p y i ≤ C)
    (i : Fin 4) : load p x i ≤ (10 / 9) * C

theorem four_machine_makespan {J : Type*} [Fintype J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (x : J → Fin 4) (hx : ∀ z, energy p x ≤ energy p z) (y : J → Fin 4) :
    makespan p x ≤ (10 / 9) * makespan p y

-- jobs = 7,5,5,4,4,3,3,3   bad = (7,3)(5,3)(5,3)(4,4)   good = (7)(5,4)(5,4)(3,3,3)
theorem four_machine_attained :
    (∀ z, energy jobs bad ≤ energy jobs z) ∧ makespan jobs bad = 10 ∧
      makespan jobs good = 9 ∧ ∀ z, 9 ≤ makespan jobs z

theorem four_machine_sharp (c : ℝ)
    (h : ∀ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 ≤ p j) → ∀ x : Fin n → Fin 4,
      (∀ z, energy p x ≤ energy p z) → ∀ y, makespan p x ≤ c * makespan p y) : 10 / 9 ≤ c

theorem four_machine_exact :
    IsLeast {c : ℝ | ∀ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 ≤ p j) → ∀ x : Fin n → Fin 4,
      (∀ z, energy p x ≤ energy p z) → ∀ y, makespan p x ≤ c * makespan p y} (10 / 9)
```

## Axioms

`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for all five theorems. `FourMachines/Tests.lean` checks this
during the build. There is no `sorry`, no `native_decide` and no added axiom.

## Checks

* `leanchecker` (kernel replay of each compiled module on top of its imports, one call per module): all 21 modules accepted, 28 to 52 s each.
  As a control it rejected a module holding a forged proof of `False`. The slower `--fresh` mode, which also replays Mathlib, was not run.
* `lake env lean tools/Mutate.lean` on 506 leaves: all genuine leaves are accepted; with the branch facts removed 0 of 497 are
  accepted; with the goal made about 1 percent stronger 0 of 488; with one fact removed 7 of 4,482; with one multiplier lowered by one
  28 of 4,482; with one multiplier doubled 375 of 4,482. An accepted damaged leaf is one that had room to spare, and is still a valid proof.

## Layout

| File | Content |
|---|---|
| `FourMachines/Schedule.lean` | definitions, renaming machines, the swap lemma and the either/or |
| `FourMachines/Checker.lean` | the certificate format and the checker, natural numbers only |
| `FourMachines/Sound.lean` | if the checker accepts a case, the bound holds for all real bundles in that case |
| `FourMachines/Reduction.lean` | from schedules to 16 bundles: best capped schedule, sorting, scaling |
| `FourMachines/Parse.lean` | turns certificate text into a term; not trusted, the kernel checks the result |
| `FourMachines/Cert/C00.lean` to `C11.lean` | 237 subtrees with 7,425 leaves, each checked with `decide +kernel` |
| `FourMachines/Cert/Top.lean` | the top of the tree, which joins the 237 claims |
| `FourMachines/Attained.lean` | the example and sharpness |
| `FourMachines/Main.lean` | the final theorems |
| `FourMachines/Tests.lean` | damaged certificates are rejected; axiom guards |
| `tools/gen.py` | writes `FourMachines/Cert/` from `cert-src/` with exact fractions; not trusted |
| `tools/Mutate.lean` | damages 506 leaves in several ways and counts what is still accepted |

A leaf holds facts of the form "left side <= right side" with natural-number coefficients, one multiplier per fact and a factor
`g` for the goal. The checker compares 17 totals (16 bundles and the constant). With `g = 0` the constant must be strictly
smaller, which makes the leaf a contradiction.

## Build

    powershell -ExecutionPolicy Bypass -File tools/build.ps1

This runs `lake build` on at most 6 logical processors. After Mathlib's prebuilt files are in place
(`lake exe cache get`), a clean build of this project took 131 s. To regenerate the certificate files first:
`python -I tools/gen.py` (about 20 s, needs `../check.py`).

Warnings that Mathlib "is designed for use with the module system" are harmless.
