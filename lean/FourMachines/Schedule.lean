import Mathlib.Tactic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort

/-! # Schedules on four identical machines -/

namespace FourMachines
open Finset

variable {J : Type*} [Fintype J]

/-- Load of machine `i` when job `j` of size `p j` runs on machine `x j`. -/
def load (p : J → ℝ) (x : J → Fin 4) (i : Fin 4) : ℝ := ∑ j, if x j = i then p j else 0

/-- Sum of squared loads. -/
def energy (p : J → ℝ) (x : J → Fin 4) : ℝ := ∑ i, (load p x i) ^ 2

/-- Largest load. -/
noncomputable def makespan (p : J → ℝ) (x : J → Fin 4) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (load p x)

theorem makespan_le {p : J → ℝ} {x : J → Fin 4} {C : ℝ} :
    makespan p x ≤ C ↔ ∀ i, load p x i ≤ C := by simp [makespan]

theorem load_le_makespan (p : J → ℝ) (x : J → Fin 4) (i : Fin 4) :
    load p x i ≤ makespan p x := makespan_le.1 le_rfl i

theorem load_nonneg {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) (x : J → Fin 4) (i : Fin 4) :
    0 ≤ load p x i := sum_nonneg fun j _ => by split_ifs <;> simp [hp]

theorem sum_load (p : J → ℝ) (x : J → Fin 4) : ∑ i, load p x i = ∑ j, p j := by
  simp only [load]; rw [sum_comm]; simp

theorem load_smul (c : ℝ) (p : J → ℝ) (x : J → Fin 4) (i : Fin 4) :
    load (fun j => c * p j) x i = c * load p x i := by
  simp only [load, mul_sum]; exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem energy_smul (c : ℝ) (p : J → ℝ) (x : J → Fin 4) :
    energy (fun j => c * p j) x = c ^ 2 * energy p x := by
  simp only [energy, load_smul, mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- Renaming machines permutes the loads. -/
theorem load_perm (p : J → ℝ) (x : J → Fin 4) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    load p (fun j => σ.symm (x j)) i = load p x (σ i) := by
  simp only [load, Equiv.symm_apply_eq]

theorem energy_perm (p : J → ℝ) (x : J → Fin 4) (σ : Equiv.Perm (Fin 4)) :
    energy p (fun j => σ.symm (x j)) = energy p x := by
  simp only [energy, load_perm]; exact Equiv.sum_comp σ fun i => load p x i ^ 2

/-- Swap a set `A` of jobs of machine `a` with a set `B` of jobs of machine `b`. -/
def swap (x : J → Fin 4) (a b : Fin 4) (A B : J → Prop) [DecidablePred A] [DecidablePred B] :
    J → Fin 4 := fun j => if x j = a ∧ A j then b else if x j = b ∧ B j then a else x j

/-- Total size of the jobs of machine `a` in `A`. -/
def part (p : J → ℝ) (x : J → Fin 4) (a : Fin 4) (A : J → Prop) [DecidablePred A] : ℝ :=
  ∑ j, if x j = a ∧ A j then p j else 0

theorem load_swap (p : J → ℝ) (x : J → Fin 4) {a b : Fin 4} (hab : a ≠ b) (A B : J → Prop)
    [DecidablePred A] [DecidablePred B] (i : Fin 4) :
    load p (swap x a b A B) i = load p x i +
      (if i = a then part p x b B - part p x a A else
        if i = b then part p x a A - part p x b B else 0) := by
  have h : ∀ j, (if swap x a b A B j = i then p j else 0) = (if x j = i then p j else 0) +
      ((if i = a then 1 else if i = b then -1 else 0) *
        ((if x j = b ∧ B j then p j else 0) - (if x j = a ∧ A j then p j else 0))) := by
    intro j
    unfold swap
    by_cases h1 : x j = a <;> by_cases h2 : x j = b <;> by_cases h3 : A j <;> by_cases h4 : B j <;>
      by_cases h5 : i = a <;> by_cases h6 : i = b <;>
      simp_all [eq_comm]
  simp only [load, h, sum_add_distrib, ← mul_sum, sum_sub_distrib, part]
  split_ifs <;> ring

/-- The swap changes the energy by `-2 d (L a - L b - d)`. -/
theorem energy_swap (p : J → ℝ) (x : J → Fin 4) {a b : Fin 4} (hab : a ≠ b) (A B : J → Prop)
    [DecidablePred A] [DecidablePred B] :
    energy p (swap x a b A B) = energy p x -
      2 * (part p x a A - part p x b B) *
        (load p x a - load p x b - (part p x a A - part p x b B)) := by
  simp only [energy, load_swap p x hab, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> ring

/-- Either/or for a schedule that minimises energy among schedules with all loads at most `C`. -/
theorem either_or {p : J → ℝ} {x : J → Fin 4} {P : (J → Fin 4) → Prop} {a b : Fin 4}
    (hab : a ≠ b) (A B : J → Prop) [DecidablePred A] [DecidablePred B]
    (hx : ∀ z, P z → energy p x ≤ energy p z)
    (hP : 0 < part p x a A - part p x b B →
      part p x a A - part p x b B < load p x a - load p x b → P (swap x a b A B)) :
    part p x a A ≤ part p x b B ∨
      part p x b B + load p x a ≤ part p x a A + load p x b := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have e := hx _ (hP (by linarith) (by linarith))
  rw [energy_swap p x hab] at e
  have := mul_pos (sub_pos.2 h1)
    (show 0 < load p x a - load p x b - (part p x a A - part p x b B) by linarith)
  linarith

end FourMachines
