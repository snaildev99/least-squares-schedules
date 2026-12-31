import FourMachines.Schedule

/-! # The value 10/9 is attained (example of Mamageishvili and Penna) -/

namespace FourMachines
open Finset

/-- Job sizes of the example. -/
def jobs : Fin 8 → ℝ := ![7, 5, 5, 4, 4, 3, 3, 3]

/-- The schedule (7,3) (5,3) (5,3) (4,4). -/
def bad : Fin 8 → Fin 4 := ![0, 1, 2, 3, 3, 0, 1, 2]

/-- The schedule (7) (5,4) (5,4) (3,3,3). -/
def good : Fin 8 → Fin 4 := ![0, 1, 2, 1, 2, 3, 3, 3]

theorem jobs_nonneg : ∀ j, 0 ≤ jobs j := by
  intro j; fin_cases j <;> simp [jobs]

theorem sum_jobs : ∑ j, jobs j = 34 := by
  simp [jobs, Fin.sum_univ_eight]; norm_num

theorem load_bad : load jobs bad = ![10, 8, 8, 8] := by
  funext i; fin_cases i <;> norm_num [load, jobs, bad, Fin.sum_univ_eight]

theorem load_good : load jobs good = ![7, 9, 9, 9] := by
  funext i; fin_cases i <;> norm_num [load, jobs, good, Fin.sum_univ_eight]

theorem makespan_bad : makespan jobs bad = 10 := by
  apply le_antisymm
  · rw [makespan_le, load_bad]; intro i; fin_cases i <;> norm_num
  · have := load_le_makespan jobs bad 0
    rw [load_bad] at this; simpa using this

theorem makespan_good : makespan jobs good = 9 := by
  apply le_antisymm
  · rw [makespan_le, load_good]; intro i; fin_cases i <;> norm_num
  · have := load_le_makespan jobs good 1
    rw [load_good] at this; simpa using this

/-- The machine of the job of size 7 has load exactly 7 or at least 10. -/
theorem load_seven (z : Fin 8 → Fin 4) : load jobs z (z 0) = 7 ∨ 10 ≤ load jobs z (z 0) := by
  have h : load jobs z (z 0) = 7 + ∑ j : Fin 7, if z j.succ = z 0 then jobs j.succ else 0 := by
    rw [load, Fin.sum_univ_succ]; simp [jobs]
  have three : ∀ j : Fin 7, 3 ≤ jobs j.succ := by
    intro j; fin_cases j <;> simp [jobs] <;> norm_num
  by_cases e : ∃ j : Fin 7, z j.succ = z 0
  · obtain ⟨j, hj⟩ := e
    right
    have := single_le_sum (f := fun j : Fin 7 => if z j.succ = z 0 then jobs j.succ else 0)
      (fun j _ => by split_ifs <;> simp [jobs_nonneg]) (mem_univ j)
    simp only [hj, ite_true] at this
    linarith [three j]
  · left
    push Not at e
    rw [h, sum_eq_zero fun j _ => by simp [e j], add_zero]

theorem square_bound {t u v w : ℝ} (s : t + u + v + w = 34) (h : t = 7 ∨ 10 ≤ t) :
    292 ≤ t ^ 2 + u ^ 2 + v ^ 2 + w ^ 2 := by
  have h1 : (34 - t) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
    rw [show 34 - t = u + v + w by linarith]
    nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w)]
  have h2 : 0 ≤ (t - 7) * (t - 10) := by
    rcases h with rfl | h
    · norm_num
    · exact mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem bad_minimal (z : Fin 8 → Fin 4) : energy jobs bad ≤ energy jobs z := by
  have e : energy jobs bad = 292 := by
    rw [energy, load_bad]; simp [Fin.sum_univ_four]; norm_num
  have s := sum_load jobs z
  rw [sum_jobs, Fin.sum_univ_four] at s
  have h := load_seven z
  rw [e, energy, Fin.sum_univ_four]
  generalize z 0 = a at h
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h
  · exact square_bound s h
  · linarith [square_bound (by linarith) h (u := load jobs z 0) (v := load jobs z 2) (w := load jobs z 3)]
  · linarith [square_bound (by linarith) h (u := load jobs z 0) (v := load jobs z 1) (w := load jobs z 3)]
  · linarith [square_bound (by linarith) h (u := load jobs z 0) (v := load jobs z 1) (w := load jobs z 2)]

theorem nine_le_makespan (z : Fin 8 → Fin 4) : 9 ≤ makespan jobs z := by
  by_contra hlt
  push Not at hlt
  have key : ∀ i, load jobs z i ≤ 8 := by
    intro i
    have c : load jobs z i =
        ((∑ j, if z j = i then (![7, 5, 5, 4, 4, 3, 3, 3] : Fin 8 → ℕ) j else 0 : ℕ) : ℝ) := by
      rw [load]; push_cast
      refine sum_congr rfl fun j _ => ?_
      split_ifs
      · fin_cases j <;> simp [jobs]
      · rfl
    have l := (load_le_makespan jobs z i).trans_lt hlt
    rw [c] at l ⊢
    have : (∑ j, if z j = i then (![7, 5, 5, 4, 4, 3, 3, 3] : Fin 8 → ℕ) j else 0) < 9 := by
      exact_mod_cast l
    exact_mod_cast Nat.le_of_lt_succ this
  have s := sum_load jobs z
  rw [sum_jobs, Fin.sum_univ_four] at s
  linarith [key 0, key 1, key 2, key 3]

/-- **Attained.** For jobs 7,5,5,4,4,3,3,3 the schedule `bad` minimises the sum of squared loads and has
makespan 10, the schedule `good` has makespan 9, and no schedule has a smaller makespan than 9. -/
theorem four_machine_attained :
    (∀ z, energy jobs bad ≤ energy jobs z) ∧ makespan jobs bad = 10 ∧
      makespan jobs good = 9 ∧ ∀ z, 9 ≤ makespan jobs z :=
  ⟨bad_minimal, makespan_bad, makespan_good, nine_le_makespan⟩

/-- **Sharp.** Any constant that works for all instances is at least 10/9. -/
theorem four_machine_sharp (c : ℝ)
    (h : ∀ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 ≤ p j) → ∀ x : Fin n → Fin 4,
      (∀ z, energy p x ≤ energy p z) → ∀ y, makespan p x ≤ c * makespan p y) : 10 / 9 ≤ c := by
  have := h 8 jobs jobs_nonneg bad bad_minimal good
  rw [makespan_bad, makespan_good] at this
  linarith

end FourMachines
