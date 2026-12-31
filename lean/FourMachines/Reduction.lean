import FourMachines.Schedule
import FourMachines.Sound

/-! # From schedules to the sixteen bundles -/

namespace FourMachines
open Finset

variable {J : Type*} [Fintype J]

/-- Total size of the jobs on machine `i` of `y` and machine `j` of `x`. -/
def bundle (p : J → ℝ) (y x : J → Fin 4) (i j : ℕ) : ℝ :=
  ∑ k, if (y k : ℕ) = i ∧ (x k : ℕ) = j then p k else 0

theorem bundle_comm (p : J → ℝ) (y x : J → Fin 4) (i j : ℕ) :
    bundle p y x i j = bundle p x y j i := by simp only [bundle, and_comm]

theorem sel (u : Fin 4) (c : ℕ → ℝ) (Q : Prop) [Decidable Q] (r : ℝ) :
    (sum4 fun i => c i * (if (u : ℕ) = i ∧ Q then r else 0)) = if Q then c u * r else 0 := by
  by_cases h : Q <;> fin_cases u <;> simp [sum4, h]

theorem sum4_bundle (p : J → ℝ) (y x : J → Fin 4) (c : ℕ → ℝ) (j : Fin 4) :
    (sum4 fun i => c i * bundle p y x i j) = ∑ k, if x k = j then c (y k) * p k else 0 := by
  have h : ∀ k, (if x k = j then c (y k) * p k else 0) =
      sum4 fun i => c i * (if (y k : ℕ) = i ∧ (x k : ℕ) = j then p k else 0) := fun k => by
    rw [sel]; simp only [Fin.ext_iff]
  simp only [h, bundle, sum4, mul_sum, sum_add_distrib]

theorem L_bundle (p : J → ℝ) (y x : J → Fin 4) (j : Fin 4) :
    L (bundle p y x) j = load p x j := by
  have := sum4_bundle p y x (fun _ => 1) j
  simpa [L, load] using this

theorem R_bundle (p : J → ℝ) (y x : J → Fin 4) (i : Fin 4) :
    R (bundle p y x) i = load p y i := by
  rw [← L_bundle p x y i]; simp only [R, L, bundle_comm p y x]

theorem colS_bundle (p : J → ℝ) (y x : J → Fin 4) (s : ℕ) (j : Fin 4) :
    colS (bundle p y x) s j = part p x j (fun k => bit s (y k) = 1) := by
  rw [colS, sum4_bundle p y x (fun i => (bit s i : ℝ)) j, part]
  refine sum_congr rfl fun k _ => ?_
  have hb : bit s (y k) = 0 ∨ bit s (y k) = 1 := by rw [bit_eq]; omega
  by_cases h : x k = j <;> rcases hb with hb | hb <;> simp [h, hb]

theorem rowS_bundle (p : J → ℝ) (y x : J → Fin 4) (s : ℕ) (i : Fin 4) :
    rowS (bundle p y x) s i = part p y i (fun k => bit s (x k) = 1) := by
  rw [← colS_bundle p x y s i]; simp only [rowS, colS, bundle_comm p y x]

/-- The scaled and sorted case. -/
theorem sorted_bound (h : Claim rootState) {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) {x y : J → Fin 4}
    (hx : ∀ z, energy p x ≤ energy p z) (hy : ∀ i, load p y i ≤ 9216)
    (hy' : ∀ z, (∀ i, load p z i ≤ 9216) → energy p y ≤ energy p z)
    (hR : Monotone (load p y)) (hL : Antitone (load p x)) (h3 : load p y 3 = 9216) :
    load p x 0 ≤ 10240 := by
  have eR := R_bundle p y x
  have eL := L_bundle p y x
  have H : Hyp (bundle p y x) := by
    refine ⟨fun i _ j _ => sum_nonneg fun k _ => by split_ifs <;> simp [hp], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have a := hR (show (0 : Fin 4) ≤ 1 by decide)
      have b := hR (show (1 : Fin 4) ≤ 2 by decide)
      have c := hR (show (2 : Fin 4) ≤ 3 by decide)
      rw [← eR, ← eR] at a b c
      exact ⟨a, b, c⟩
    · have a := hL (show (0 : Fin 4) ≤ 1 by decide)
      have b := hL (show (1 : Fin 4) ≤ 2 by decide)
      have c := hL (show (2 : Fin 4) ≤ 3 by decide)
      rw [← eL, ← eL] at a b c
      exact ⟨a, b, c⟩
    · rw [← h3, ← eR]; rfl
    · intro a b hab hb s t
      have ea := eL ⟨a, hab.trans hb⟩
      have eb := eL ⟨b, hb⟩
      have sa := colS_bundle p y x s ⟨a, hab.trans hb⟩
      have sb := colS_bundle p y x t ⟨b, hb⟩
      simp only at ea eb sa sb
      rw [ea, eb, sa, sb]
      exact either_or (P := fun _ => True) (by simp [Fin.ext_iff, hab.ne]) _ _
        (fun z _ => hx z) (fun _ _ => trivial)
    · intro a b hab ha s t
      have hne : (⟨a, ha⟩ : Fin 4) ≠ ⟨b, hab.trans ha⟩ := by simp [Fin.ext_iff, hab.ne']
      have ea := eR ⟨a, ha⟩
      have eb := eR ⟨b, hab.trans ha⟩
      have sa := rowS_bundle p y x s ⟨a, ha⟩
      have sb := rowS_bundle p y x t ⟨b, hab.trans ha⟩
      simp only at ea eb sa sb
      rw [ea, eb, sa, sb]
      refine either_or (P := fun z => ∀ i, load p z i ≤ 9216) hne _ _ hy' ?_
      intro d1 d2 i
      rw [load_swap p y hne]
      have la := hy ⟨a, ha⟩
      have li := hy i
      split_ifs with h1 h2
      · subst h1; linarith
      · subst h2; linarith
      · linarith
    · have e1 : energy p x ≤ energy p y := hx y
      simp only [energy, Fin.sum_univ_four, ← eL, ← eR] at e1
      exact e1
  have := bound_of_root h H
  rw [← eL]; exact this

/-- Everything except the case tree. -/
theorem bound_of_claim (h : Claim rootState) (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (x : J → Fin 4)
    (hx : ∀ z, energy p x ≤ energy p z) (y : J → Fin 4) (C : ℝ) (hy : ∀ i, load p y i ≤ C)
    (i : Fin 4) : load p x i ≤ (10 / 9) * C := by
  classical
  -- a schedule of least energy among those with all loads at most `C`
  obtain ⟨w, hw, hwm⟩ := (univ.filter fun z : J → Fin 4 => ∀ i, load p z i ≤ C).exists_min_image
    (energy p) ⟨y, by simpa using hy⟩
  simp only [mem_filter, mem_univ, true_and] at hw hwm
  -- sort the machines of both schedules
  set τ := Tuple.sort (load p w) with hτ
  set σ := Tuple.sort (fun i => -load p x i) with hσ
  have mτ : Monotone (load p w ∘ τ) := Tuple.monotone_sort _
  have mσ : Monotone ((fun i => -load p x i) ∘ σ) := Tuple.monotone_sort _
  set U := load p w (τ 3) with hU
  have hUC : U ≤ C := hw _
  have hwU : ∀ i, load p w i ≤ U := fun i => by
    have := mτ (show τ.symm i ≤ 3 from Fin.le_last _)
    simpa using this
  have hx0 : load p x i ≤ load p x (σ 0) := by
    have := mσ (Fin.zero_le (σ.symm i))
    simpa using this
  have U0 : 0 ≤ U := load_nonneg hp w _
  rcases U0.eq_or_lt with hz | hpos
  · have t : ∑ i, load p x i ≤ 0 := by
      rw [sum_load, ← sum_load p w]
      exact sum_nonpos fun i _ => (hwU i).trans hz.ge
    have : load p x i ≤ ∑ i, load p x i :=
      single_le_sum (f := load p x) (fun i _ => load_nonneg hp x i) (mem_univ i)
    linarith
  · have cpos : 0 < 9216 / U := by positivity
    have cU : 9216 / U * U = 9216 := by field_simp
    have scale : ∀ {r : ℝ}, 9216 / U * r ≤ 9216 ↔ r ≤ U := fun {r} => by
      rw [show (9216 / U * r ≤ 9216) ↔ (9216 / U * r ≤ 9216 / U * U) by rw [cU]]
      exact mul_le_mul_iff_right₀ cpos
    have key := sorted_bound h (p := fun j => 9216 / U * p j)
      (fun j => mul_nonneg cpos.le (hp j)) (x := fun j => σ.symm (x j)) (y := fun j => τ.symm (w j))
      (fun z => by
        rw [energy_perm, energy_smul, energy_smul]
        exact mul_le_mul_of_nonneg_left (hx z) (sq_nonneg _))
      (fun i => by rw [load_perm, load_smul, scale]; exact hwU _)
      (fun z hz => by
        rw [energy_perm, energy_smul, energy_smul]
        refine mul_le_mul_of_nonneg_left (hwm z fun i => ?_) (sq_nonneg _)
        have := hz i
        rw [load_smul, scale] at this
        exact this.trans hUC)
      (fun a b hab => by
        rw [load_perm, load_perm, load_smul, load_smul]
        exact mul_le_mul_of_nonneg_left (mτ hab) cpos.le)
      (fun a b hab => by
        rw [load_perm, load_perm, load_smul, load_smul]
        exact mul_le_mul_of_nonneg_left (neg_le_neg_iff.1 (mσ hab)) cpos.le)
      (by rw [load_perm, load_smul]; exact cU)
    rw [load_perm, load_smul, div_mul_eq_mul_div, div_le_iff₀ hpos] at key
    linarith

end FourMachines
