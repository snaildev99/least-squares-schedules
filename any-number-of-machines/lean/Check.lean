import LemmaK

/-! Restatement check. The statements are written out again with their own copies of the
definitions, using nothing from `LemmaK.lean`, and are then closed by the theorems proved there. -/

namespace Restated

def load {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (i : Fin m) : ℝ :=
  ∑ j, if σ j = i then p j else 0

def IsMakespan {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (C : ℝ) : Prop :=
  IsGreatest (Set.range (load p σ)) C

def sumsq {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) : ℝ :=
  ∑ i, load p σ i ^ 2

def IsLinf {n : ℕ} (m : ℕ) (p : Fin n → ℝ) (C : ℝ) : Prop :=
  IsLeast {D | ∃ σ : Fin n → Fin m, IsMakespan p σ D} C

/-- Lemma K. The second sum is the cost of `z` with job `j0` taken out. -/
theorem lemmaK : ∀ (n m : ℕ) (s : Fin n → ℝ) (C : ℝ) (j0 : Fin n),
    (∀ j, s j0 ≤ s j) → C / 4 < s j0 → s j0 ≤ C / 3 →
    (∃ τ : Fin n → Fin m, ∀ i, load s τ i ≤ C) →
    ∀ z : Fin n → Fin m, ∃ σ : Fin n → Fin m,
      ∑ i, (C - load s σ i) ^ 2 ≤
        ∑ i, (C - ∑ j with j ≠ j0 ∧ z j = i, s j) ^ 2 + (C - 3 * s j0) ^ 2 :=
  fun _ _ s C j0 h1 h2 h3 ⟨τ, hτ⟩ z => LemmaK.lemmaK s C j0 h1 h2 h3 τ hτ z

/-- Theorem 1. -/
theorem theorem1 : ∀ (n m : ℕ) (s : Fin n → ℝ) (C X : ℝ) (σ : Fin n → Fin m) (j0 : Fin n),
    (∀ j, 0 < s j) → IsLinf m s C →
    (∀ τ : Fin n → Fin m, sumsq s σ ≤ sumsq s τ) → IsMakespan s σ X →
    load s σ (σ j0) = X → (∀ j, s j0 ≤ s j) → C / 4 < s j0 → s j0 ≤ C / 3 →
    X ≤ C * (1 + s j0 / C / 2 + (1 - 3 * (s j0 / C)) ^ 2 / (2 * (s j0 / C))) :=
  fun _ _ s C X σ j0 h1 h2 h3 h4 h5 h6 h7 h8 =>
    LemmaK.theorem1 s h1 C X h2 σ h3 h4 j0 h5 h6 h7 h8

theorem theorem1_seven_sixths :
    ∀ (n m : ℕ) (s : Fin n → ℝ) (C X : ℝ) (σ : Fin n → Fin m) (j0 : Fin n),
    (∀ j, 0 < s j) → IsLinf m s C →
    (∀ τ : Fin n → Fin m, sumsq s σ ≤ sumsq s τ) → IsMakespan s σ X →
    load s σ (σ j0) = X → (∀ j, s j0 ≤ s j) → 3 * C / 10 ≤ s j0 → s j0 ≤ C / 3 →
    X ≤ 7 * C / 6 :=
  fun _ _ s C X σ j0 h1 h2 h3 h4 h5 h6 h7 h8 =>
    LemmaK.theorem1_seven_sixths s h1 C X h2 σ h3 h4 j0 h5 h6 h7 h8

theorem theorem1_29_24 :
    ∀ (n m : ℕ) (s : Fin n → ℝ) (C X : ℝ) (σ : Fin n → Fin m) (j0 : Fin n),
    (∀ j, 0 < s j) → IsLinf m s C →
    (∀ τ : Fin n → Fin m, sumsq s σ ≤ sumsq s τ) → IsMakespan s σ X →
    load s σ (σ j0) = X → (∀ j, s j0 ≤ s j) → 4 * C / 15 ≤ s j0 → s j0 ≤ C / 3 →
    X ≤ 29 * C / 24 :=
  fun _ _ s C X σ j0 h1 h2 h3 h4 h5 h6 h7 h8 =>
    LemmaK.theorem1_29_24 s h1 C X h2 σ h3 h4 j0 h5 h6 h7 h8

/-- The hypotheses are not contradictory: three jobs of size 1 on one machine. -/
example : ∃ (n m : ℕ) (s : Fin n → ℝ) (C X : ℝ) (σ : Fin n → Fin m) (j0 : Fin n),
    (∀ j, 0 < s j) ∧ IsLinf m s C ∧ (∀ τ : Fin n → Fin m, sumsq s σ ≤ sumsq s τ) ∧
    IsMakespan s σ X ∧ load s σ (σ j0) = X ∧ (∀ j, s j0 ≤ s j) ∧ 3 * C / 10 ≤ s j0 ∧
    s j0 ≤ C / 3 := by
  have hl : ∀ (τ : Fin 3 → Fin 1) i, load (fun _ => 1) τ i = 3 := by
    intro τ i
    have : ∀ j, τ j = i := fun j => Subsingleton.elim _ _
    simp [load, this]
  have hM : ∀ τ : Fin 3 → Fin 1, IsMakespan (fun _ => 1) τ 3 := fun τ =>
    ⟨⟨0, hl τ 0⟩, by rintro _ ⟨i, rfl⟩; exact (hl τ i).le⟩
  refine ⟨3, 1, fun _ => 1, 3, 3, fun _ => 0, 0, fun _ => one_pos, ⟨⟨fun _ => 0, hM _⟩, ?_⟩,
    fun τ => ?_, hM _, hl _ _, fun _ => le_rfl, by norm_num, by norm_num⟩
  · rintro D ⟨τ, hτ⟩
    exact ((hM τ).unique hτ).le
  · simp [sumsq, hl]

end Restated

#print axioms Restated.lemmaK
#print axioms Restated.theorem1
#print axioms Restated.theorem1_seven_sixths
#print axioms Restated.theorem1_29_24
