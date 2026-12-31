import Mathlib

/-!
# Lemma K and Theorem 1 of PROOF.md, section 5

`load`, `IsMakespan`, `sumsq` and `IsLinf` are the definitions used in the statements.

`s j` is the size of job `j`, `C` the best makespan, `j0` the job called `p` in PROOF.md
(a smallest job of the whole instance), `C/4 < s j0 ≤ C/3`. Loads are not scaled: `C` need not be 1.

The proof is a minimum argument. A state is a schedule of the jobs other than `j0` in which
machine `c0` holds exactly two jobs, both at most `C/2`. If the larger one is above `C - 2p`,
the weights give another machine `{u, v}` with `u` smaller than it, and exchanging the two gives
a state with a smaller load on `c0`. So in a state with least load on `c0` both jobs are at most
`C - 2p`, and `j0` can be put there. In this file all weights are multiplied by 6, to have integers.
-/

namespace LeastSquaresSchedules

/-- Size of part `i` under the assignment `σ`: the sum of the numbers sent to it. -/
def load {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (i : Fin m) : ℝ :=
  ∑ j, if σ j = i then p j else 0

/-- `C` is the makespan of `σ`: the largest part size. -/
def IsMakespan {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (C : ℝ) : Prop :=
  IsGreatest (Set.range (load p σ)) C

/-- Sum of the squares of the part sizes. -/
def sumsq {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) : ℝ :=
  ∑ i, load p σ i ^ 2

/-- `C` is `L_inf`: the least makespan of a partition into `m` parts. -/
def IsLinf {n : ℕ} (m : ℕ) (p : Fin n → ℝ) (C : ℝ) : Prop :=
  IsLeast {D | ∃ σ : Fin n → Fin m, IsMakespan p σ D} C

end LeastSquaresSchedules

namespace LemmaK

open LeastSquaresSchedules Finset

variable {n m : ℕ}

/-- Jobs other than `j0` on machine `i`. -/
def col (j0 : Fin n) (z : Fin n → Fin m) (i : Fin m) : Finset (Fin n) :=
  univ.filter fun j => j ≠ j0 ∧ z j = i

/-- Load of machine `i` when job `j0` is taken away. -/
def rest (s : Fin n → ℝ) (j0 : Fin n) (z : Fin n → Fin m) (i : Fin m) : ℝ :=
  ∑ j ∈ col j0 z i, s j

/-- Six times the weight used in PROOF.md, for the threshold `th`. Here `p` is the smallest size. -/
noncomputable def W (C p th x : ℝ) : ℝ :=
  if x < th then 2 else if x ≤ C - th then 3 else if x ≤ C - p then 4 else 6

lemma mem_col {j0 : Fin n} {z : Fin n → Fin m} {i : Fin m} {j : Fin n} :
    j ∈ col j0 z i ↔ j ≠ j0 ∧ z j = i := by simp [col]

lemma load_eq (s : Fin n → ℝ) (σ : Fin n → Fin m) (i : Fin m) :
    load s σ i = ∑ j ∈ univ.filter (fun j => σ j = i), s j := by
  rw [load, sum_filter]

lemma W_ge_two (C p th x : ℝ) : 2 ≤ W C p th x := by
  unfold W; split_ifs <;> norm_num

/-- A set of jobs that fits on a machine has weight at most 6 (that is, 1). -/
lemma bin_weight {s : Fin n → ℝ} {C p th : ℝ} (hp4 : C / 4 < p) (hp3 : p ≤ C / 3)
    (hth : C - 2 * p < th) (hth2 : th ≤ C / 2) (S : Finset (Fin n))
    (hS : ∀ j ∈ S, p ≤ s j) (hfit : ∑ j ∈ S, s j ≤ C) :
    ∑ j ∈ S, W C p th (s j) ≤ 6 := by
  have hcard : S.card ≤ 3 := by
    by_contra h
    have h4 : (4 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 4 ≤ S.card)
    have := card_nsmul_le_sum S s p hS
    rw [nsmul_eq_mul] at this
    nlinarith
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hc with h | h | h | h
  · rw [card_eq_zero] at h; subst h; simp
  · obtain ⟨a, rfl⟩ := card_eq_one.1 h
    simp only [sum_singleton]
    unfold W; split_ifs <;> norm_num
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    rw [sum_pair hab] at hfit ⊢
    unfold W; split_ifs <;> first | (norm_num; done) | (exfalso; linarith)
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    have hc := hS c (by simp)
    have e : ∀ f : Fin n → ℝ, ∑ j ∈ ({a, b, c} : Finset (Fin n)), f j = f a + (f b + f c) := by
      intro f
      rw [sum_insert (by simp [hab, hac]), sum_pair hbc]
    rw [e] at hfit ⊢
    unfold W
    rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]
    norm_num

/-- A machine with load above `C - p` and weight below 6 has exactly two jobs `u`, `v`, with
`u < th` and `v ≤ C - th`. -/
lemma deficient {s : Fin n → ℝ} {C p th : ℝ} (hp3 : p ≤ C / 3)
    (hth : C - 2 * p < th) (hth2 : th ≤ C / 2) (S : Finset (Fin n))
    (hload : C - p < ∑ j ∈ S, s j) (hw : ∑ j ∈ S, W C p th (s j) < 6) :
    ∃ u v, u ≠ v ∧ S = {u, v} ∧ s u < th ∧ s v ≤ C - th := by
  have hcard : S.card < 3 := by
    by_contra h
    have h3 : (3 : ℝ) ≤ S.card := by exact_mod_cast (by omega : 3 ≤ S.card)
    have := card_nsmul_le_sum S (fun j => W C p th (s j)) 2 (fun j _ => W_ge_two _ _ _ _)
    rw [nsmul_eq_mul] at this
    linarith
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hc with h | h | h
  · rw [card_eq_zero] at h; subst h
    simp only [sum_empty] at hload
    exfalso; linarith
  · obtain ⟨a, rfl⟩ := card_eq_one.1 h
    simp only [sum_singleton] at hload hw
    exfalso
    unfold W at hw
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)] at hw
    linarith
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h
    rw [sum_pair hab] at hload hw
    by_cases h1 : s a < th ∧ s b ≤ C - th
    · exact ⟨a, b, hab, rfl, h1.1, h1.2⟩
    by_cases h2 : s b < th ∧ s a ≤ C - th
    · exact ⟨b, a, hab.symm, pair_comm a b, h2.1, h2.2⟩
    exfalso
    unfold W at hw
    split_ifs at hw <;> first
      | (norm_num at hw; done)
      | (exact h1 ⟨by linarith, by linarith⟩)
      | (exact h2 ⟨by linarith, by linarith⟩)

/-- The total weight of the machines without `j0` is at most `6 m - 2`. -/
lemma total_weight {s : Fin n → ℝ} {C th : ℝ} {j0 : Fin n} (hmin : ∀ j, s j0 ≤ s j)
    (hp4 : C / 4 < s j0) (hp3 : s j0 ≤ C / 3)
    (hth : C - 2 * s j0 < th) (hth2 : th ≤ C / 2)
    (τ : Fin n → Fin m) (hτ : ∀ i, load s τ i ≤ C) (z : Fin n → Fin m) :
    ∑ i, ∑ j ∈ col j0 z i, W C (s j0) th (s j) ≤ 6 * m - 2 := by
  set w : Fin n → ℝ := fun j => W C (s j0) th (s j) with hw
  have h1 : ∑ j, w j ≤ 6 * m := by
    rw [← sum_fiberwise univ τ w]
    calc ∑ i, ∑ j ∈ univ.filter (fun j => τ j = i), w j ≤ ∑ _i : Fin m, (6 : ℝ) :=
          sum_le_sum fun i _ => bin_weight hp4 hp3 hth hth2 _ (fun j _ => hmin j)
            (by rw [← load_eq]; exact hτ i)
      _ = 6 * m := by simp [mul_comm]
  have h2 : ∑ i, ∑ j ∈ col j0 z i, w j = ∑ j ∈ univ.erase j0, w j := by
    rw [← sum_fiberwise (univ.erase j0) z w]
    refine sum_congr rfl fun i _ => sum_congr ?_ fun _ _ => rfl
    ext j; simp [mem_col]
  have h3 : w j0 = 2 := by
    simp only [hw, W]; rw [ite_eq_left (by linarith)]
  have h4 := add_sum_erase univ w (mem_univ j0)
  change ∑ i, ∑ j ∈ col j0 z i, w j ≤ _
  rw [h2]; linarith

/-- The schedule in which `j0` is put on machine `c`. -/
lemma load_update (s : Fin n → ℝ) (j0 : Fin n) (z : Fin n → Fin m) (c i : Fin m) :
    load s (Function.update z j0 c) i = rest s j0 z i + if i = c then s j0 else 0 := by
  have h : load s (Function.update z j0 c) i =
      (if c = i then s j0 else 0) + ∑ j ∈ univ.erase j0, if z j = i then s j else 0 := by
    rw [load, ← add_sum_erase univ _ (mem_univ j0)]
    congr 1
    · simp
    · refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have h2 : rest s j0 z i = ∑ j ∈ univ.erase j0, if z j = i then s j else 0 := by
    rw [rest, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp [mem_col]
  rw [h, h2, add_comm]
  simp only [eq_comm]

/-- `z'` is a state (see the top of the file), for the start schedule `z` and the machine `c0`. -/
def State (s : Fin n → ℝ) (C : ℝ) (j0 : Fin n) (z : Fin n → Fin m) (c0 : Fin m)
    (z' : Fin n → Fin m) : Prop :=
  (∃ x y, x ≠ y ∧ col j0 z' c0 = {x, y} ∧ s x ≤ C / 2 ∧ s y ≤ C / 2) ∧
  (∀ i, i ≠ c0 → C - s j0 < rest s j0 z' i) ∧
  ∑ i ∈ univ.erase c0, (C - rest s j0 z' i) ^ 2 ≤ ∑ i ∈ univ.erase c0, (C - rest s j0 z i) ^ 2

/-- The exchange step: a state in which the larger job `x` on `c0` is above `C - 2p` can be changed
into a state with a smaller load on `c0`. -/
lemma step {s : Fin n → ℝ} {C : ℝ} {j0 : Fin n} (hmin : ∀ j, s j0 ≤ s j)
    (hp4 : C / 4 < s j0) (hp3 : s j0 ≤ C / 3)
    (τ : Fin n → Fin m) (hτ : ∀ i, load s τ i ≤ C) {z z' : Fin n → Fin m} {c0 : Fin m}
    {x y : Fin n} (hxy : x ≠ y) (hcol : col j0 z' c0 = {x, y}) (hx : s x ≤ C / 2)
    (hyx : s y ≤ s x)
    (hload : ∀ i, i ≠ c0 → C - s j0 < rest s j0 z' i)
    (hcost : ∑ i ∈ univ.erase c0, (C - rest s j0 z' i) ^ 2 ≤
      ∑ i ∈ univ.erase c0, (C - rest s j0 z i) ^ 2)
    (hbig : C - 2 * s j0 < s x) :
    ∃ z'', State s C j0 z c0 z'' ∧ rest s j0 z'' c0 < rest s j0 z' c0 := by
  have htot := total_weight hmin hp4 hp3 hbig hx τ hτ z'
  -- another machine of weight below 6
  have hc0w : 5 ≤ ∑ j ∈ col j0 z' c0, W C (s j0) (s x) (s j) := by
    rw [hcol, sum_pair hxy]
    have h1 : W C (s j0) (s x) (s x) = 3 := by
      unfold W; rw [ite_eq_right (lt_irrefl _), ite_eq_left (by linarith)]
    have h2 := W_ge_two C (s j0) (s x) (s y)
    linarith
  obtain ⟨c, hc, hcw⟩ : ∃ c, c ≠ c0 ∧ ∑ j ∈ col j0 z' c, W C (s j0) (s x) (s j) < 6 := by
    by_contra hno
    push Not at hno
    have h1 := add_sum_erase univ (fun i => ∑ j ∈ col j0 z' i, W C (s j0) (s x) (s j))
      (mem_univ c0)
    have h2 : ∑ _i ∈ univ.erase c0, (6 : ℝ) ≤
        ∑ i ∈ univ.erase c0, ∑ j ∈ col j0 z' i, W C (s j0) (s x) (s j) :=
      sum_le_sum fun i hi => hno i (ne_of_mem_erase hi)
    have h3 := add_sum_erase univ (fun _ : Fin m => (6 : ℝ)) (mem_univ c0)
    have h4 : ∑ _i : Fin m, (6 : ℝ) = 6 * m := by simp [mul_comm]
    linarith
  obtain ⟨u, v, huv, hcuv, hu, hv⟩ := deficient hp3 hbig hx _ (hload c hc) hcw
  have hxm : x ∈ col j0 z' c0 := by rw [hcol]; simp
  have hym : y ∈ col j0 z' c0 := by rw [hcol]; simp
  have hum : u ∈ col j0 z' c := by rw [hcuv]; simp
  have hvm : v ∈ col j0 z' c := by rw [hcuv]; simp
  have hdis : ∀ {a b}, a ∈ col j0 z' c0 → b ∈ col j0 z' c → a ≠ b := by
    rintro a b ha hb rfl
    exact hc ((mem_col.1 hb).2.symm.trans (mem_col.1 ha).2)
  have hxu := hdis hxm hum
  have hxv := hdis hxm hvm
  have hyu := hdis hym hum
  have hyv := hdis hym hvm
  -- exchange x and u
  let z'' : Fin n → Fin m := Function.update (Function.update z' x c) u c0
  have zu : z'' u = c0 := by simp [z'']
  have zx : z'' x = c := by simp [z'', Function.update_of_ne hxu]
  have zo : ∀ j, j ≠ x → j ≠ u → z'' j = z' j := by
    intro j h1 h2; simp [z'', Function.update_of_ne h1, Function.update_of_ne h2]
  have in0 : ∀ j, (j ≠ j0 ∧ z' j = c0) ↔ (j = x ∨ j = y) := by
    intro j; rw [← mem_col, hcol]; simp
  have inc : ∀ j, (j ≠ j0 ∧ z' j = c) ↔ (j = u ∨ j = v) := by
    intro j; rw [← mem_col, hcuv]; simp
  have col0 : col j0 z'' c0 = {u, y} := by
    ext j
    rw [mem_col, mem_insert, mem_singleton]
    by_cases h1 : j = u
    · subst h1; simp [zu, (mem_col.1 hum).1]
    by_cases h2 : j = x
    · subst h2; simp [zx, hc, h1, hxy]
    · rw [zo j h2 h1, in0]; simp [h1, h2]
  have colc : col j0 z'' c = {x, v} := by
    ext j
    rw [mem_col, mem_insert, mem_singleton]
    by_cases h1 : j = u
    · subst h1; simp [zu, hc.symm, huv, hxu.symm]
    by_cases h2 : j = x
    · subst h2; simp [zx, (mem_col.1 hxm).1]
    · rw [zo j h2 h1, inc]; simp [h1, h2]
  have colo : ∀ i, i ≠ c0 → i ≠ c → col j0 z'' i = col j0 z' i := by
    intro i h0 h1
    ext j
    rw [mem_col, mem_col]
    by_cases h2 : j = u
    · subst h2; simp [zu, h0.symm, (mem_col.1 hum).2, h1.symm]
    by_cases h3 : j = x
    · subst h3; simp [zx, h1.symm, (mem_col.1 hxm).2, h0.symm]
    · rw [zo j h3 h2]
  have r0 : rest s j0 z'' c0 = s u + s y := by rw [rest, col0, sum_pair hyu.symm]
  have r0' : rest s j0 z' c0 = s x + s y := by rw [rest, hcol, sum_pair hxy]
  have rc : rest s j0 z'' c = s x + s v := by rw [rest, colc, sum_pair hxv]
  have rc' : rest s j0 z' c = s u + s v := by rw [rest, hcuv, sum_pair huv]
  have ro : ∀ i, i ≠ c0 → i ≠ c → rest s j0 z'' i = rest s j0 z' i := by
    intro i h0 h1; rw [rest, rest, colo i h0 h1]
  refine ⟨z'', ⟨⟨u, y, hyu.symm, col0, by linarith, by linarith⟩, ?_, ?_⟩, by linarith⟩
  · intro i hi
    by_cases h : i = c
    · subst h
      have := hload i hi
      linarith
    · rw [ro i hi h]; exact hload i hi
  · refine le_trans (sum_le_sum fun i hi => ?_) hcost
    have hi := ne_of_mem_erase hi
    by_cases h : i = c
    · subst h
      rw [rc, rc']
      nlinarith
    · rw [ro i hi h]

/-- **Lemma K.** Let `j0` be a smallest job, `C/4 < s j0 ≤ C/3`, and let all jobs together fit
with loads at most `C` (schedule `τ`). For every schedule `z` of the jobs other than `j0`
(`z j0` is ignored) there is a schedule `σ'` of all jobs whose cost is at most
`cost z + (C - 3 p)^2`, where cost is `∑ (C - load)^2`. -/
theorem lemmaK (s : Fin n → ℝ) (C : ℝ) (j0 : Fin n) (hmin : ∀ j, s j0 ≤ s j)
    (hp4 : C / 4 < s j0) (hp3 : s j0 ≤ C / 3)
    (τ : Fin n → Fin m) (hτ : ∀ i, load s τ i ≤ C) (z : Fin n → Fin m) :
    ∃ σ' : Fin n → Fin m,
      ∑ i, (C - load s σ' i) ^ 2 ≤ ∑ i, (C - rest s j0 z i) ^ 2 + (C - 3 * s j0) ^ 2 := by
  have hp0 : 0 < s j0 := by linarith
  by_cases hroom : ∃ c, rest s j0 z c ≤ C - s j0
  · obtain ⟨c, hc⟩ := hroom
    refine ⟨Function.update z j0 c, ?_⟩
    have : ∑ i, (C - load s (Function.update z j0 c) i) ^ 2 ≤ ∑ i, (C - rest s j0 z i) ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      rw [load_update]
      split_ifs with h
      · subst h; nlinarith
      · simp
    linarith [sq_nonneg (C - 3 * s j0)]
  push Not at hroom
  -- the start: a machine of weight below 6 for th = C/2
  have hth : C - 2 * s j0 < C / 2 := by linarith
  have htot := total_weight hmin hp4 hp3 hth le_rfl τ hτ z
  obtain ⟨c0, hc0⟩ : ∃ c, ∑ j ∈ col j0 z c, W C (s j0) (C / 2) (s j) < 6 := by
    by_contra hno
    push Not at hno
    have h2 : ∑ _i : Fin m, (6 : ℝ) ≤ ∑ i, ∑ j ∈ col j0 z i, W C (s j0) (C / 2) (s j) :=
      sum_le_sum fun i _ => hno i
    have h4 : ∑ _i : Fin m, (6 : ℝ) = 6 * m := by simp [mul_comm]
    linarith
  obtain ⟨u, v, huv, hcuv, hu, hv⟩ := deficient hp3 hth le_rfl _ (hroom c0) hc0
  have hstart : State s C j0 z c0 z :=
    ⟨⟨u, v, huv, hcuv, hu.le, by linarith⟩, fun i _ => hroom i, le_rfl⟩
  -- in a state with least load on c0 both jobs are at most C - 2p
  obtain ⟨z', hz', hleast⟩ := Set.exists_min_image {z' | State s C j0 z c0 z'}
    (fun z' => rest s j0 z' c0) (Set.toFinite _) ⟨z, hstart⟩
  obtain ⟨⟨x, y, hxy, hcol, hx, hy⟩, hload, hcost⟩ := hz'
  have hend : s x ≤ C - 2 * s j0 ∧ s y ≤ C - 2 * s j0 := by
    by_contra hno
    have : ∃ z'', State s C j0 z c0 z'' ∧ rest s j0 z'' c0 < rest s j0 z' c0 := by
      rcases le_total (s y) (s x) with h | h
      · refine step hmin hp4 hp3 τ hτ hxy hcol hx h hload hcost ?_
        by_contra h'; push Not at h'; exact hno ⟨h', h.trans h'⟩
      · refine step hmin hp4 hp3 τ hτ hxy.symm (hcol.trans (pair_comm x y)) hy h hload hcost ?_
        by_contra h'; push Not at h'; exact hno ⟨h.trans h', h'⟩
    obtain ⟨z'', h1, h2⟩ := this
    exact absurd (hleast z'' h1) (not_le.2 h2)
  refine ⟨Function.update z' j0 c0, ?_⟩
  have hr : rest s j0 z' c0 = s x + s y := by rw [rest, hcol, sum_pair hxy]
  have e1 := add_sum_erase univ (fun i => (C - load s (Function.update z' j0 c0) i) ^ 2)
    (mem_univ c0)
  have e2 := add_sum_erase univ (fun i => (C - rest s j0 z i) ^ 2) (mem_univ c0)
  have e3 : ∑ i ∈ univ.erase c0, (C - load s (Function.update z' j0 c0) i) ^ 2 =
      ∑ i ∈ univ.erase c0, (C - rest s j0 z' i) ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    rw [load_update, ite_eq_right (ne_of_mem_erase hi), add_zero]
  have e4 : (C - load s (Function.update z' j0 c0) c0) ^ 2 ≤ (C - 3 * s j0) ^ 2 := by
    rw [load_update, ite_eq_left rfl, hr]
    have h1 := hmin x
    have h2 := hmin y
    apply sq_le_sq'
    · linarith [hend.1, hend.2]
    · linarith
  have e5 : 0 ≤ (C - rest s j0 z c0) ^ 2 := sq_nonneg _
  linarith

/-- Cost and sum of squares differ by a constant. -/
lemma cost_eq (s : Fin n → ℝ) (C : ℝ) (σ : Fin n → Fin m) :
    ∑ i, (C - load s σ i) ^ 2 = m * C ^ 2 - 2 * C * ∑ j, s j + sumsq s σ := by
  have h : ∑ i, load s σ i = ∑ j, s j := by
    simp only [load_eq]; exact sum_fiberwise univ σ s
  have : ∀ i, (C - load s σ i) ^ 2 = C ^ 2 - 2 * C * load s σ i + load s σ i ^ 2 := by
    intro i; ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h, sumsq]
  simp

/-- **Theorem 1**, in the form without division by `C`. -/
theorem theorem1_aux (s : Fin n → ℝ) (C X : ℝ) (σ : Fin n → Fin m)
    (hopt : ∀ τ : Fin n → Fin m, sumsq s σ ≤ sumsq s τ)
    (j0 : Fin n) (hX : load s σ (σ j0) = X) (hmin : ∀ j, s j0 ≤ s j)
    (hp4 : C / 4 < s j0) (hp3 : s j0 ≤ C / 3)
    (τ : Fin n → Fin m) (hτ : ∀ i, load s τ i ≤ C) :
    s j0 * (2 * (X - C) - s j0) ≤ (C - 3 * s j0) ^ 2 := by
  obtain ⟨σ', h⟩ := lemmaK s C j0 hmin hp4 hp3 τ hτ σ
  have h1 := cost_eq s C σ
  have h2 := cost_eq s C σ'
  have h3 := hopt σ'
  have hl : ∀ i, load s σ i = rest s j0 σ i + if i = σ j0 then s j0 else 0 := by
    intro i
    have := load_update s j0 σ (σ j0) i
    rwa [Function.update_eq_self] at this
  have e1 := add_sum_erase univ (fun i => (C - load s σ i) ^ 2) (mem_univ (σ j0))
  have e2 := add_sum_erase univ (fun i => (C - rest s j0 σ i) ^ 2) (mem_univ (σ j0))
  have e3 : ∑ i ∈ univ.erase (σ j0), (C - load s σ i) ^ 2 =
      ∑ i ∈ univ.erase (σ j0), (C - rest s j0 σ i) ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    rw [hl, ite_eq_right (ne_of_mem_erase hi), add_zero]
  have e4 : rest s j0 σ (σ j0) = X - s j0 := by
    have := hl (σ j0); rw [ite_eq_left rfl] at this; linarith
  rw [hX] at e1
  rw [e4] at e2
  nlinarith

/-- **Theorem 1.** `C` is the best makespan, `σ` a schedule with least sum of squares, `X` its
makespan. If a machine of load `X` contains a job `j0` that is a smallest job of the instance and
`C/4 < p ≤ C/3` for `p = s j0`, then `X ≤ C (1 + q/2 + (1 - 3 q)^2 / (2 q))` with `q = p / C`. -/
theorem theorem1 {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ j, 0 < s j) (C X : ℝ) (hC : IsLinf m s C)
    (σ : Fin n → Fin m) (hopt : ∀ τ : Fin n → Fin m, sumsq s σ ≤ sumsq s τ)
    (hX : IsMakespan s σ X) (j0 : Fin n) (hpeak : load s σ (σ j0) = X)
    (hmin : ∀ j, s j0 ≤ s j) (hp4 : C / 4 < s j0) (hp3 : s j0 ≤ C / 3) :
    X ≤ C * (1 + s j0 / C / 2 + (1 - 3 * (s j0 / C)) ^ 2 / (2 * (s j0 / C))) := by
  have _ := hX
  obtain ⟨⟨τ, hτ⟩, -⟩ := hC
  have hp := hs j0
  have hC0 : 0 < C := by linarith
  have h := theorem1_aux s C X σ hopt j0 hpeak hmin hp4 hp3 τ
    (fun i => hτ.2 (Set.mem_range_self i))
  have e : C * (1 + s j0 / C / 2 + (1 - 3 * (s j0 / C)) ^ 2 / (2 * (s j0 / C))) =
      C + s j0 / 2 + (C - 3 * s j0) ^ 2 / (2 * s j0) := by
    field_simp
  rw [e]
  have h2 : X - C - s j0 / 2 ≤ (C - 3 * s j0) ^ 2 / (2 * s j0) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- Theorem 1, `7/6` for `3C/10 ≤ p ≤ C/3`. -/
theorem theorem1_seven_sixths {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ j, 0 < s j) (C X : ℝ)
    (hC : IsLinf m s C)
    (σ : Fin n → Fin m) (hopt : ∀ τ : Fin n → Fin m, sumsq s σ ≤ sumsq s τ)
    (hX : IsMakespan s σ X) (j0 : Fin n) (hpeak : load s σ (σ j0) = X)
    (hmin : ∀ j, s j0 ≤ s j) (hp : 3 * C / 10 ≤ s j0) (hp3 : s j0 ≤ C / 3) :
    X ≤ 7 * C / 6 := by
  have _ := hX
  obtain ⟨⟨τ, hτ⟩, -⟩ := hC
  have hp0 := hs j0
  have h := theorem1_aux s C X σ hopt j0 hpeak hmin (by linarith) hp3 τ
    (fun i => hτ.2 (Set.mem_range_self i))
  have h2 : 0 ≤ (s j0 - 3 * C / 10) * (C / 3 - s j0) :=
    mul_nonneg (by linarith) (by linarith)
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos hp0 (sub_pos.2 hcon)]

/-- Theorem 1, `29/24` for `4C/15 ≤ p ≤ C/3`. -/
theorem theorem1_29_24 {n m : ℕ} (s : Fin n → ℝ) (hs : ∀ j, 0 < s j) (C X : ℝ)
    (hC : IsLinf m s C)
    (σ : Fin n → Fin m) (hopt : ∀ τ : Fin n → Fin m, sumsq s σ ≤ sumsq s τ)
    (hX : IsMakespan s σ X) (j0 : Fin n) (hpeak : load s σ (σ j0) = X)
    (hmin : ∀ j, s j0 ≤ s j) (hp : 4 * C / 15 ≤ s j0) (hp3 : s j0 ≤ C / 3) :
    X ≤ 29 * C / 24 := by
  have _ := hX
  obtain ⟨⟨τ, hτ⟩, -⟩ := hC
  have hp0 := hs j0
  have h := theorem1_aux s C X σ hopt j0 hpeak hmin (by linarith) hp3 τ
    (fun i => hτ.2 (Set.mem_range_self i))
  have h2 : 0 ≤ (s j0 - 4 * C / 15) * (3 * C / 8 - s j0) :=
    mul_nonneg (by linarith) (by linarith)
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos hp0 (sub_pos.2 hcon)]

end LemmaK
