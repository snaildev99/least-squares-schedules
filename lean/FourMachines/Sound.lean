import Mathlib.Tactic
import Mathlib.Basic.Real.Basic
import FourMachines.Checker

/-! # Soundness of the certificate checker over the real numbers -/

namespace FourMachines

/-- Sum over the four indices. -/
def sum4 (f : ℕ → ℝ) : ℝ := f 0 + f 1 + f 2 + f 3

/-- Row sum: load of machine `i` in the best-makespan schedule. -/
def R (W : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := sum4 fun j => W i j

/-- Column sum: load of machine `j` in the least-energy schedule. -/
def L (W : ℕ → ℕ → ℝ) (j : ℕ) : ℝ := sum4 fun i => W i j

/-- Total of the cells `(i, p)` with `i ∈ s`. -/
def colS (W : ℕ → ℕ → ℝ) (s p : ℕ) : ℝ := sum4 fun i => (bit s i : ℝ) * W i p

/-- Total of the cells `(p, j)` with `j ∈ s`. -/
def rowS (W : ℕ → ℕ → ℝ) (s p : ℕ) : ℝ := sum4 fun j => (bit s j : ℝ) * W p j

/-- What the two schedules give (sizes scaled so that the best makespan is 9216). -/
structure Hyp (W : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ i < 4, ∀ j < 4, 0 ≤ W i j
  rows : R W 0 ≤ R W 1 ∧ R W 1 ≤ R W 2 ∧ R W 2 ≤ R W 3
  cols : L W 1 ≤ L W 0 ∧ L W 2 ≤ L W 1 ∧ L W 3 ≤ L W 2
  top : R W 3 = 9216
  col : ∀ p q, p < q → q < 4 → ∀ s t,
    colS W s p ≤ colS W t q ∨ colS W t q + L W p ≤ colS W s p + L W q
  row : ∀ p q, q < p → p < 4 → ∀ s t,
    rowS W s p ≤ rowS W t q ∨ rowS W t q + R W p ≤ rowS W s p + R W q
  energy : (sum4 fun j => L W j ^ 2) ≤ sum4 fun i => R W i ^ 2

/-- A linear form with natural-number coefficients, evaluated at `W`. -/
def lin (W : ℕ → ℕ → ℝ) (a : ℕ → ℕ → ℕ → ℕ) : ℝ :=
  sum4 fun i => sum4 fun j => (a i j (4 * i + j) : ℝ) * W i j

/-- Meaning of a fact. -/
def Fact.Holds (W : ℕ → ℕ → ℝ) (f : Fact) : Prop :=
  lin W (lc f) + lk f ≤ lin W (rc f) + rk f

/-- Meaning of a box. -/
structure Box.Holds (W : ℕ → ℕ → ℝ) (b : Box) : Prop where
  l0 : (b.l0 : ℝ) ≤ R W 0
  h0 : R W 0 ≤ b.h0
  l1 : (b.l1 : ℝ) ≤ R W 1
  h1 : R W 1 ≤ b.h1
  l2 : (b.l2 : ℝ) ≤ R W 2
  h2 : R W 2 ≤ b.h2
  l3 : (b.l3 : ℝ) ≤ R W 3
  h3 : R W 3 ≤ b.h3

/-- A case is settled if the goal holds for every `W` in it. -/
def Claim (s : State) : Prop :=
  ∀ W, Hyp W → s.box.Holds W → (∀ c ∈ s.ctx, (Fact.path c).Holds W) → L W 0 ≤ 10240

/-! ## Linear arithmetic of a leaf -/

theorem lin_mono {W : ℕ → ℕ → ℝ} (hW : ∀ i < 4, ∀ j < 4, 0 ≤ W i j) {a b : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ i < 4, ∀ j < 4, a i j (4 * i + j) ≤ b i j (4 * i + j)) : lin W a ≤ lin W b := by
  have k : ∀ i < 4, ∀ j < 4,
      (a i j (4 * i + j) : ℝ) * W i j ≤ (b i j (4 * i + j) : ℝ) * W i j := fun i hi j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h i hi j hj) (hW i hi j hj)
  have r : ∀ i < 4, (sum4 fun j => (a i j (4 * i + j) : ℝ) * W i j) ≤
      sum4 fun j => (b i j (4 * i + j) : ℝ) * W i j := fun i hi =>
    add_le_add (add_le_add (add_le_add (k i hi 0 (by norm_num)) (k i hi 1 (by norm_num)))
      (k i hi 2 (by norm_num))) (k i hi 3 (by norm_num))
  exact add_le_add (add_le_add (add_le_add (r 0 (by norm_num)) (r 1 (by norm_num)))
      (r 2 (by norm_num))) (r 3 (by norm_num))

/-- `∑ multiplier * h fact` over the reals. -/
def rsum (h : Fact → ℝ) : List (ℕ × Fact) → ℝ
  | [] => 0
  | x :: r => (x.1 : ℝ) * h x.2 + rsum h r

theorem rsum_le {h k : Fact → ℝ} : ∀ {fs : List (ℕ × Fact)}, (∀ x ∈ fs, h x.2 ≤ k x.2) →
    rsum h fs ≤ rsum k fs
  | [], _ => le_refl _
  | x :: r, H => add_le_add
      (mul_le_mul_of_nonneg_left (H x (by simp)) (Nat.cast_nonneg _))
      (rsum_le fun y hy => H y (by simp [hy]))

theorem rsum_add (h k : Fact → ℝ) (fs : List (ℕ × Fact)) :
    rsum (fun f => h f + k f) fs = rsum h fs + rsum k fs := by
  induction fs with
  | nil => simp [rsum]
  | cons x r ih => simp only [rsum, ih]; ring

theorem cast_sumF (f : Fact → ℕ) (fs : List (ℕ × Fact)) :
    (sumF f fs : ℝ) = rsum (fun x => (f x : ℝ)) fs := by
  induction fs with
  | nil => simp [rsum, sumF]
  | cons x r ih => simp only [rsum, sumF, Nat.add_eq, Nat.mul_eq]; push_cast; rw [ih]

theorem lin_sumF (W : ℕ → ℕ → ℝ) (a : Fact → ℕ → ℕ → ℕ → ℕ) (fs : List (ℕ × Fact)) :
    lin W (fun i j n => sumF (fun f => a f i j n) fs) = rsum (fun f => lin W (a f)) fs := by
  induction fs with
  | nil => simp [rsum, sumF, lin, sum4]
  | cons x r ih =>
    simp only [rsum]
    rw [← ih]
    simp only [lin, sum4, sumF, Nat.add_eq, Nat.mul_eq]
    push_cast
    ring

theorem leaf_sound {W : ℕ → ℕ → ℝ} (hW : ∀ i < 4, ∀ j < 4, 0 ≤ W i j)
    {fs : List (ℕ × Fact)} {g : ℕ} (hf : ∀ x ∈ fs, x.2.Holds W) (h : coefsOk fs g = true) :
    L W 0 ≤ 10240 := by
  have key := rsum_le (h := fun f => lin W (lc f) + lk f) (k := fun f => lin W (rc f) + rk f) hf
  rw [rsum_add, rsum_add, ← lin_sumF, ← lin_sumF, ← cast_sumF, ← cast_sumF] at key
  simp only [coefsOk, cellOk, constOk, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.mul_eq,
    Nat.zero_add] at h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, k⟩ := h
  have cells := lin_mono (W := W) hW
    (a := fun i j n => (if j = 0 then g else 0) + sumF (fun f => rc f i j n) fs)
    (b := fun i j n => sumF (fun f => lc f i j n) fs) (by
      intro i hi j hj
      interval_cases i <;> interval_cases j <;> simpa using by assumption)
  have e : lin W (fun i j n => (if j = 0 then g else 0) + sumF (fun f => rc f i j n) fs)
      = g * L W 0 + lin W (fun i j n => sumF (fun f => rc f i j n) fs) := by
    simp only [lin, sum4, L]
    push_cast
    simp
    ring
  rw [e] at cells
  have k' : (((if g = 0 then 1 else 0) + sumF rk fs : ℕ) : ℝ) ≤ ((g * 10240 + sumF lk fs : ℕ) : ℝ) := by
    apply Nat.cast_le.2
    by_cases hg : g = 0
    · subst hg; simpa using k
    · simpa [hg] using k
  push_cast at k'
  by_cases hg : g = 0
  · subst hg
    simp at k' cells
    linarith
  · simp only [hg, ite_false] at k'
    have gp : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg
    have : (g : ℝ) * L W 0 ≤ g * 10240 := by linarith
    exact le_of_mul_le_mul_left this gp

/-! ## Bit masks -/

theorem bit_eq (c n : ℕ) : bit c n = c / 2 ^ n % 2 := by
  show Nat.shiftRight c n % 2 = _
  rw [show Nat.shiftRight c n = c / 2 ^ n from Nat.shiftRight_eq_div_pow c n]

theorem bit_lo (a b : ℕ) {n : ℕ} (hn : n < 16) :
    bit (a + 65536 * b) n = bit a n := by
  rw [bit_eq, bit_eq]; interval_cases n <;> omega

theorem bit_hi {a : ℕ} (ha : a < 65536) (b : ℕ) (n : ℕ) :
    bit (a + 65536 * b) (n + 16) = bit b n := by
  rw [bit_eq, bit_eq, pow_add, mul_comm (2 ^ n), ← Nat.div_div_eq_div_mul]
  congr 2; omega

/-- A mask fact is the inequality between its two halves. -/
theorem path_holds {W : ℕ → ℕ → ℝ} {a : ℕ} (ha : a < 65536) (b : ℕ) :
    (Fact.path (a + 65536 * b)).Holds W ↔
      lin W (fun _ _ n => bit a n) ≤ lin W (fun _ _ n => bit b n) := by
  have h1 : lin W (lc (.path (a + 65536 * b))) = lin W (fun _ _ n => bit a n) := by
    simp (disch := norm_num) only [lin, sum4, lc, bit_lo]
  have h2 : lin W (rc (.path (a + 65536 * b))) = lin W (fun _ _ n => bit b n) := by
    simp (disch := norm_num) only [lin, sum4, rc, Nat.add_eq, bit_hi ha]
  simp [Fact.Holds, h1, h2, lk, rk]

theorem cmask_lt : ∀ s < 16, ∀ p < 4, cmask s p < 65536 := by decide +kernel
theorem rmask_lt : ∀ s < 16, ∀ p < 4, rmask s p < 65536 := by decide +kernel
theorem cmask_lt' : ∀ t < 16, ∀ p < 4, ∀ q < 4, p ≠ q → cmask t q + cmask 15 p < 65536 := by
  decide +kernel
theorem rmask_lt' : ∀ t < 16, ∀ p < 4, ∀ q < 4, p ≠ q → rmask t q + rmask 15 p < 65536 := by
  decide +kernel

theorem cmask_bit : ∀ s < 16, ∀ p < 4, ∀ i < 4, ∀ j < 4,
    bit (cmask s p) (4 * i + j) = if j = p then bit s i else 0 := by decide +kernel
theorem rmask_bit : ∀ s < 16, ∀ p < 4, ∀ i < 4, ∀ j < 4,
    bit (rmask s p) (4 * i + j) = if i = p then bit s j else 0 := by decide +kernel
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cmask_bit' : ∀ t < 16, ∀ p < 4, ∀ q < 4, ∀ i < 4, ∀ j < 4, p = q ∨
    bit (cmask t q + cmask 15 p) (4 * i + j) =
      (if j = q then bit t i else 0) + (if j = p then 1 else 0) := by decide +kernel
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem rmask_bit' : ∀ t < 16, ∀ p < 4, ∀ q < 4, ∀ i < 4, ∀ j < 4, p = q ∨
    bit (rmask t q + rmask 15 p) (4 * i + j) =
      (if i = q then bit t j else 0) + (if i = p then 1 else 0) := by decide +kernel

theorem lin_congr {W : ℕ → ℕ → ℝ} {a b : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ i < 4, ∀ j < 4, a i j (4 * i + j) = b i j (4 * i + j)) : lin W a = lin W b := by
  have r : ∀ i < 4, (sum4 fun j => (a i j (4 * i + j) : ℝ) * W i j) =
      sum4 fun j => (b i j (4 * i + j) : ℝ) * W i j := by
    intro i hi
    simp (disch := first | assumption | norm_num) only [sum4, h i hi]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (r 0 (by norm_num))
    (r 1 (by norm_num))) (r 2 (by norm_num))) (r 3 (by norm_num))

theorem lin_cmask (W : ℕ → ℕ → ℝ) {s p : ℕ} (hs : s < 16) (hp : p < 4) :
    lin W (fun _ _ n => bit (cmask s p) n) = colS W s p := by
  rw [lin_congr (b := fun i j _ => if j = p then bit s i else 0)
    fun i hi j hj => cmask_bit s hs p hp i hi j hj]
  interval_cases p <;> simp [lin, sum4, colS]

theorem lin_rmask (W : ℕ → ℕ → ℝ) {s p : ℕ} (hs : s < 16) (hp : p < 4) :
    lin W (fun _ _ n => bit (rmask s p) n) = rowS W s p := by
  rw [lin_congr (b := fun i j _ => if i = p then bit s j else 0)
    fun i hi j hj => rmask_bit s hs p hp i hi j hj]
  interval_cases p <;> simp [lin, sum4, rowS]

theorem lin_cmask' (W : ℕ → ℕ → ℝ) {t p q : ℕ} (ht : t < 16) (hp : p < 4) (hq : q < 4)
    (hpq : p ≠ q) :
    lin W (fun _ _ n => bit (cmask t q + cmask 15 p) n) = colS W t q + L W p := by
  rw [lin_congr (b := fun i j _ => (if j = q then bit t i else 0) + (if j = p then 1 else 0))
    fun i hi j hj => (cmask_bit' t ht p hp q hq i hi j hj).resolve_left hpq]
  interval_cases p <;> interval_cases q <;> simp [lin, sum4, colS, L] <;> ring

theorem lin_rmask' (W : ℕ → ℕ → ℝ) {t p q : ℕ} (ht : t < 16) (hp : p < 4) (hq : q < 4)
    (hpq : p ≠ q) :
    lin W (fun _ _ n => bit (rmask t q + rmask 15 p) n) = rowS W t q + R W p := by
  rw [lin_congr (b := fun i j _ => (if i = q then bit t j else 0) + (if i = p then 1 else 0))
    fun i hi j hj => (rmask_bit' t ht p hp q hq i hi j hj).resolve_left hpq]
  interval_cases p <;> interval_cases q <;> simp [lin, sum4, rowS, R] <;> ring

/-! ## Facts of a leaf -/

theorem mem_iff {c : ℕ} : ∀ {l : List ℕ}, mem c l = true → c ∈ l
  | [], h => by simp [mem] at h
  | x :: r, h => by
    by_cases e : c = x
    · simp [e]
    · have : Nat.beq c x = false := by
        cases hb : Nat.beq c x
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) e
      simp only [mem, this, Bool.cond_false] at h
      exact List.mem_cons_of_mem _ (mem_iff h)

theorem base_holds {W : ℕ → ℕ → ℝ} (H : Hyp W) {c : ℕ} (hc : c ∈ baseFacts) :
    (Fact.base c).Holds W := by
  obtain ⟨r0, r1, r2⟩ := H.rows
  obtain ⟨c0, c1, c2⟩ := H.cols
  simp only [R, L, sum4] at r0 r1 r2 c0 c1 c2
  simp only [baseFacts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Fact.Holds, lin, sum4, lc, rc, lk, rk, bit_eq] <;> linarith

theorem lo_le {W : ℕ → ℕ → ℝ} (H : Hyp W) {b : Box} (hb : b.Holds W) {i v : ℕ} (hi : i < 4)
    (h : loOk b i v = true) : (v : ℝ) ≤ R W i := by
  obtain ⟨r0, r1, r2⟩ := H.rows
  have a0 := hb.l0; have a1 := hb.l1; have a2 := hb.l2; have a3 := hb.l3
  have cst : ∀ {m : ℕ}, v ≤ m → (v : ℝ) ≤ m := fun h => by exact_mod_cast h
  interval_cases i <;> simp [loOk] at h
  · linarith [cst h]
  · rcases h with h | h <;> linarith [cst h]
  · rcases h with h | h | h <;> linarith [cst h]
  · rcases h with h | h | h | h <;> linarith [cst h]

theorem le_hi {W : ℕ → ℕ → ℝ} {b : Box} (hb : b.Holds W) {i v : ℕ} (hi : i < 4)
    (h : hiOk b i v = true) : R W i ≤ v := by
  have a0 := hb.h0; have a1 := hb.h1; have a2 := hb.h2; have a3 := hb.h3
  have cst : ∀ {m : ℕ}, m ≤ v → (m : ℝ) ≤ v := fun h => by exact_mod_cast h
  interval_cases i <;> simp [hiOk, pick] at h <;> linarith [cst h]

theorem hi_holds {W : ℕ → ℕ → ℝ} {i v : ℕ} (hi : i < 4) (h : R W i ≤ v) :
    (Fact.hi i v).Holds W := by
  simp only [R, sum4] at h
  interval_cases i <;> simp [Fact.Holds, lin, sum4, lc, rc, lk, rk] <;> linarith

theorem lo_holds {W : ℕ → ℕ → ℝ} {i v : ℕ} (hi : i < 4) (h : (v : ℝ) ≤ R W i) :
    (Fact.lo i v).Holds W := by
  simp only [R, sum4] at h
  interval_cases i <;> simp [Fact.Holds, lin, sum4, lc, rc, lk, rk] <;> linarith

theorem en_holds {W : ℕ → ℕ → ℝ} (H : Hyp W) {t0 t1 t2 t3 l0 h0 l1 h1 l2 h2 l3 h3 : ℕ}
    (a0 : (l0 : ℝ) ≤ R W 0) (b0 : R W 0 ≤ h0) (a1 : (l1 : ℝ) ≤ R W 1) (b1 : R W 1 ≤ h1)
    (a2 : (l2 : ℝ) ≤ R W 2) (b2 : R W 2 ≤ h2) (a3 : (l3 : ℝ) ≤ R W 3) (b3 : R W 3 ≤ h3) :
    (Fact.en t0 t1 t2 t3 l0 h0 l1 h1 l2 h2 l3 h3).Holds W := by
  have e := H.energy
  have m0 := mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 b0)
  have m1 := mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)
  have m2 := mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2)
  have m3 := mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 b3)
  have s0 := sq_nonneg (L W 0 - t0)
  have s1 := sq_nonneg (L W 1 - t1)
  have s2 := sq_nonneg (L W 2 - t2)
  have s3 := sq_nonneg (L W 3 - t3)
  have el : lin W (lc (.en t0 t1 t2 t3 l0 h0 l1 h1 l2 h2 l3 h3)) =
      2 * t0 * L W 0 + 2 * t1 * L W 1 + 2 * t2 * L W 2 + 2 * t3 * L W 3 := by
    simp [lin, sum4, lc, pick, L]; ring
  have er : lin W (rc (.en t0 t1 t2 t3 l0 h0 l1 h1 l2 h2 l3 h3)) =
      (l0 + h0) * R W 0 + (l1 + h1) * R W 1 + (l2 + h2) * R W 2 + (l3 + h3) * R W 3 := by
    simp [lin, sum4, rc, pick, R]; ring
  rw [Fact.Holds, el, er]
  simp only [sum4] at e
  simp only [lk, rk, Nat.add_eq, Nat.mul_eq]
  push_cast
  nlinarith

theorem fact_sound {W : ℕ → ℕ → ℝ} (H : Hyp W) {b : Box} (hb : b.Holds W) {ctx : List ℕ}
    (hc : ∀ c ∈ ctx, (Fact.path c).Holds W) {f : Fact} (h : factOk b ctx f = true) :
    f.Holds W := by
  cases f with
  | path c => exact hc c (mem_iff h)
  | base c => exact base_holds H (mem_iff h)
  | hi i v =>
    simp only [factOk, Bool.and_eq_true, Nat.blt_eq] at h
    exact hi_holds h.1 (le_hi hb h.1 h.2)
  | lo i v =>
    simp only [factOk, Bool.and_eq_true, Nat.blt_eq] at h
    exact lo_holds h.1 (lo_le H hb h.1 h.2)
  | en =>
    simp only [factOk, Bool.and_eq_true] at h
    obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ := h
    exact en_holds H (lo_le H hb (by norm_num) a0) (le_hi hb (by norm_num) b0)
      (lo_le H hb (by norm_num) a1) (le_hi hb (by norm_num) b1)
      (lo_le H hb (by norm_num) a2) (le_hi hb (by norm_num) b2)
      (lo_le H hb (by norm_num) a3) (le_hi hb (by norm_num) b3)

theorem facts_sound {W : ℕ → ℕ → ℝ} (H : Hyp W) {b : Box} (hb : b.Holds W) {ctx : List ℕ}
    (hc : ∀ c ∈ ctx, (Fact.path c).Holds W) :
    ∀ {fs : List (ℕ × Fact)}, factsOk b ctx fs = true → ∀ x ∈ fs, x.2.Holds W
  | [], _, x, hx => by simp at hx
  | y :: r, h, x, hx => by
    simp only [factsOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact fact_sound H hb hc h.1
    · exact facts_sound H hb hc h.2 x hx

/-! ## The tree -/

theorem Box.setHi_holds {W : ℕ → ℕ → ℝ} {b : Box} (hb : b.Holds W) {i v : ℕ} (hi : i < 4)
    (h : R W i ≤ v) : (b.setHi i v).Holds W := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hb
  interval_cases i <;> constructor <;> simpa [Box.setHi] using by assumption

theorem Box.setLo_holds {W : ℕ → ℕ → ℝ} {b : Box} (hb : b.Holds W) {i v : ℕ} (hi : i < 4)
    (h : (v : ℝ) ≤ R W i) : (b.setLo i v).Holds W := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hb
  interval_cases i <;> constructor <;> simpa [Box.setLo] using by assumption

theorem eqList_eq : ∀ {l m : List ℕ}, eqList l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqList] at h
  | _ :: _, [], h => by simp [eqList] at h
  | x :: r, y :: s, h => by
    simp only [eqList, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqList_eq h.2]

theorem hole_sound {b : Box} {ctx : List ℕ} : ∀ {H : List State} {k : ℕ},
    holeOk b ctx H k = true → (⟨b, ctx⟩ : State) ∈ H
  | [], _, h => by simp [holeOk] at h
  | s :: _, 0, h => by
    simp only [holeOk, Bool.and_eq_true] at h
    have h1 := eqList_eq h.1
    have h2 := eqList_eq h.2
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, c⟩ := s
    obtain ⟨_, _, _, _, _, _, _, _⟩ := b
    simp only [Box.toList, List.cons.injEq, and_true] at h1 h2
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h1
    subst h2
    exact List.mem_cons_self
  | _ :: r, k + 1, h => List.mem_cons_of_mem _ (hole_sound (H := r) (k := k) h)

theorem check_sound {H : List State} (hH : ∀ s ∈ H, Claim s) :
    ∀ (t : Tree) (b : Box) (ctx : List ℕ), check H t b ctx = true → Claim ⟨b, ctx⟩
  | .leaf g fs, b, ctx, h => fun W hW hb hc => by
    simp only [check, Bool.and_eq_true] at h
    exact leaf_sound hW.nonneg (facts_sound hW hb hc h.1) h.2
  | .col p q s t c0 c1 x y, b, ctx, h => fun W hW hb hc => by
    simp only [check, codesOk, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hpq, hq⟩, ⟨hs, ht⟩, e0, e1⟩, hx, hy⟩ := h
    replace e0 := Nat.eq_of_beq_eq_true e0
    replace e1 := Nat.eq_of_beq_eq_true e1
    simp only [Nat.add_eq, Nat.mul_eq] at e0 e1
    have hp : p < 4 := hpq.trans hq
    rcases hW.col p q hpq hq s t with hd | hd
    · refine check_sound hH x b _ hx W hW hb (List.forall_mem_cons.2 ⟨?_, hc⟩)
      rw [e0, path_holds (cmask_lt s hs p hp), lin_cmask W hs hp, lin_cmask W ht hq]
      exact hd
    · refine check_sound hH y b _ hy W hW hb (List.forall_mem_cons.2 ⟨?_, hc⟩)
      rw [e1, path_holds (cmask_lt' t ht p hp q hq hpq.ne), lin_cmask' W ht hp hq hpq.ne,
        lin_cmask' W hs hq hp hpq.ne']
      exact hd
  | .row p q s t c0 c1 x y, b, ctx, h => fun W hW hb hc => by
    simp only [check, codesOk, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨hpq, hp⟩, ⟨hs, ht⟩, e0, e1⟩, hx, hy⟩ := h
    replace e0 := Nat.eq_of_beq_eq_true e0
    replace e1 := Nat.eq_of_beq_eq_true e1
    simp only [Nat.add_eq, Nat.mul_eq] at e0 e1
    have hq : q < 4 := hpq.trans hp
    rcases hW.row p q hpq hp s t with hd | hd
    · refine check_sound hH x b _ hx W hW hb (List.forall_mem_cons.2 ⟨?_, hc⟩)
      rw [e0, path_holds (rmask_lt s hs p hp), lin_rmask W hs hp, lin_rmask W ht hq]
      exact hd
    · refine check_sound hH y b _ hy W hW hb (List.forall_mem_cons.2 ⟨?_, hc⟩)
      rw [e1, path_holds (rmask_lt' t ht p hp q hq hpq.ne'), lin_rmask' W ht hp hq hpq.ne',
        lin_rmask' W hs hq hp hpq.ne]
      exact hd
  | .bnd i v x y, b, ctx, h => fun W hW hb hc => by
    simp only [check, Bool.and_eq_true, Nat.blt_eq] at h
    rcases le_total (R W i) v with hd | hd
    · exact check_sound hH x _ ctx h.2.1 W hW (Box.setHi_holds hb h.1 hd) hc
    · exact check_sound hH y _ ctx h.2.2 W hW (Box.setLo_holds hb h.1 hd) hc
  | .hole k, b, ctx, h => hH _ (hole_sound h)

/-- The form used by the generated files. -/
theorem claim_of_check {H : List State} {s : State} {t : Tree} (hH : ∀ s ∈ H, Claim s)
    (h : check H t s.box s.ctx = true) : Claim s :=
  check_sound hH t s.box s.ctx h

/-- The start of the tree covers every `W`. -/
theorem bound_of_root (h : Claim rootState) {W : ℕ → ℕ → ℝ} (hW : Hyp W) : L W 0 ≤ 10240 := by
  obtain ⟨r0, r1, r2⟩ := hW.rows
  have t := hW.top
  have n0 : 0 ≤ R W 0 := by
    have := fun j hj => hW.nonneg 0 (by norm_num) j hj
    simp only [R, sum4]
    linarith [this 0 (by norm_num), this 1 (by norm_num), this 2 (by norm_num), this 3 (by norm_num)]
  refine h W hW ?_ (by simp [rootState])
  constructor <;> simp only [rootState] <;> push_cast <;> linarith

end FourMachines
