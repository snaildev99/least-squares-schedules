import FourMachines.Reduction
import FourMachines.Attained
import FourMachines.Cert.Top

/-! # Four identical machines: the ratio is exactly 10/9 -/

namespace FourMachines

/-- **Upper bound.** Jobs have real sizes `≥ 0` and `J` is any finite set of jobs. If `x` minimises the sum of
squared loads over all schedules, then every load of `x` is at most `10/9 * C` for every `C` that bounds all
loads of some schedule `y`. -/
theorem four_machine_bound {J : Type*} [Fintype J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (x : J → Fin 4)
    (hx : ∀ z, energy p x ≤ energy p z) (y : J → Fin 4) (C : ℝ) (hy : ∀ i, load p y i ≤ C)
    (i : Fin 4) : load p x i ≤ (10 / 9) * C :=
  bound_of_claim Cert.root p hp x hx y C hy i

/-- The upper bound in terms of makespans. -/
theorem four_machine_makespan {J : Type*} [Fintype J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (x : J → Fin 4) (hx : ∀ z, energy p x ≤ energy p z) (y : J → Fin 4) :
    makespan p x ≤ (10 / 9) * makespan p y :=
  makespan_le.2 (four_machine_bound p hp x hx y _ (load_le_makespan p y))

/-- **Exact value.** `10/9` is the least constant that works for all instances. -/
theorem four_machine_exact :
    IsLeast {c : ℝ | ∀ (n : ℕ) (p : Fin n → ℝ), (∀ j, 0 ≤ p j) → ∀ x : Fin n → Fin 4,
      (∀ z, energy p x ≤ energy p z) → ∀ y, makespan p x ≤ c * makespan p y} (10 / 9) :=
  ⟨fun _ p hp x hx y => four_machine_makespan p hp x hx y, fun c h => four_machine_sharp c h⟩

end FourMachines
