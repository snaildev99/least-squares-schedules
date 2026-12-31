import FourMachines.Main
/- Restated with nothing but Mathlib vocabulary. -/
theorem restated {J : Type*} [Fintype J] (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (x y : J → Fin 4)
    (hx : ∀ z : J → Fin 4, ∑ i, (∑ j, if x j = i then p j else 0) ^ 2 ≤ ∑ i, (∑ j, if z j = i then p j else 0) ^ 2)
    (C : ℝ) (hy : ∀ i : Fin 4, (∑ j, if y j = i then p j else 0) ≤ C) :
    ∀ i : Fin 4, (∑ j, if x j = i then p j else 0) ≤ 10 / 9 * C :=
  fun i => FourMachines.four_machine_bound p hp x hx y C hy i
#print axioms restated
