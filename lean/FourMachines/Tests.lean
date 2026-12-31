import FourMachines.Cert.Top
import FourMachines.Main

/-! # The checker rejects damaged certificates, and the axioms used

All tests are evaluated by the kernel. -/

namespace FourMachines.Tests
open FourMachines

/-- The box of the case `R 0 ≥ 7168`. -/
def B : Box := ⟨7168, 9216, 0, 9216, 0, 9216, 9216, 9216⟩

/-- Checks a one-leaf tree without outside claims. -/
abbrev ok (b : Box) (ctx : List ℕ) (t : Tree) : Bool := check [] t b ctx

-- the genuine leaf of that case is accepted
example : ok B [] (tree_cert% "l 4096 2 1 e 10240 8192 8192 8192 7168 9216 7168 9216 7168 9216 9216 9216 2048 u 3 9216") = true := by decide +kernel
-- goal factor changed
example : ok B [] (tree_cert% "l 4097 2 1 e 10240 8192 8192 8192 7168 9216 7168 9216 7168 9216 9216 9216 2048 u 3 9216") = false := by decide +kernel
-- multiplier changed, both ways
example : ok B [] (tree_cert% "l 4096 2 1 e 10240 8192 8192 8192 7168 9216 7168 9216 7168 9216 9216 9216 2047 u 3 9216") = false := by decide +kernel
example : ok B [] (tree_cert% "l 4096 2 1 e 10240 8192 8192 8192 7168 9216 7168 9216 7168 9216 9216 9216 2049 u 3 9216") = false := by decide +kernel
-- a fact dropped
example : ok B [] (tree_cert% "l 4096 1 1 e 10240 8192 8192 8192 7168 9216 7168 9216 7168 9216 9216 9216") = false := by decide +kernel
-- a bound that is not known (`R 3 ≤ 9215`)
example : ok B [] (tree_cert% "l 4096 2 1 e 10240 8192 8192 8192 7168 9216 7168 9216 7168 9216 9216 9216 2048 u 3 9215") = false := by decide +kernel
-- the same leaf where only `0 ≤ R 0` is known
example : ok rootState.box [] (tree_cert% "l 4096 2 1 e 10240 8192 8192 8192 7168 9216 7168 9216 7168 9216 9216 9216 2048 u 3 9216") = false := by decide +kernel
-- nothing is proved from no facts
example : ok B [] (tree_cert% "l 1 0") = false := by decide +kernel
example : ok B [] (tree_cert% "l 0 0") = false := by decide +kernel

-- a real leaf with two branch facts, and the same leaf in a case where one of them is not known
example : ok ⟨0, 7168, 0, 9216, 0, 9216, 9216, 9216⟩ [8192, 71307264, 32768] Cert.t0 = true := by decide +kernel
example : ok ⟨0, 7168, 0, 9216, 0, 9216, 9216, 9216⟩ [8192, 71307264] Cert.t0 = false := by decide +kernel

-- the top tree needs its claims, in the right order
example : check Cert.claims Cert.top rootState.box rootState.ctx = true := by decide +kernel
example : check [] Cert.top rootState.box rootState.ctx = false := by decide +kernel
example : check (Cert.claims.drop 1) Cert.top rootState.box rootState.ctx = false := by decide +kernel

-- a split whose recorded facts are not the two halves of the either/or
example : codesOk rmask 3 0 8 0 32768 71307264 = false := by decide +kernel

end FourMachines.Tests

-- Exact statements and axioms, printed when this file is built. The guards fail the build on any other axiom.
/-- info: 'FourMachines.four_machine_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FourMachines.four_machine_bound
/-- info: 'FourMachines.four_machine_makespan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FourMachines.four_machine_makespan
/-- info: 'FourMachines.four_machine_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FourMachines.four_machine_attained
/-- info: 'FourMachines.four_machine_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FourMachines.four_machine_sharp
/-- info: 'FourMachines.four_machine_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms FourMachines.four_machine_exact
