import FourMachines.Cert.Top

/-! Damages every leaf of a certificate file in several ways and counts how many damaged leaves are still accepted.
Run after the build: `lake env lean tools/Mutate.lean`. This is a test run by the interpreter, not part of the proof. -/

open FourMachines

/-- Goal factor, facts, bounds and branch facts. -/
abbrev Leaf := Nat × List (Nat × Fact) × Box × List Nat

/-- Visits every leaf of a tree with its case. -/
def leaves : Tree → Box → List Nat → List Leaf
  | .leaf g fs, b, c => [(g, fs, b, c)]
  | .col _ _ _ _ c0 c1 x y, b, c => leaves x b (c0 :: c) ++ leaves y b (c1 :: c)
  | .row _ _ _ _ c0 c1 x y, b, c => leaves x b (c0 :: c) ++ leaves y b (c1 :: c)
  | .bnd i v x y, b, c => leaves x (b.setHi i v) c ++ leaves y (b.setLo i v) c
  | .hole _, _, _ => []

def accept : Leaf → Bool := fun (g, fs, b, c) => check [] (.leaf g fs) b c

open Cert in
def sample : List (Tree × State) :=
  [(t0, s0), (t1, s1), (t2, s2), (t40, s40), (t41, s41), (t42, s42), (t100, s100), (t101, s101), (t102, s102),
   (t103, s103), (t150, s150), (t151, s151), (t200, s200), (t201, s201), (t235, s235), (t236, s236)]

def all : List Leaf := sample.flatMap fun x => leaves x.1 x.2.box x.2.ctx

/-- One damaged copy per fact. -/
def each (f : List (Nat × Fact) → Nat → List (Nat × Fact)) : List Leaf :=
  all.flatMap fun (g, fs, r) => (List.range fs.length).map fun k => (g, f fs k, r)

def noctx : List Leaf := (all.filter fun (_, fs, _) => fs.any fun x => x.2 matches .path _).map
  fun (g, fs, b, _) => (g, fs, b, [])

/-- Goal factor about 1 percent larger, which claims more than `L 0 ≤ 10240`. -/
def goal : List Leaf := (all.filter fun x => x.1 != 0).map fun (g, r) => (g + g / 100 + 1, r)

def line (n : String) (l : List Leaf) : IO Unit :=
  IO.println s!"{n}: {l.length} leaves, {(l.filter accept).length} accepted"

#eval line "genuine" all
#eval line "one fact removed" (each fun fs k => fs.eraseIdx k)
#eval line "one multiplier doubled" (each fun fs k => fs.modify k fun x => (2 * x.1, x.2))
#eval line "one multiplier lowered by one" (each fun fs k => fs.modify k fun x => (x.1 - 1, x.2))
#eval line "branch facts forgotten" noctx
#eval line "goal factor raised" goal
