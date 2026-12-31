/-! # The certificate checker (computable part)

Everything here is plain natural-number arithmetic, written so that the Lean kernel can evaluate it quickly.

`W i j` (row `i`, column `j`, both below 4) is the total size of the jobs on machine `i` of the best-makespan
schedule and on machine `j` of the schedule of least energy. Cell `(i, j)` has number `4 * i + j`.
A *mask fact* is one number `c`: bits 0 to 15 are a set of cells `A`, bits 16 to 31 a set `B`,
and it says `∑ W over A ≤ ∑ W over B`. -/

namespace FourMachines

/-- One linear inequality `left ≤ right` with natural-number coefficients. -/
inductive Fact
  /-- a mask fact assumed on the current branch -/
  | path (c : Nat)
  /-- a mask fact that always holds (machines are sorted) -/
  | base (c : Nat)
  /-- `R i ≤ v` -/
  | hi (i v : Nat)
  /-- `v ≤ R i` -/
  | lo (i v : Nat)
  /-- `∑ 2 t_j L_j + ∑ l_i h_i ≤ ∑ (l_i + h_i) R_i + ∑ t_j ^ 2` -/
  | en (t0 t1 t2 t3 l0 h0 l1 h1 l2 h2 l3 h3 : Nat)

/-- The case tree. -/
inductive Tree
  /-- closed case: a factor for the goal, and facts with multipliers -/
  | leaf (g : Nat) (fs : List (Nat × Fact))
  /-- either/or for columns `p < q` and row sets `s`, `t`; `c0`, `c1` are the two mask facts -/
  | col (p q s t c0 c1 : Nat) (a b : Tree)
  /-- either/or for rows `q < p` and column sets `s`, `t` -/
  | row (p q s t c0 c1 : Nat) (a b : Tree)
  /-- `R i ≤ v` or `v ≤ R i` -/
  | bnd (i v : Nat) (a b : Tree)
  /-- a case proved elsewhere: number `k` in the list of claims -/
  | hole (k : Nat)

/-- Known bounds `l i ≤ R i ≤ h i`. -/
structure Box where
  (l0 h0 l1 h1 l2 h2 l3 h3 : Nat)

/-- What is known in a case: bounds on the rows, and mask facts. -/
structure State where
  box : Box
  ctx : List Nat

/-- Bit `n` of `c`, as a number. -/
def bit (c n : Nat) : Nat := Nat.mod (Nat.shiftRight c n) 2

/-- Entry `i` of a 4-tuple. -/
def pick (a b c d i : Nat) : Nat :=
  cond (Nat.beq i 0) a (cond (Nat.beq i 1) b (cond (Nat.beq i 2) c d))

/-- Coefficient of `W i j` on the left (`n = 4 * i + j`). -/
def lc : Fact → Nat → Nat → Nat → Nat
  | .path c, _, _, n => bit c n
  | .base c, _, _, n => bit c n
  | .hi i' _, i, _, _ => cond (Nat.beq i i') 1 0
  | .lo _ _, _, _, _ => 0
  | .en t0 t1 t2 t3 _ _ _ _ _ _ _ _, _, j, _ => Nat.mul 2 (pick t0 t1 t2 t3 j)

/-- Coefficient of `W i j` on the right (`n = 4 * i + j`). -/
def rc : Fact → Nat → Nat → Nat → Nat
  | .path c, _, _, n => bit c (Nat.add n 16)
  | .base c, _, _, n => bit c (Nat.add n 16)
  | .hi _ _, _, _, _ => 0
  | .lo i' _, i, _, _ => cond (Nat.beq i i') 1 0
  | .en _ _ _ _ l0 h0 l1 h1 l2 h2 l3 h3, i, _, _ => Nat.add (pick l0 l1 l2 l3 i) (pick h0 h1 h2 h3 i)

/-- Constant on the left. -/
def lk : Fact → Nat
  | .path _ => 0
  | .base _ => 0
  | .hi _ _ => 0
  | .lo _ v => v
  | .en _ _ _ _ l0 h0 l1 h1 l2 h2 l3 h3 =>
      Nat.add (Nat.add (Nat.mul l0 h0) (Nat.mul l1 h1)) (Nat.add (Nat.mul l2 h2) (Nat.mul l3 h3))

/-- Constant on the right. -/
def rk : Fact → Nat
  | .path _ => 0
  | .base _ => 0
  | .hi _ v => v
  | .lo _ _ => 0
  | .en t0 t1 t2 t3 _ _ _ _ _ _ _ _ =>
      Nat.add (Nat.add (Nat.mul t0 t0) (Nat.mul t1 t1)) (Nat.add (Nat.mul t2 t2) (Nat.mul t3 t3))

/-- `∑ multiplier * f fact`. -/
def sumF (f : Fact → Nat) : List (Nat × Fact) → Nat
  | [] => 0
  | x :: r => Nat.add (Nat.mul x.1 (f x.2)) (sumF f r)

/-- The coefficient test for one cell. -/
def cellOk (fs : List (Nat × Fact)) (g i j n : Nat) : Bool :=
  Nat.ble (Nat.add g (sumF (fun f => rc f i j n) fs)) (sumF (fun f => lc f i j n) fs)

/-- The coefficient test for the constant: with `g = 0` it must be strict (a contradiction). -/
def constOk (fs : List (Nat × Fact)) (g : Nat) : Bool :=
  Nat.ble (Nat.add (cond (Nat.beq g 0) 1 0) (sumF rk fs)) (Nat.add (Nat.mul g 10240) (sumF lk fs))

/-- All 17 coefficient tests. The goal `L 0 ≤ 10240` enters with factor `g`. -/
def coefsOk (fs : List (Nat × Fact)) (g : Nat) : Bool :=
  cellOk fs g 0 0 0 && (cellOk fs 0 0 1 1 && (cellOk fs 0 0 2 2 && (cellOk fs 0 0 3 3 &&
  (cellOk fs g 1 0 4 && (cellOk fs 0 1 1 5 && (cellOk fs 0 1 2 6 && (cellOk fs 0 1 3 7 &&
  (cellOk fs g 2 0 8 && (cellOk fs 0 2 1 9 && (cellOk fs 0 2 2 10 && (cellOk fs 0 2 3 11 &&
  (cellOk fs g 3 0 12 && (cellOk fs 0 3 1 13 && (cellOk fs 0 3 2 14 && (cellOk fs 0 3 3 15 &&
  constOk fs g)))))))))))))))

/-- Membership in a list of numbers. -/
def mem (c : Nat) : List Nat → Bool
  | [] => false
  | x :: r => cond (Nat.beq c x) true (mem c r)

/-- Codes of `R 0 ≤ R 1 ≤ R 2 ≤ R 3` and `L 3 ≤ L 2 ≤ L 1 ≤ L 0`. -/
def baseFacts : List Nat :=
  [15728655, 251658480, 4026535680, 286335522, 572671044, 1145342088]

/-- `v ≤ R i` follows from the box (and sortedness). -/
def loOk (b : Box) (i v : Nat) : Bool :=
  Nat.ble v b.l0 ||
  cond (Nat.beq i 0) false (Nat.ble v b.l1 ||
  cond (Nat.beq i 1) false (Nat.ble v b.l2 ||
  cond (Nat.beq i 2) false (Nat.ble v b.l3)))

/-- `R i ≤ v` follows from the box. -/
def hiOk (b : Box) (i v : Nat) : Bool := Nat.ble (pick b.h0 b.h1 b.h2 b.h3 i) v

/-- Is this fact available in the current case? -/
def factOk (b : Box) (ctx : List Nat) : Fact → Bool
  | .path c => mem c ctx
  | .base c => mem c baseFacts
  | .hi i v => Nat.blt i 4 && hiOk b i v
  | .lo i v => Nat.blt i 4 && loOk b i v
  | .en _ _ _ _ l0 h0 l1 h1 l2 h2 l3 h3 =>
      (loOk b 0 l0 && (loOk b 1 l1 && (loOk b 2 l2 && loOk b 3 l3))) &&
      (hiOk b 0 h0 && (hiOk b 1 h1 && (hiOk b 2 h2 && hiOk b 3 h3)))

/-- All facts of a leaf are available. -/
def factsOk (b : Box) (ctx : List Nat) : List (Nat × Fact) → Bool
  | [] => true
  | x :: r => factOk b ctx x.2 && factsOk b ctx r

/-- Cells `(i, p)` with `i ∈ s`. -/
def cmask (s p : Nat) : Nat :=
  Nat.shiftLeft (Nat.add (Nat.add (bit s 0) (Nat.mul 16 (bit s 1)))
    (Nat.add (Nat.mul 256 (bit s 2)) (Nat.mul 4096 (bit s 3)))) p

/-- Cells `(p, j)` with `j ∈ s`. -/
def rmask (s p : Nat) : Nat := Nat.shiftLeft s (Nat.mul 4 p)

/-- Are `c0`, `c1` the codes of the two halves of the either/or with masks `m`? -/
def codesOk (m : Nat → Nat → Nat) (p q s t c0 c1 : Nat) : Bool :=
  (Nat.blt s 16 && Nat.blt t 16) &&
  (Nat.beq c0 (Nat.add (m s p) (Nat.mul 65536 (m t q))) &&
   Nat.beq c1 (Nat.add (Nat.add (m t q) (m 15 p)) (Nat.mul 65536 (Nat.add (m s p) (m 15 q)))))

/-- The box with `R i ≤ v` added. -/
def Box.setHi (b : Box) (i v : Nat) : Box :=
  ⟨b.l0, cond (Nat.beq i 0) v b.h0, b.l1, cond (Nat.beq i 1) v b.h1,
   b.l2, cond (Nat.beq i 2) v b.h2, b.l3, cond (Nat.beq i 3) v b.h3⟩

/-- The box with `v ≤ R i` added. -/
def Box.setLo (b : Box) (i v : Nat) : Box :=
  ⟨cond (Nat.beq i 0) v b.l0, b.h0, cond (Nat.beq i 1) v b.l1, b.h1,
   cond (Nat.beq i 2) v b.l2, b.h2, cond (Nat.beq i 3) v b.l3, b.h3⟩

/-- Equality of lists of numbers. -/
def eqList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: r, y :: s => Nat.beq x y && eqList r s
  | _, _ => false

/-- The entries of a box. -/
def Box.toList (b : Box) : List Nat := [b.l0, b.h0, b.l1, b.h1, b.l2, b.h2, b.l3, b.h3]

/-- Is claim number `k` exactly the current case? -/
def holeOk (b : Box) (ctx : List Nat) : List State → Nat → Bool
  | [], _ => false
  | s :: _, 0 => eqList b.toList s.box.toList && eqList ctx s.ctx
  | _ :: r, k + 1 => holeOk b ctx r k

/-- The checker. `H` is a list of cases proved elsewhere. -/
def check (H : List State) : Tree → Box → List Nat → Bool
  | .leaf g fs, b, ctx => factsOk b ctx fs && coefsOk fs g
  | .col p q s t c0 c1 x y, b, ctx =>
      ((Nat.blt p q && Nat.blt q 4) && codesOk cmask p q s t c0 c1) &&
      (check H x b (c0 :: ctx) && check H y b (c1 :: ctx))
  | .row p q s t c0 c1 x y, b, ctx =>
      ((Nat.blt q p && Nat.blt p 4) && codesOk rmask p q s t c0 c1) &&
      (check H x b (c0 :: ctx) && check H y b (c1 :: ctx))
  | .bnd i v x y, b, ctx =>
      Nat.blt i 4 && (check H x (b.setHi i v) ctx && check H y (b.setLo i v) ctx)
  | .hole k, b, ctx => holeOk b ctx H k

/-- The start of the case tree: only `R i ≤ 9216` and `9216 ≤ R 3` are known. -/
def rootState : State := ⟨⟨0, 9216, 0, 9216, 0, 9216, 9216, 9216⟩, []⟩

end FourMachines
