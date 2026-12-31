import Lean
import FourMachines.Checker

/-! # Reading certificate text

`tree_cert% "..."` turns certificate text into a `Tree` term. This is only a fast way to write a large literal:
the result is an ordinary closed term, and the kernel checks it like any other. Nothing here is trusted. -/

namespace FourMachines
open Lean Elab Term

private def n (k : Nat) : Expr := .lit (.natVal k)

private abbrev P := StateT (List String) (Except String)

private def word : P String := do
  match ← get with
  | [] => throw "unexpected end of certificate"
  | x :: r => set r; return x

private def num : P Nat := do
  let w ← word
  match w.toNat? with
  | some k => return k
  | none => throw s!"number expected, found {w}"

private def nums (k : Nat) : P (Array Expr) := do
  let mut a := #[]
  for _ in [0:k] do a := a.push (n (← num))
  return a

private def fact : P Expr := do
  match ← word with
  | "p" => return mkAppN (mkConst ``Fact.path) (← nums 1)
  | "s" => return mkAppN (mkConst ``Fact.base) (← nums 1)
  | "u" => return mkAppN (mkConst ``Fact.hi) (← nums 2)
  | "d" => return mkAppN (mkConst ``Fact.lo) (← nums 2)
  | "e" => return mkAppN (mkConst ``Fact.en) (← nums 12)
  | w => throw s!"fact expected, found {w}"

private partial def tree : P Expr := do
  match ← word with
  | "l" =>
    let g ← num
    let k ← num
    let ty := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Fact)
    let mut fs := #[]
    for _ in [0:k] do
      let m ← num
      fs := fs.push (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Fact) (n m) (← fact))
    let l := fs.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) ty x r) (mkApp (mkConst ``List.nil [0]) ty)
    return mkApp2 (mkConst ``Tree.leaf) (n g) l
  | "c" => let a ← nums 6; let x ← tree; let y ← tree; return mkAppN (mkConst ``Tree.col) (a ++ #[x, y])
  | "r" => let a ← nums 6; let x ← tree; let y ← tree; return mkAppN (mkConst ``Tree.row) (a ++ #[x, y])
  | "b" => let a ← nums 2; let x ← tree; let y ← tree; return mkAppN (mkConst ``Tree.bnd) (a ++ #[x, y])
  | "h" => return mkAppN (mkConst ``Tree.hole) (← nums 1)
  | w => throw s!"case expected, found {w}"

/-- Certificate text as a `Tree`. -/
elab "tree_cert% " s:str : term => do
  let ws := (s.getString.split (fun c => c == ' ' || c == '\n')).toList.map (·.toString) |>.filter (· ≠ "")
  match tree.run ws with
  | .ok (e, []) => return e
  | .ok (_, _) => throwError "text left over after the certificate"
  | .error m => throwError m

end FourMachines
