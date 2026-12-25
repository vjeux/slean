import Lean
/-!
spec 027 FR70: `simp +ground` asks for a function's equation theorems (`getEqnsFor?`) at each call of it, and takes names there where Meta's
caches don't have what that asks. So each of its calls takes as many names as stock Lean's, the first one and the second, by `simp` and by
`seval`, which many tactics call.

Until Dec 24, 2026, slean asked once for each function in a run: 3 of the 60 lines were others.
-/
open Lean Meta Simp
set_option Elab.async false
def names (what : String) (x : MetaM Unit) : MetaM Unit := do
  let n := (← getNGen).idx
  x
  IO.println s!"{what}: {(← getNGen).idx - n} names"
def twice (n : Nat) : Nat := n + n
def fact : Nat → Nat | 0 => 1 | n + 1 => (n + 1) * fact n
def isSome' {α : Type} (x : Option α) : Bool := match x with | some _ => true | none => false
run_meta do
  let ctx ← Simp.mkContext { ground := true } (simpTheorems := #[{}]) (congrTheorems := ← getSimpCongrTheorems)
  let nat := mkConst ``Nat
  let l (n : Nat) := mkNatLit n
  let terms : List (String × Expr) := [
    ("2 + 3", mkNatAdd (l 2) (l 3)), ("twice 3", mkApp (mkConst ``twice) (l 3)), ("twice (twice 3)", mkApp (mkConst ``twice) (mkApp (mkConst ``twice) (l 3))),
    ("fact 4", mkApp (mkConst ``fact) (l 4)), ("isSome' (some 3)", mkApp2 (mkConst ``isSome') nat (mkApp2 (mkConst ``Option.some [0]) nat (l 3))),
    ("[1, 2].length", mkApp2 (mkConst ``List.length [0]) nat (← mkListLit nat [l 1, l 2])), ("[1, 2] ++ [3]", ← mkAppM ``HAppend.hAppend #[← mkListLit nat [l 1, l 2], ← mkListLit nat [l 3]]),
    ("2 = 3", mkNatEq (l 2) (l 3)), ("fact 4 = 24", mkNatEq (mkApp (mkConst ``fact) (l 4)) (l 24)), ("(fun x => x + 0)", mkLambda `x .default nat (mkNatAdd (.bvar 0) (l 0)))]
  for (what, e) in terms do
    for m in [Simp.mkDefaultMethodsCore #[], ← Simp.mkDefaultMethods] do
      modify ({ · with cache := {} })
      for i in [0:2] do names s!"{what}, {i}" do discard <| Simp.mainCore e ctx {} m
      names s!"{what}, seval twice" do discard <| SimpM.run ctx {} m do discard <| Simp.seval e; discard <| Simp.seval e
