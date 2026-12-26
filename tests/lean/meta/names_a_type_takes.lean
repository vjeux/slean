import Lean
/-!
spec 027 FR41, FR70. How many of the generator's names a question about a type takes where the type of the function at the head is no `∀` as it
stands. Lean reduces it with the arguments so far put in, and a reduction that opens binders, a `match`'s for one, takes names. Each is asked
of a term twice, since `Meta` keeps some of the types: of terms with variables, with metavariables and with neither.
-/
open Lean Meta
set_option Elab.async false

/-- A type that is a function's only once a `match` on its argument is reduced. -/
def Of : Bool → Nat → Type
  | true, 0 => Nat
  | true, n + 1 => Nat → Of true n
  | false, _ => Bool → Nat
def Alias (n : Nat) := (m : Nat) → m = n → Nat
abbrev Short (α : Type) := α → α → Prop
structure Funs where
  carrier : Type
  op : carrier → carrier → carrier
def natFuns : Funs := ⟨Nat, Nat.add⟩
def Pred : Option Nat → Type
  | none => Prop
  | some _ => Nat → Prop
def Sorts : Nat → Type 1
  | 0 => Type
  | n + 1 => Nat → Sorts n

axiom three : Of true 3
axiom other : Of false 7
axiom at' : (b : Bool) → (n : Nat) → Of b n
axiom ali : Alias 4
axiom short : Short Nat
axiom op : (s : Funs) → s.carrier → s.carrier → s.carrier
axiom pred : (o : Option Nat) → Pred o
axiom sorts : (n : Nat) → Sorts n
axiom under : let α := Nat; α → (let β := α; β → Of true 1)

/-- What `f` says, and how many names it took. -/
def named (f : MetaM String) : MetaM String := do
  let was := (← getNGen).idx
  let r ← try f catch e => pure s!"throws {(← e.toMessageData.toString).takeWhile (· != '\n')}"
  return s!"{r} ({(← getNGen).idx - was})"

def about (e : Expr) : MetaM Unit := do
  let shown := (← ppExpr e).pretty
  let ask : MetaM String := do
    let a ← named (return (← ppExpr (← inferType e)).pretty)
    let b ← named (return toString (← isProp e))
    let c ← named (return toString (← isProof e))
    let d ← named (return toString (← isType e))
    let g ← named (return toString (← getLevel e))
    let k ← named (return toString (← isTypeFormer e))
    return s!"{a}; isProp {b}; isProof {c}; isType {d}; getLevel {g}; isTypeFormer {k}"
  let first ← ask
  let again ← ask
  IO.println s!"{shown} : {first}\n  again: {again}"

run_meta withLocalDeclsDND #[(`x, mkConst ``Nat), (`b, mkConst ``Bool), (`s, mkConst ``Funs), (`o, mkApp (mkConst ``Option [0]) (mkConst ``Nat))] fun xs => do
  let #[x, b, s, o] := xs | unreachable!
  let c (n : Name) := mkConst n
  let two := mkNatLit 2
  let some' (e : Expr) := mkApp2 (mkConst ``Option.some [0]) (c ``Nat) e
  let m ← mkFreshExprMVar (c ``Nat)
  let v ← mkFreshExprMVar (c ``Nat)
  v.mvarId!.assign (mkNatLit 1)
  for a in [two, x, m, v] do
    about (.app (c ``three) a)
    about (mkApp2 (c ``three) a a)
    about (mkApp3 (c ``three) a a a)
    about (mkApp4 (c ``three) a a a a)
    about (.app (c ``other) (toExpr true))
    about (mkApp3 (c ``at') (toExpr true) two a)
    about (mkApp4 (c ``at') (toExpr true) (mkNatLit 2) a a)
    about (mkApp3 (c ``at') b two a)
    about (mkApp3 (c ``at') (toExpr true) a a)
    about (mkApp2 (c ``ali) a (← mkSorry (← mkEq a (mkNatLit 4)) true))
    about (mkApp2 (c ``short) a a)
    about (mkApp3 (c ``op) (c ``natFuns) a a)
    about (mkApp3 (c ``op) s a a)
    about (mkApp2 (c ``pred) (some' a) a)
    about (mkApp2 (c ``pred) o a)
    about (mkApp2 (c ``sorts) (mkNatLit 1) a)
    about (mkApp3 (c ``sorts) (mkNatLit 2) a a)
    about (mkApp2 (c ``under) a a)
    about (mkApp3 (c ``under) a a a)
    about (mkApp3 (.lam `n (c ``Nat) (.app (.app (c ``at') (toExpr true)) (.bvar 0)) .default) two a a)
