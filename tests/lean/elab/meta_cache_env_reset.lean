import Lean
/-! Every environment change at `MetaM` or above empties `MetaM`'s caches, as Lean's `modifyEnv` does
(spec 001 FR1, FR3), and nothing else does. A question answered from a cache draws fewer fresh names
than one worked out again, so each question is asked three times: twice before the change, once
after it. How many names each takes is slean's own (DIFFERENCES.md; `whnf` takes none, so it is not
asked); whether the second takes fewer than the first, and the third as many, is Lean's. -/

open Lean Meta Elab Command

class Foo (α : Type) where foo : α → α
instance : Foo Nat := ⟨(· + 1)⟩
instance {α} [Foo α] : Foo (List α) := ⟨List.map Foo.foo⟩
class Bar (α : Type) extends Foo α, Inhabited α
def halve (n : Nat) : Nat := if h : n ≤ 1 then 0 else halve (n / 2) + 1
def plain (n : Nat) : Nat := n + 1
def pairs (n : Nat) : Nat × Nat := (plain n, plain (plain n))
theorem plain_eq (n : Nat) : plain n = n + 1 := rfl

/-- How many fresh names `x` takes. -/
def drawn (x : MetaM Unit) : MetaM Nat := do
  let before := (← getNGen).idx
  x
  return (← getNGen).idx - before

/-- `fun (a b : List Nat) => (a, b).1 ++ b`, whose type and whose head's information take names. -/
def pairFun : MetaM Expr := do
  let l := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  withLocalDeclD `a l fun a => withLocalDeclD `b l fun b => do
    mkLambdaFVars #[a, b] (← mkAppM ``HAppend.hAppend #[← mkAppM ``Prod.fst #[← mkAppM ``Prod.mk #[a, b]], b])

def questions : List (String × MetaM (MetaM Unit)) := [
  ("inferType", do let e ← pairFun; return discard <| inferType e),
  ("getFunInfo", do let f ← mkFreshExprMVar (← inferType (← pairFun)); return discard <| getFunInfo f),
  ("synthInstance", do
    let t := mkApp (mkConst ``Foo) (mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkConst ``Nat)))
    return discard <| synthInstance t),
  ("isDefEq", do
    let nat := mkConst ``Nat
    let e := .lam `x nat (mkApp (mkConst ``plain) (.bvar 0)) .default
    let e' := .lam `x nat (mkNatAdd (.bvar 0) (mkNatLit 1)) .default
    return discard <| isDefEq (mkApp (mkApp2 (mkConst ``List.map [0, 0]) nat nat) e) (mkApp (mkApp2 (mkConst ``List.map [0, 0]) nat nat) e'))]

/-- A new constant of value `1`. -/
def declareOne : MetaM Unit := do
  addDecl <| .defnDecl { name := ← mkFreshUserName `one, levelParams := [], type := mkConst ``Nat, value := mkNatLit 1, hints := .abbrev, safety := .safe }

def changes : List (String × MetaM Unit) := [
  ("nothing", return ()),
  ("a metavariable", discard <| mkFreshExprMVar (mkConst ``Nat)),
  ("a local declaration", withLocalDeclD `x (mkConst ``Nat) fun _ => return ()),
  ("an option", withOptions (fun o => o.setBool `pp.all true) (return ())),
  ("reading the environment", discard getEnv),
  ("setEnv, the same", do setEnv (← getEnv)),
  ("modifyEnv id", modifyEnv id),
  ("withoutModifyingEnv", withoutModifyingEnv (return ())),
  ("withoutModifyingEnv, a constant declared", withoutModifyingEnv declareOne),
  ("withEnv, the same", do withEnv (← getEnv) (return ())),
  ("withoutModifyingState", withoutModifyingState (return ())),
  ("a constant declared", declareOne),
  ("[reducible]", setReducibilityStatus ``plain .reducible),
  ("[irreducible]", setIrreducibleAttribute ``plain),
  ("[instance]", addInstance ``instFooNat .global 1000),
  ("[simp]", addSimpTheorem simpExtension ``plain_eq true false .global 1000),
  ("[inline]", setInlineAttribute ``plain),
  ("equations", discard <| getEqnsFor? ``halve),
  ("withoutExporting", withoutExporting (return ())),
  ("withExporting", withExporting (return ()))]

run_meta
  for (change, act) in changes do
    let mut out := #[]
    for (question, make) in questions do
      let r ← withoutModifyingState do
        let q ← make
        modifyEnv id
        let first ← drawn q
        let again ← drawn q
        act
        let after ← drawn q
        return if again == first then "the same again" else if after == first then "emptied" else if after == again then "kept" else "in part"
      out := out.push s!"{question} {r}"
    logInfo m!"{change}: {", ".intercalate out.toList}"

/-! The same inside commands that change the environment on their way: the instances, class parents
and recursive definitions above are made reducible or irreducible after they are declared, and an
`example`'s declaration is taken back. -/

/-- How many names the command takes, and as many when it runs again. -/
elab "#same " c:command : command => do
  let names := do
    let before := (← get).ngen.idx
    withoutModifyingEnv <| elabCommand c
    return (← get).ngen.idx - before
  let first ← names
  let again ← names
  logInfo m!"takes names: {decide (first > 0)}, as many again: {first == again}"

variable {α : Type} [Foo α] [Inhabited α] (xs : List α)
#same example : List α := Foo.foo xs
#same example : Foo (List (List α)) := inferInstance
#same example (n : Nat) : Foo.foo n = n + 1 := rfl
#same def useFoo : List α := Foo.foo (Foo.foo xs)
#same example : (Foo.foo [1, 2] : List Nat) = [2, 3] := by decide
#same instance instFooProd {α β} [Foo α] [Foo β] : Foo (α × β) := ⟨fun (a, b) => (Foo.foo a, Foo.foo b)⟩
#same class Baz (α : Type) extends Foo α, Inhabited α
#same instance : Bar Nat := {}
#same example : halve 8 = 3 := by unfold halve; simp [halve]
#same def halve' (n : Nat) : Nat := if h : n ≤ 1 then 0 else halve' (n / 2) + 1
