import Lean
/-!
Meta utilities on the safe API, called directly or through their commands:
`mkStringLitNeProof` (Lean/Meta/StringLitProof.lean), `getFVarsToGeneralize`
(Lean/Meta/GeneralizeVars.lean), the equation-lemma names and `mkSimpleEqThm`
(Lean/Meta/Eqns.lean), `T.ctorIdx.hinj` (Lean/Meta/CtorIdxHInj.lean) and `@[simp]` on a
definition (`addDeclToUnfold`, Lean/Meta/Tactic/Simp/Attr.lean) (spec 001 FR1/FR3,
spec 004 FR9).
-/

open Lean Meta

#eval show MetaM Unit from do
  for (a, b) in [("abc", "abd"), ("ab", "abc"), ("abcd", "ab"), ("", "x"), ("é", "e")] do
    let prf ← mkStringLitNeProof a b
    let ty ← inferType prf
    let expected := mkNot (mkApp3 (mkConst ``Eq [1]) (mkConst ``String) (mkStrLit a) (mkStrLit b))
    IO.println s!"{a} {b} {← isDefEq ty expected}"
    check prf

#eval show MetaM Unit from do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
  withLocalDeclD `v (mkApp (mkConst ``Fin) n) fun v => do
  withLocalDeclD `h (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) n n) fun h => do
  withLocalDeclD `m (mkConst ``Nat) fun _m => do
    let fs ← getFVarsToGeneralize #[n]
    IO.println (← fs.mapM fun f => return (← f.getDecl).userName)
    let fs ← getFVarsToGeneralize #[v]
    IO.println (← fs.mapM fun f => return (← f.getDecl).userName)
    let s ← mkGeneralizationForbiddenSet #[v, h]
    IO.println (s.toList.length)
    let _ := h

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

def double (n : Nat) : Nat := n + n

#eval show MetaM Unit from do
  IO.println (isEqnReservedNameSuffix "eq_1", isEqnReservedNameSuffix "eq_12", isEqnReservedNameSuffix "eq_",
    isEqnReservedNameSuffix "eq_1_0", isEqnReservedNameSuffix "eq_x", isEqnLikeSuffix "eq_def", isEqnLikeSuffix "eq_unfold")
  let env ← getEnv
  IO.println (mkEqLikeNameFor env ``fib "eq_1")
  IO.println (declFromEqLikeName env `fib.eq_2)
  IO.println (declFromEqLikeName env `fib.foo)
  IO.println (← getEqnsFor? ``fib)
  IO.println (← getEqnsFor? ``double)
  IO.println (← getUnfoldEqnFor? ``double (nonRec := true))

#check @fib.eq_3
#check @double.eq_def

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)

#check @Shape.ctorIdx.hinj

inductive Vec' (α : Type) : Nat → Type where
  | nil : Vec' α 0
  | cons (a : α) (v : Vec' α n) : Vec' α (n+1)

#check @Vec'.ctorIdx.hinj

def triple (n : Nat) : Nat := 3 * n

attribute [simp] triple fib

example : triple 2 = 6 := by simp
example : fib 5 = 5 := by simp

/-! Instances (Lean/Meta/Instances.lean: `addInstance`, `checkImpossibleInstance`). -/

class Foo (α : Type) where
  foo : α

instance (n : Nat) : Foo Nat := ⟨n⟩

instance badSorry (n : Nat) : Foo Int := ⟨sorry⟩

def myInst : Foo Bool := ⟨true⟩

attribute [instance] myInst

instance : Foo String := ⟨"s"⟩

instance (priority := low) fooList {α : Type} [Foo α] : Foo (List α) := ⟨[Foo.foo]⟩

#eval (Foo.foo : String)
#eval (Foo.foo : List String)
#eval (Foo.foo : Bool)

def notClass : Nat := 0

attribute [instance] notClass
