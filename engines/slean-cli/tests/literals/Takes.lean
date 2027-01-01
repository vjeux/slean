import Lean
open Lean Meta Elab Term Tactic

/-- As `Aesop.Options`: numbers, a text, `Bool`s, a constructor without fields, an option of one. -/
structure Opts where
  a : Nat := 30
  s : String := "s"
  terminal : Bool := false
  t : TransparencyMode := .default
  t? : Option TransparencyMode := none
  deriving Repr

inductive Tree where
  | leaf
  | node (l : Tree) (n : UInt64) (r : Tree) (b : Bool)
  deriving Repr

/-- One field that counts: its values are the field's. -/
structure Only (α : Type) where
  it : α
  deriving Repr

structure Small where
  n : Nat
  small : n < 100

structure Calls where
  n : Nat
  f : Nat → Nat

inductive Code where
  | one (n : Nat)
  | two (n : Nat)
with
  @[computed_field] sum : Code → Nat
    | .one n => n + 1
    | .two n => n + 2

/-- What the object has, read without following anything in it. -/
unsafe def tellUnsafe (o : Opts) : String :=
  let is_small (x : NonScalar) : Bool := ptrAddrUnsafe x % 2 == 1
  s!"the number is a small one: {is_small (unsafeCast o.a)}; the text is an object: {!is_small (unsafeCast o.s)}; the Bool is {(unsafeCast o.terminal : UInt8)}"

@[implemented_by tellUnsafe] opaque tell (o : Opts) : String

unsafe def takeUnsafe (α : Type) (ty : Expr) (stx : Syntax) (tell : α → String) : TacticM Unit := do
  let e ← withoutErrToSorry do
    let e ← Term.elabTermEnsuringType stx ty
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let v ← evalExpr α ty e
  logInfo (tell v)
  evalTactic (← `(tactic| trivial))

unsafe def elabOptsUnsafe (stx : Syntax) : TermElabM Opts := do
  let e ← withoutErrToSorry do
    let e ← elabTermEnsuringType stx (mkConst ``Opts)
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  evalExpr' Opts ``Opts e

@[implemented_by elabOptsUnsafe] opaque elabOpts (stx : Syntax) : TermElabM Opts

/-- Of the wrong shape, maybe: only told. -/
elab "opts " o:term : tactic => do
  logInfo (tell (← elabOpts o))
  evalTactic (← `(tactic| trivial))

/-- All of it. -/
elab "allopts " o:term : tactic => do
  logInfo (toString (repr (← elabOpts o)))
  evalTactic (← `(tactic| trivial))

elab "atree "o:term : tactic => unsafe do takeUnsafe (Tree) (← elabType (← `(Tree))) o (fun t => toString (repr t))
elab "anonly "o:term : tactic => unsafe do takeUnsafe (Only (Option Nat)) (← elabType (← `(Only (Option Nat)))) o (fun t => toString (repr t))
elab "onlyonly "o:term : tactic => unsafe do takeUnsafe (Only (Only String)) (← elabType (← `(Only (Only String)))) o (fun t => toString (repr t))
elab "anoption "o:term : tactic => unsafe do takeUnsafe (Option (Option Bool)) (← elabType (← `(Option (Option Bool)))) o (fun t => toString (repr t))
elab "alist "o:term : tactic => unsafe do takeUnsafe (List (Nat × String)) (← elabType (← `(List (Nat × String)))) o (fun t => toString (repr t))
elab "abool "o:term : tactic => unsafe do takeUnsafe (Bool) (← elabType (← `(Bool))) o (fun t => toString (repr t))
elab "anat "o:term : tactic => unsafe do takeUnsafe (Nat) (← elabType (← `(Nat))) o (fun t => toString (repr t))
elab "atext "o:term : tactic => unsafe do takeUnsafe (String) (← elabType (← `(String))) o (fun t => toString (repr t))
elab "abyte "o:term : tactic => unsafe do takeUnsafe (UInt8) (← elabType (← `(UInt8))) o (fun t => toString (repr t))
elab "aword "o:term : tactic => unsafe do takeUnsafe (UInt64) (← elabType (← `(UInt64))) o (fun t => toString (repr t))
elab "afin "o:term : tactic => unsafe do takeUnsafe (Fin 7) (← elabType (← `(Fin 7))) o (fun t => toString (repr t))
elab "aname "o:term : tactic => unsafe do takeUnsafe (Name) (← elabType (← `(Name))) o (fun t => toString t)
elab "afun "o:term : tactic => unsafe do takeUnsafe (Nat → Nat) (← elabType (← `(Nat → Nat))) o (fun f => toString (f 3))
elab "asmall "o:term : tactic => unsafe do takeUnsafe (Small) (← elabType (← `(Small))) o (fun t => toString t.n)
elab "acalls "o:term : tactic => unsafe do takeUnsafe (Calls) (← elabType (← `(Calls))) o (fun c => toString (c.f c.n))
elab "acode "o:term : tactic => unsafe do takeUnsafe (Code) (← elabType (← `(Code))) o (fun c => toString c.sum)
elab "anarray "o:term : tactic => unsafe do takeUnsafe (Array Nat) (← elabType (← `(Array Nat))) o (fun c => toString c)
elab "aunit "o:term : tactic => unsafe do takeUnsafe (Unit) (← elabType (← `(Unit))) o (fun _ => "()")
elab "anint "o:term : tactic => unsafe do takeUnsafe (Int) (← elabType (← `(Int))) o (fun t => toString (repr t))
elab "achar "o:term : tactic => unsafe do takeUnsafe (Char) (← elabType (← `(Char))) o (fun t => toString (repr t))
elab "afloat "o:term : tactic => unsafe do takeUnsafe (Float) (← elabType (← `(Float))) o (fun t => toString (repr t))

@[noinline] def textOf (n : Nat) : String := toString n
