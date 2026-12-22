import Lean
/-!
Spec 001 FR1: the delaborator entries of elab-decl batch 36, run from compiled callers'
position (this file's interpreted code calls the exported functions): `delabForallParamsWithSignature`
on signatures with implicit, strict-implicit, named and anonymous instance, optional and
auto-bound (`by` tactic, through `evalSyntaxConstant`) parameters, grouped binders, shadowed and
inaccessible names; `delabLazyBinop` on an `<|>` term.
Output compared to the reference Lean's.
-/
open Lean Elab Command Meta PrettyPrinter Delaborator SubExpr

def withSig (c : Name) : CommandElabM Unit := liftTermElabM do
  let info ← getConstInfo c
  let stx ← delabCore info.type (delab := delabForallParamsWithSignature fun groups type => do
    if groups.isEmpty then return type
    `(∀ $groups*, $type))
  logInfo m!"{c}: {← ppTerm ⟨stx.1⟩}"

def f1 {α : Type} (a b : α) (n : Nat := 3) : α := if n = 0 then a else b
def f2 ⦃α : Type⦄ [Inhabited α] (x : α) : α := x
def f3 {α : Type} [inst : BEq α] (x y : α) : Bool := inst.beq x y
def f4 (n : Nat) (_h : n = n := by rfl) : Nat := n
def f5 (x : Nat) (x' : Nat) (g : Nat → Nat) : Nat := g (x + x')
theorem f6 : (n : Nat) → (m : Nat) → n + m = m + n := Nat.add_comm
def f7 {α β : Type} (f : α → β) [Inhabited α] : β := f default

run_cmd withSig ``f1
run_cmd withSig ``f2
run_cmd withSig ``f3
run_cmd withSig ``f4
run_cmd withSig ``f5
run_cmd withSig ``f6
run_cmd withSig ``f7
run_cmd withSig ``List.map
run_cmd withSig ``Array.foldl
run_cmd withSig ``Nat.lt_irrefl

def lazyOf (stx : Term) (nota : Bool) : CommandElabM Unit := liftTermElabM do
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  try
    let r ← withOptions (pp.notation.set · nota) do
      delabCore e (delab := delabLazyBinop 6 fun x y => `($x <|> $y))
    logInfo m!"{← ppTerm ⟨r.1⟩}"
  catch _ => logInfo m!"delabLazyBinop failed (pp.notation {nota})"

run_cmd do lazyOf (← `((some 1 : Option Nat) <|> none)) true
