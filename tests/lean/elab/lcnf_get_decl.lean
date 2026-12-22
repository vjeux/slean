import Lean

/-!
spec 002 FR16: PhaseExt's getDecl? and getLocalDecl? called from Lean: a declaration compiled in
this file, at the base and mono phases (pure), and an unknown name (none).
-/

open Lean Compiler LCNF

def foo (n : Nat) : Nat := n + 1

def describe : Option ((pu : Purity) × Decl pu) → String
  | some ⟨.pure, d⟩ => s!"pure {d.name}"
  | some ⟨.impure, d⟩ => s!"impure {d.name}"
  | none => "none"

#eval show CoreM Unit from do
  IO.println s!"getDecl? base: {describe (← (getDecl? ``foo).run (phase := .base))}"
  IO.println s!"getDecl? mono: {describe (← (getDecl? ``foo).run (phase := .mono))}"
  IO.println s!"getLocalDecl? base: {describe (← (getLocalDecl? ``foo).run (phase := .base))}"
  IO.println s!"getLocalDecl? unknown: {describe (← (getLocalDecl? `noSuchDecl).run (phase := .base))}"
