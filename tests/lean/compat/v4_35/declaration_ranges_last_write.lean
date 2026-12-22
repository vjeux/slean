import Lean

/-!
spec 036 FR3: before Lean v4.36.0, `addDeclarationRanges` of a name that has ranges replaces them
(v4.36.0 ignores the second write): a declaration that failed leaves its ranges, and those of the
next one of the same name take their place.
-/

open Lean Elab Command

elab "#ranges " n:ident : command => liftCoreM do
  let some r := declRangeExt.find? (level := .server) (← getEnv) n.getId
    | logInfo m!"{n}: none"
  logInfo m!"{n}: {r.range.pos} to {r.range.endPos}, {r.selectionRange.pos}"

structure S where
  a : Undefined
#ranges S
#ranges S.a

structure S where
  a : Nat
  b : Nat := a
#ranges S
#ranges S.a
#ranges S.mk

inductive I where
  | x (n : Undefined)
#ranges I.x

inductive I where
  | y
  | x (n : Nat)
#ranges I
#ranges I.x

initialize ref : IO.Ref Undefined ← IO.mkRef 0
#ranges ref

initialize ref : IO.Ref Nat ← IO.mkRef 0
#ranges ref

-- A declaration of a name that is taken fails before its ranges are written.
def once : Nat := 1
def once : Nat := 2
#ranges once

run_cmd liftCoreM do
  let r (n : Nat) : DeclarationRange :=
    { pos := ⟨n, 0⟩, charUtf16 := 0, endPos := ⟨n, 5⟩, endCharUtf16 := 5 }
  addDeclarationRanges `byHand { range := r 1, selectionRange := r 1 }
  addDeclarationRanges `byHand { range := r 2, selectionRange := r 2 }
#ranges byHand
