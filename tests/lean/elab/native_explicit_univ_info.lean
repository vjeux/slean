import Lean
open Lean Elab Command

/-!
spec 023 FR114 (same `.ilean` references as stock): an explicit universe instantiation `f.{u}`
gives the constant's `TermInfo` at its identifier, as Lean's `elabAppFnId` does. As an
application's head (`F.{u} α`, `@F.{u} α`) that is its only `TermInfo`; as a term of its own
(`(C := G.{u})`, a root `G.{u}`) `elabTermAux`'s `TermInfo` for `f.{u}` wraps it. `#const_infos`
prints each constant `TermInfo` of a command with its syntax's range.
-/

universe u v

def F (α : Type u) : Type u := α
def G : Type (u + 1) := Type u
def H (_C : Type (u + 1)) (α : Type u) : Type u := α

/-- Elaborates the command with info trees on and prints its constants' `TermInfo`s (name,
range's first and last column), outermost first. -/
elab "#const_infos " c:command : command => do
  let saved := (← get).infoState
  modify fun s => { s with infoState := { s.infoState with enabled := true, trees := {} } }
  elabCommand c
  let trees := (← get).infoState.trees
  modify fun s => { s with infoState := saved }
  let fileMap ← getFileMap
  for t in trees do
    t.visitM' (m := CommandElabM) (preNode := fun _ info _ => do
      if let .ofTermInfo ti := info then
        if let .const n _ := ti.expr then
          if let some r := ti.stx.getRange? then
            let s := fileMap.toPosition r.start
            let e := fileMap.toPosition r.stop
            logInfo m!"{n} {s.line}:{s.column}-{e.line}:{e.column}"
      return true)

#const_infos def a1 (α : Type u) (x : F.{u} (F.{u} α)) : F.{u} (F.{u} α) := x

#const_infos def a2 (α : Type u) : Type u := H (_C := G.{u}) (F.{u} α)

#const_infos def a3 (α : Type u) : Type u := @F.{u} (@F.{u} α)

#const_infos def a4 : Type (u + 1) := G.{u}
