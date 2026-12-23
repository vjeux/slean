import Lean

/-!
From v4.37.0 on, type class resolution makes an instance's universe metavariables when it tries the instance
(`Instance.getVal` of src/Lean/Meta/SynthInstance.lean). Before, it made them for every instance it found.
-/

open Lean Meta Elab Command Term

class Foo (α : Type u) where
  x : α
instance {α : Type u} {β : Type v} [Foo α] [Foo β] : Foo (α × β) := ⟨(Foo.x, Foo.x)⟩
instance {α : Type u} [Foo α] : Foo (ULift.{v} α) := ⟨⟨Foo.x⟩⟩
instance : Foo Nat := ⟨0⟩

/-- `text` without the numbers of its universe metavariables. -/
def withoutNumbers (text : String) : String :=
  match text.splitOn "?u." with
  | [] => ""
  | first :: rest =>
    first ++ String.join (rest.map fun part => "?u" ++ String.ofList (part.toList.dropWhile Char.isDigit))

/-- The instances found for each query of the resolution of `type`, and whether it succeeds. -/
def ask (what : String) (type : TermElabM Expr) : CommandElabM Unit := liftTermElabM do
  let type ← instantiateMVars (← type)
  let before := (← getTraces).size
  let traced (o : Options) := o.setBool `trace.Meta.synthInstance.instances true |>.setBool `pp.universes true
  let found := (← withOptions traced (synthInstance? type)).isSome
  let new := (← getTraces).toArray.drop before
  modifyTraces fun _ => {}
  IO.println s!"{what}: {found}"
  for t in new do IO.println s!"  {withoutNumbers (← t.msg.toString).trimAscii.toString}"

#eval ask "Foo (Nat × Nat)" (do elabTerm (← `(Foo (Nat × Nat))) none)
#eval ask "Foo (ULift Nat)" (do elabTerm (← `(Foo (ULift.{0} Nat))) none)
