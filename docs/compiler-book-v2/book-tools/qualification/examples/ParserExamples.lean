import Lean

/-! Referee checks on stock v4.36.0: public parser APIs and worked examples only. -/
open Lean

def x : Nat := 42
macro "use_x" : term => `(x)
#guard (let x := 1; use_x) == 42
#guard ((let x := 1; x) : Nat) == 1

#eval show CoreM Unit from do
  let env ← getEnv
  let showTree := fun (cat : Name) (txt : String) => do
    match Parser.runParserCategory env cat txt with
    | .error _ => throwError "unexpected parse failure: {txt}"
    | .ok stx => IO.println s!"{txt}: {stx.getKind}  {repr stx}"
  showTree `command "def two := 1 + 1"
  showTree `term "a * b + c"
  showTree `term "a + b * c"
  showTree `term "funny"
  showTree `term "fun x => x"

#eval let fm := FileMap.ofString "def x := 1\n#eval y"; (fm.positions.map (·.byteIdx), fm.toPosition ⟨17⟩)
#eval let fm := FileMap.ofString "#eval ∀ 😀 y"; (fm.positions.map (·.byteIdx), fm.toPosition ⟨15⟩)

syntax (name := fooA) "foo!" : term
syntax (name := fooB) "foo!" : term
#eval show CoreM Unit from do
  let .ok stx := Parser.runParserCategory (← getEnv) `term "foo!" | throwError "foo parse failed"
  unless stx.isOfKind choiceKind && stx.getNumArgs == 2 do throwError "choice shape"
  IO.println s!"choice children: {stx.getArgs.map (·.getKind)}"
