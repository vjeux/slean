import Lean
/-!
spec 023 FR69 (exact output): `Lean.Compiler.LCNF.PhaseExt`'s lookups and saves, ported to Rust
(they used to run the compiled originals), against Lean's own: `getDeclAt?` per phase (the impure
phase's error included), `getLocalDeclAt?`, `getLocalImpureDecl?`, `getImpureSignature?`, a
declaration saved with `Decl.saveBase`/`saveMono` read back, and the module's `.olean` (the saved
declarations are not exported: they name no public declaration), and `getImpureDeclIndices`.
-/

open Lean Compiler LCNF

def foo (n : Nat) : Nat := n + 1

def bar (xs : List Nat) : Nat := xs.foldl (· + ·) 0

def describe (d? : Option (Decl pu)) : String :=
  match d? with
  | some d => s!"{d.name} ({d.params.size} params)"
  | none => "none"

#eval show CoreM Unit from do
  IO.println s!"base foo: {describe (← getDeclAt? ``foo .base)}"
  IO.println s!"mono foo: {describe (← getDeclAt? ``foo .mono)}"
  IO.println s!"base bar: {describe (← getDeclAt? ``bar .base)}"
  IO.println s!"base missing: {describe (← getDeclAt? `missing .base)}"
  IO.println s!"base List.map: {(← getDeclAt? ``List.map .base).isSome}"
  try
    let _ ← getDeclAt? ``foo .impure
    IO.println "impure: no error"
  catch e =>
    IO.println s!"impure: {← e.toMessageData.toString}"

#eval show CoreM Unit from do
  for phase in [Phase.base, .mono, .impure] do
    let d ← (getLocalDeclAt? ``foo phase).run (phase := phase)
    IO.println s!"local {phase} foo: {describe d}"
  IO.println s!"local impure foo: {describe (← getLocalImpureDecl? ``foo)}"
  IO.println s!"impure signature foo: {(← getImpureSignature? ``foo).map (·.name)}"
  IO.println s!"local missing: {describe (← (getLocalDeclAt? `missing .base).run)}"

#eval show CoreM Unit from do
  let some d ← getDeclAt? ``foo .base | throwError "no base declaration for foo"
  ({ d with name := `fooCopy } : Decl .pure).saveBase
  IO.println s!"saved base: {describe (← getBaseDecl? `fooCopy)}"
  IO.println s!"saved base, mono: {describe (← getMonoDecl? `fooCopy)}"
  let some m ← getDeclAt? ``foo .mono | throwError "no mono declaration for foo"
  ({ m with name := `fooMonoCopy } : Decl .pure).saveMono
  IO.println s!"saved mono: {describe (← getDeclAt? `fooMonoCopy .mono)}"
  let d ← (getLocalDeclAt? `fooCopy .base).run
  IO.println s!"saved base, local: {describe d}"

#eval show CoreM Unit from do
  let m := getImpureDeclIndices (← getEnv) #[``foo, ``bar, ``describe]
  IO.println s!"impure indices: foo {m[``foo]?}, bar {m[``bar]?}, describe {m[``describe]?}, size {m.size}"
