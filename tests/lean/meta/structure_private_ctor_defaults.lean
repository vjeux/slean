-- spec 001 FR3 (byte-identical .olean files): a structure whose constructor is private (here
-- through a private field) adds its default-value functions (`S.a._default`) in the same
-- exporting mode as its flat constructor, `withExporting (isExporting := !isPrivateName
-- view.ctor.declName)` around mkFlatCtor and addDefaults (Lean/Elab/Structure.lean:1551), so the
-- public view has them as axioms and privateConstKindsExt records them. The port added them
-- outside that scope, so they were exported as definitions (corpus: leanprover/verso,
-- VersoManual.Basic).
module

public meta import Lean
public section

structure S where
  a : Nat := 3
  private b : Nat := 4

structure P where
  a : Nat := 3

open Lean in
#eval show CoreM Unit from do
  let env := (← getEnv).setExporting true
  for n in [`S.a._default, `P.a._default] do
    let k := match env.find? n with
      | some (.axiomInfo _) => "an axiom"
      | some (.defnInfo _) => "a definition"
      | some _ => "another kind"
      | none => "missing"
    IO.println s!"{n} is exported as {k}"
