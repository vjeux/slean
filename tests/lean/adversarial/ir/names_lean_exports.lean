-- lean_exe: supportInterpreter = true
import Lean
/-!
Functions of Lean's that it exports under a name of their own for the kernel, up to v4.35, and that nothing else calls. A
program that does was not linked until Dec 28, 2026: `undefined reference to lean_mk_axiom_val`, and seven more.
-/
open Lean

def main : IO Unit := do
  let n := `a.b
  let nat := mkConst ``Nat
  let one := mkRawNatLit 1
  let axiomVal := mkAxiomValEx n [`u] nat true
  IO.println s!"{axiomVal.name} {axiomVal.levelParams} {axiomVal.type} {axiomVal.isUnsafe}"
  let theoremVal := mkTheoremValEx n [`u] nat one [n, `c]
  IO.println s!"{theoremVal.name} {theoremVal.levelParams} {theoremVal.type} {theoremVal.value} {theoremVal.all}"
  let opaqueVal := mkOpaqueValEx n [`u] nat one true [n]
  IO.println s!"{opaqueVal.name} {opaqueVal.levelParams} {opaqueVal.type} {opaqueVal.value} {opaqueVal.isUnsafe} {opaqueVal.all}"
  for kind in [QuotKind.type, .ctor, .lift, .ind] do
    IO.println <| match (mkQuotValEx n [] nat kind).kindEx with
      | .type => "type"
      | .ctor => "ctor"
      | .lift => "lift"
      | .ind => "ind"
  IO.println (mkReducibilityHintsRegularEx 77).getHeightEx
  IO.println (repr (mkMVarEx ⟨n⟩))
  IO.println (repr (mkLevelMVarEx ⟨n⟩))
  let decls ← getOptionDeclsArray
  let names := decls.map (·.1)
  IO.println s!"{decls.size == (← getOptionDecls).foldl (fun k _ _ => k + 1) 0} {names.contains `pp.all} {names.contains `a.b}"
  IO.println s!"{decls.all fun (name, decl) => decl.name == name || !decl.descr.isEmpty}"
