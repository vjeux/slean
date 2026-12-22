import Lean

/-!
spec 002 FR16: Lean.Compiler.LCNF.PhaseExt's private ports, called through their names with
`evalConst`: `declLt`/`sigLt`, and the sorted lookups `findDeclAtSorted?`/`findSigAtSorted?`
(`Array.binSearch` over names: present, absent between, before and after the entries, and an empty
array). lcnf_phase_ext_module.lean covers the transparency sets.
-/

open Lean Compiler LCNF

def priv (n : Name) : Name := mkPrivateNameCore `Lean.Compiler.LCNF.PhaseExt n

def mkDecl (n : Name) : Decl .pure := { (default : Decl .pure) with name := n }

#eval show CoreM Unit from do
  let declLt ← unsafe evalConst (Purity → Decl .pure → Decl .pure → Bool) (priv `Lean.Compiler.LCNF.declLt)
  let sigLt ← unsafe evalConst (Purity → Signature .pure → Signature .pure → Bool) (priv `Lean.Compiler.LCNF.sigLt)
  let findDecl ← unsafe evalConst (Purity → Array (Decl .pure) → Name → Option (Decl .pure)) (priv `Lean.Compiler.LCNF.findDeclAtSorted?)
  let findSig ← unsafe evalConst (Purity → Array (Signature .pure) → Name → Option (Signature .pure)) (priv `Lean.Compiler.LCNF.findSigAtSorted?)
  let decls := (#[`c, `a, `d.e, `b, `f].map mkDecl).qsort (declLt .pure)
  IO.println s!"sorted: {decls.map (·.name)}"
  for n in [`a, `b, `c, `d.e, `f, `b0, `A, `zz] do
    IO.println s!"findDeclAtSorted? {n}: {(findDecl .pure decls n).map (·.name)}"
  IO.println s!"empty: {(findDecl .pure #[] `a).map (·.name)}"
  let sigs := (decls.map (·.toSignature)).qsort (sigLt .pure)
  for n in [`a, `d.e, `g] do
    IO.println s!"findSigAtSorted? {n}: {(findSig .pure sigs n).map (·.name)}"
  IO.println s!"declLt: {declLt .pure (mkDecl `a) (mkDecl `b)} {declLt .pure (mkDecl `b) (mkDecl `a)} {declLt .pure (mkDecl `a) (mkDecl `a)}"
