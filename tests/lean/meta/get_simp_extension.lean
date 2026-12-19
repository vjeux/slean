import Lean
open Lean Meta

/-! getSimpExtension? against Lean: the registered simp sets (`simp`, `seval`, a library set)
and an unknown attribute. -/

#eval show MetaM Unit from do
  for n in [`simp, `seval, `bitvec_to_nat, `notASimpSet] do
    match ← getSimpExtension? n with
    | some ext => IO.println s!"{n}: {ext.ext.name}"
    | none => IO.println s!"{n}: none"
