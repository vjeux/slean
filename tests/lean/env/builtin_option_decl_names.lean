import Lean
/-!
spec 002 FR24: a `register_builtin_option` ported to Rust registers the declaration name Lean's
own `decl_name%` gives, private ones included: an option declared outside a `public section` of
a `module` file is `_private.<M>.0.<namespace>.<name>` (`doc.verso.suggestions`,
`showTacticDiff`), and the language server's references (`.ilean`) to `set_option` name it.
-/
open Lean

#eval show IO Unit from do
  let decls ← getOptionDecls
  for n in [`doc.verso, `doc.verso.module, `doc.verso.suggestions, `linter.doc.deferred,
      `internal.parseQuotWithCurrentStage, `showTacticDiff, `genCtorIdx,
      `backward.linearNoConfusionType, `tactic.customEliminators,
      `tactic.fun_induction.unfolding, `autoTry.onEmptyProof, `experimental.vcgen] do
    match decls.find? n with
    | some d => IO.println s!"{n}: {d.declName}"
    | none => IO.println s!"{n}: not registered"
