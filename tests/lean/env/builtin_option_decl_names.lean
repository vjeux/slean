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

/-! The options of the tactics share's modules, with their defaults and descriptions (spec 002
FR24: names and descriptions as the compiled closed terms spell them). -/
#eval show IO Unit from do
  let decls ← getOptionDecls
  for n in [`experimental.module, `linter.ambiguousOpen,
      `deriving.beq.linear_construction_threshold, `deriving.decEq.linear_construction_threshold,
      `deriving.ord.linear_construction_threshold, `linter.unusedRCasesPattern, `tactic.hygienic,
      `linter.unnecessaryRwa, `linter.unnecessarySimpa, `cbv.warning, `cbv.maxSteps] do
    match decls.find? n with
    | some d => IO.println s!"{n}: {d.declName} | {repr d.defValue} | {repr d.descr}"
    | none => IO.println s!"{n}: not registered"

/-! TopDownAnalyze's trace classes, registered by one `builtin_initialize` block under its
initFn's name. -/
#eval show IO Unit from do
  let decls ← getOptionDecls
  for n in [`trace.pp.analyze, `trace.pp.analyze.annotate, `trace.pp.analyze.tryUnify,
      `trace.pp.analyze.error] do
    match decls.find? n with
    | some d => IO.println s!"{n}: {d.declName} | {repr d.defValue} | {repr d.descr}"
    | none => IO.println s!"{n}: not registered"


/-! Lets' `linter.tactic.unusedName` (its `register_builtin_option` initFn in Rust). -/
#eval show IO Unit from do
  let decls ← getOptionDecls
  for n in [`linter.tactic.unusedName] do
    match decls.find? n with
    | some d => IO.println s!"{n}: {d.declName} | {repr d.defValue} | {repr d.descr}"
    | none => IO.println s!"{n}: not registered"
