import Lean
open Lean

/-! The start-up initFns batch 27 switches to Rust (options, trace classes, refs and extensions of
Data.Format, Util.Trace, Message, Meta.ExprDefEq/SynthInstance/PPGoal/Eqns/WHNF/TryThis/Basic/
Injective/Coe/Instances, Meta.Match, Constructions, SizeOf and Simp), against Lean: each option's
declaration (name, default, description, declaring module) and the trace classes' registration. -/

def opts : List Name := [`format.width, `format.unicode, `format.indent, `format.inputWidth,
  `trace.profiler, `trace.profiler.threshold, `trace.profiler.useHeartbeats, `trace.profiler.output,
  `trace.profiler.serve, `trace.profiler.output.pp, `maxTraceChildren,
  `backward.isDefEq.lazyProjDelta, `backward.isDefEq.lazyWhnfCore, `backward.isDefEq.respectTransparency,
  `backward.isDefEq.implicitBump, `backward.synthInstance.canonInstances, `synthInstance.maxHeartbeats,
  `synthInstance.maxSize, `synthInstance.checkSynthOrder, `pp.auxDecls, `pp.implementationDetailHyps,
  `pp.inaccessibleNames, `pp.showLetValues, `pp.showLetValues.threshold, `smartUnfolding,
  `backward.whnf.reducibleClassField, `backward.eqns.nonrecursive, `backward.eqns.deepRecursiveSplit,
  `backward.match.sparseCases, `backward.match.rowMajor, `match.maxCounterExamples, `bootstrap.genMatcherCode,
  `genCtorIdx, `genSizeOf, `genSizeOfSpec, `genInjectivity, `backward.dsimp.instances, `backward.dsimp.proofs,
  `backward.dsimp.useDefEqAttr, `simp.rfl.checkTransparency, `warning.simp.otherHead, `warning.simp.varHead,
  `linter.loopingSimpArgs, `maxSynthPendingDepth, `debug.synthInstance.checkCacheHits]

#eval show IO Unit from do
  let decls ← getOptionDecls
  for n in opts do
    match decls.find? n with
    | some d => IO.println s!"{n}: {repr d.defValue} [{d.declName}] {d.descr.take 50}"
    | none => IO.println s!"{n}: (none)"

#eval show IO Unit from do
  let decls ← getOptionDecls
  for c in [`trace.Meta.isDefEq, `trace.Meta.synthInstance, `trace.Meta.Match.debug, `trace.Meta.Match.match,
      `trace.Meta.isDefEq.whnf, `trace.Meta.isDefEq.printTransparency, `trace.Meta.whnf, `trace.debug] do
    match decls.find? c with
    | some d => IO.println s!"{c}: {repr d.defValue} [{d.declName}]"
    | none => IO.println s!"{c}: (none)"
