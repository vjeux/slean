import Lean
/-!
spec 023 FR73 (exact output): a compiler pass this file installs runs as interpreted Lean that
reads `CompilerM.State.lctx` itself, in the middle of the pipeline whose own passes keep the local
context in Rust; it finds every binder of the code there, and a parameter another such pass makes
before the pipeline's `saveBase` is there after it.
-/

open Lean Compiler LCNF

partial def missingIn (lctx : LCtx) : Code .pure → Array Name
  | .let decl k =>
    (if (lctx.letDecls .pure).contains decl.fvarId then #[] else #[decl.binderName])
      ++ missingIn lctx k
  | .fun decl k _ | .jp decl k =>
    (if (lctx.funDecls .pure).contains decl.fvarId then #[] else #[decl.binderName])
      ++ decl.params.filterMap (fun p =>
        if (lctx.params .pure).contains p.fvarId then none else some p.binderName)
      ++ missingIn lctx decl.value ++ missingIn lctx k
  | .cases c => c.alts.foldl (init := #[]) fun acc alt => acc ++ match alt with
    | .alt _ ps code _ =>
      ps.filterMap (fun p =>
        if (lctx.params .pure).contains p.fvarId then none else some p.binderName)
        ++ missingIn lctx code
    | .default code => missingIn lctx code
  | _ => #[]

def checkLCtx : Pass where
  phase := .base
  name := `checkLCtx
  run decls := do
    let lctx := (← getThe CompilerM.State).lctx
    for decl in decls do
      if let .code code := decl.value then
        let miss := missingIn lctx code
        unless miss.isEmpty do
          throwError "{decl.name}: not in the local context: {miss}"
        trace[Compiler.trace] "{decl.name}: {(lctx.letDecls .pure).size} let, {(lctx.funDecls .pure).size} fun, {(lctx.params .pure).size} params in the local context"
    return decls

def addParamPass : Pass where
  phase := .base
  name := `addParamPass
  run decls := do
    let p ← mkParam (pu := .pure) `extra (mkConst ``Nat) false
    trace[Compiler.trace] "made {p.binderName}"
    return decls

@[cpass] def addParamInstaller : PassInstaller :=
  .installBefore .base `saveBase fun _ => addParamPass

@[cpass] def checkLCtxInstaller : PassInstaller := .installAtEnd .base checkLCtx

set_option trace.Compiler.trace true in
def f (n : Nat) : Nat :=
  let g := fun x => x + n
  match n with
  | 0 => g 1
  | k + 1 => g k * g (k + 2)

/-- info: 63 -/
#guard_msgs in
#eval f 4
