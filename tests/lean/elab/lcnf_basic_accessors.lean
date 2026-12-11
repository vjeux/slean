import Lean
/-!
spec 002 FR16 / spec 019: LCNF.Basic's accessors and predicates (`FunDecl.*`, `Cases.*`,
`CtorInfo.isRef/isScalar/type`, `Param.toExpr/toArg`, `Arg.toLetValue`, `CodeDecl.fvarId`,
`Code.isDecl/isFun/isReturnOf/toCodeDecl!`, `Decl.size/getArity/isCasesOnParam?`, the
inline-attribute queries) and the CoreM `hasLocalInst`/`Decl.isTemplateLike`, called from Lean.
-/
open Lean Compiler LCNF

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def ty : Expr := .const ``Nat []

def runTest : IO Unit := do
  let r : Code .pure := .return x
  let f : FunDecl .pure := ⟨y, `g, #[{ fvarId := x, binderName := `p, type := ty, borrow := false }], ty, r⟩
  IO.println s!"FunDecl: {f.fvarId.name} {f.binderName} {f.params.size} {f.type} {f.getArity}"
  IO.println s!"FunDecl.updateBinderName: {(f.updateBinderName `h).binderName}"
  let p := f.toParam true
  IO.println s!"FunDecl.toParam: {p.fvarId.name} {p.binderName} {p.type} {p.borrow}"
  IO.println s!"Param.toExpr: {p.toExpr}"
  IO.println s!"Param.toArg: {match p.toArg with | .fvar f => f.name | _ => `other}"
  let cs : Cases .pure := ⟨``Bool, ty, x, #[.default r]⟩
  IO.println s!"Cases: {cs.typeName} {cs.resultType} {cs.discr.name} {cs.alts.size} {(cs.updateAlts #[]).alts.size}"
  IO.println s!"Alt.getCode: {match (Alt.default r : Alt .pure).getCode with | .return f => f.name | _ => `other}"
  let i1 : CtorInfo := { name := `A, cidx := 0, size := 0, usize := 0, ssize := 0 }
  let i2 : CtorInfo := { name := `B, cidx := 1, size := 1, usize := 0, ssize := 0 }
  let i3 : CtorInfo := { name := `C, cidx := 2, size := 0, usize := 0, ssize := 4 }
  IO.println s!"CtorInfo: {i1.isRef} {i1.isScalar} {i1.type} / {i2.isRef} {i2.isScalar} {i2.type} / {i3.isRef} {i3.type}"
  let a : Arg .pure := .fvar x
  IO.println s!"Arg.toLetValue: {match a.toLetValue with | .fvar f args => s!"fvar {f.name} {args.size}" | _ => "other"} {match (Arg.erased : Arg .pure).toLetValue with | .erased => "erased" | _ => "other"}"
  let d : LetDecl .pure := { fvarId := y, binderName := `a, type := ty, value := .erased }
  IO.println s!"CodeDecl.fvarId: {(CodeDecl.let d).fvarId.name} {(CodeDecl.jp f : CodeDecl .pure).fvarId.name}"
  let l : Code .pure := .let d r
  IO.println s!"Code.isDecl: {l.isDecl} {r.isDecl} isFun: {(Code.fun f r : Code .pure).isFun} {l.isFun}"
  IO.println s!"Code.isReturnOf: {r.isReturnOf x} {r.isReturnOf y}"
  let decl : Decl .pure := { name := `f, levelParams := [], type := ty, params := #[p], value := .code l, inlineAttr? := some .alwaysInline }
  IO.println s!"Decl: size {decl.size} arity {decl.getArity} inline {decl.inlineAttr} noinline {decl.noinlineAttr} inlineIfReduce {decl.inlineIfReduceAttr} alwaysInline {decl.alwaysInlineAttr} inlineable {decl.inlineable}"
  let decl2 := { decl with inlineAttr? := some .noinline }
  IO.println s!"Decl noinline: noinline {decl2.noinlineAttr} inlineable {decl2.inlineable} / none: {({ decl with inlineAttr? := none }).inlineable}"
  IO.println s!"Code.toCodeDecl!: {(l.toCodeDecl!).fvarId.name} {(jp' f r).toCodeDecl!.fvarId.name}"
  let casesCode : Code .pure := .let d (.cases ⟨``Bool, ty, x, #[.default r]⟩)
  let decl3 : Decl .pure := { decl with params := #[p, { p with fvarId := x }], value := .code casesCode }
  IO.println s!"Decl.isCasesOnParam?: {decl3.isCasesOnParam?} {decl.isCasesOnParam?}"
where
  jp' (f : FunDecl .pure) (k : Code .pure) : Code .pure := .jp f k

#eval runTest

open Lean Meta in
#eval show CoreM Unit from do
  -- `hasLocalInst`: an instance-implicit binder, an implicit binder whose type is a class, none.
  let t1 ← (MetaM.run' do
    let ty ← Meta.inferType (mkConst ``List.sum [.zero])
    return ty)
  IO.println s!"hasLocalInst List.sum: {← hasLocalInst t1}"
  IO.println s!"hasLocalInst Nat → Nat: {← hasLocalInst (.forallE `n (.const ``Nat []) (.const ``Nat []) .default)}"
  let some d := getDeclCore? (← getEnv) baseExt ``List.sum | IO.println "no base decl"
  IO.println s!"isTemplateLike List.sum: {← d.isTemplateLike}"
