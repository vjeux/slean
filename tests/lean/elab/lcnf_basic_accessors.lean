import Lean
/-!
spec 002 FR16 / spec 019: LCNF.Basic's accessors and predicates (`FunDecl.*`, `Cases.*`,
`CtorInfo.isRef/isScalar/type`, `Param.toExpr/toArg`, `Arg.toLetValue`, `CodeDecl.fvarId`,
`Code.isDecl/isFun/isReturnOf`, `Decl.size/getArity` and the inline-attribute queries), called from
Lean.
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

#eval runTest
