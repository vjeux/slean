import Lean
/-!
spec 002 FR16 / spec 019: LCNF.Basic's accessors and predicates (`FunDecl.*`, `Cases.*`,
`CtorInfo.isRef/isScalar/type`, `Param.toExpr/toArg`, `Arg.toLetValue`, `CodeDecl.fvarId`,
`Code.isDecl/isFun/isReturnOf/toCodeDecl!`, `Decl.size/getArity/isCasesOnParam?`, the
inline-attribute queries, `LitValue.toExpr`, `LetValue.toExpr`, `Cases.getCtorNames`,
`Decl.castPurity!` and `Decl.instantiateTypeLevelParams`) and the CoreM
`hasLocalInst`/`Decl.isTemplateLike`, called from Lean.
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
  -- batch 4: the `toExpr`s, getCtorNames, castPurity! (same purity) and instantiateTypeLevelParams.
  IO.println s!"LitValue.toExpr: {LitValue.toExpr (.nat 7)} {LitValue.toExpr (.str "s")} {LitValue.toExpr (.uint8 200)} {LitValue.toExpr (.uint64 5)} {LitValue.toExpr (.usize 9)}"
  let lv : LetValue .impure := .oproj 2 x
  IO.println s!"LetValue.toExpr: {lv.toExpr} {(LetValue.sproj 1 8 x : LetValue .impure).toExpr} {(LetValue.reset 3 y : LetValue .impure).toExpr}"
  IO.println s!"LetValue.toExpr: {(LetValue.reuse x i2 true #[.fvar y] : LetValue .impure).toExpr} {(LetValue.box ty y : LetValue .impure).toExpr} {(LetValue.isShared y : LetValue .impure).toExpr}"
  IO.println s!"LetValue.toExpr: {(LetValue.fap `f #[.fvar x, .erased] : LetValue .impure).toExpr} {(LetValue.const ``Nat.succ [] #[.fvar x] : LetValue .pure).toExpr} {(LetValue.lit (.nat 3) : LetValue .pure).toExpr}"
  let cs2 : Cases .pure := ⟨``Bool, ty, x, #[.alt ``Bool.true #[] r, .alt ``Bool.false #[] r, .default r]⟩
  IO.println s!"Cases.getCtorNames: {cs2.getCtorNames.toList}"
  IO.println s!"Decl.castPurity!: {(decl.castPurity! .pure).name}"
  IO.println s!"Decl.instantiateTypeLevelParams: {({ decl with levelParams := [`u], type := .sort (.param `u) }).instantiateTypeLevelParams [.zero]}"
  -- batch 5: Code.instantiateValueLevelParams over a let (type and constant levels), a jp and an unreach.
  let du : LetDecl .pure := { fvarId := y, binderName := `a, type := .sort (.param `u), value := .const ``List.nil [.param `u] #[.type (.sort (.param `u))] }
  let fu : FunDecl .pure := ⟨x, `j, #[{ fvarId := y, binderName := `q, type := .sort (.param `u), borrow := false }], .sort (.param `u), .unreach (.sort (.param `u))⟩
  let cu : Code .pure := .let du (.jp fu (.return y))
  match cu.instantiateValueLevelParams [`u] [.zero] with
  | .let d (.jp f _) =>
    IO.println s!"instantiateValueLevelParams: {d.type} {match d.value with | .const n us args => s!"{n} {us} {args.size}" | _ => "other"} {f.type} {f.params[0]!.type} {match f.value with | .unreach t => toString t | _ => "other"}"
  | _ => IO.println "instantiateValueLevelParams: other"
  IO.println s!"instantiateValueLevelParams same: {unsafe ptrAddrUnsafe (cu.instantiateValueLevelParams [] []) == ptrAddrUnsafe cu}"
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
