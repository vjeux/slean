import Lean

/-!
spec 002 FR16: ToLCNF's bindCases.go and bindCases.visitAlts (BindCasesM) called from Lean through
`evalConst`: `return x` jumps to the join point. The `_alt` pattern `let _x := _alt.1 x;
return _x` becomes a jump to a new join point recorded in the state, and visitAlts treats each
alternative's code the same way.
-/

open Lean Compiler LCNF

def nat : Expr := .const ``Nat []

def describe (names : List (FVarId × Name)) : Code .pure → String
  | .let d _ => s!"let {d.binderName}"
  | .jmp f args => s!"jmp {(names.lookup f).getD `unknown} ({args.size} args)"
  | .return _ => "return"
  | _ => "other"

#eval show CoreM Unit from do
  let go ← unsafe evalConst (FunDecl .pure → Code .pure → StateRefT (FVarIdMap (FunDecl .pure)) CompilerM (Code .pure)) (mkPrivateNameCore `Lean.Compiler.LCNF.ToLCNF `Lean.Compiler.LCNF.ToLCNF.bindCases.go)
  let visitAlts ← unsafe evalConst (FunDecl .pure → Array (Alt .pure) → StateRefT (FVarIdMap (FunDecl .pure)) CompilerM (Array (Alt .pure))) (mkPrivateNameCore `Lean.Compiler.LCNF.ToLCNF `Lean.Compiler.LCNF.ToLCNF.bindCases.visitAlts)
  let r ← (do
    let y : Param .pure ← mkParam `y nat false
    let jp ← mkAuxJpDecl #[y] (.return y.fvarId)
    let x : Param .pure ← mkParam `x nat false
    let (c₁, s₁) ← StateRefT'.run (go jp (.return x.fvarId)) {}
    let p : Param .pure ← mkParam `p nat false
    let alt ← mkFunDecl (.num `_alt 1) (.forallE `p nat nat .default) #[p] (.return p.fvarId)
    let v ← mkLetDecl `_x nat (.fvar alt.fvarId #[.fvar x.fvarId] : LetValue .pure)
    let (c₂, s₂) ← StateRefT'.run (go jp (.let v (.return v.fvarId))) {}
    let altJps := s₂.toList.map fun (_, d) => (d.fvarId, d.binderName)
    let (alts, s₃) ← StateRefT'.run (visitAlts jp #[.default (.return x.fvarId)]) {}
    let names := [(jp.fvarId, `jp)] ++ altJps
    let altsDesc := alts.toList.map fun alt => describe names alt.getCode
    return (describe names c₁, s₁.size, describe names c₂, s₂.size, altsDesc, s₃.size) : CompilerM _).run
  IO.println s!"go (return): {r.1}; state {r.2.1}"
  IO.println s!"go (_alt): {r.2.2.1}; state {r.2.2.2.1}"
  IO.println s!"visitAlts: {r.2.2.2.2.1}; state {r.2.2.2.2.2}"
