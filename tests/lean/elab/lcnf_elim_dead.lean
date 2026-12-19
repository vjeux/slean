import Lean

/-!
spec 002 FR16: Lean.Compiler.LCNF.ElimDead's pure ports, called through their private names with
`evalConst`: `collectLocalDeclsArg` (a variable, an erased and a type argument),
`collectLocalDeclsArgs` (a repeated variable), `collectLocalDeclsLetValue` (an application of a
variable, `reuse`, `oproj`, a literal, `fap`), and `LetValue.safeToElim` (nullary and applied
`fap`, `fvar`, `ctor`, and any value in the pure phase).
-/

open Lean Compiler LCNF

def priv (n : Name) : Name := mkPrivateNameCore `Lean.Compiler.LCNF.ElimDead n

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def z : FVarId := ⟨`z⟩
def ci : CtorInfo := ⟨`C, 0, 1, 0, 0⟩

def names (s : FVarIdSet) : List Name := s.toList.map (·.name)

#eval show CoreM Unit from do
  let arg ← unsafe evalConst (Purity → FVarIdSet → Arg .pure → FVarIdSet) (priv `Lean.Compiler.LCNF.collectLocalDeclsArg)
  let args ← unsafe evalConst (Purity → FVarIdSet → Array (Arg .pure) → FVarIdSet) (priv `Lean.Compiler.LCNF.collectLocalDeclsArgs)
  let lv ← unsafe evalConst (Purity → FVarIdSet → LetValue .impure → FVarIdSet) (priv `Lean.Compiler.LCNF.collectLocalDeclsLetValue)
  let safe ← unsafe evalConst (Purity → LetValue .impure → Bool) (priv `Lean.Compiler.LCNF.LetValue.safeToElim)
  IO.println s!"arg: {names (arg .pure {} (.fvar x))} {names (arg .pure {} .erased)} {names (arg .pure {} (.type (.const ``Nat [])))}"
  IO.println s!"args: {names (args .pure {} #[.fvar x, .erased, .fvar y, .fvar x])}"
  IO.println s!"letValue: {names (lv .impure {} (.fvar z #[.fvar x]))} {names (lv .impure {} (.reuse y ci true #[.fvar x]))} {names (lv .impure {} (.oproj 0 x))} {names (lv .impure {} (.lit (.nat 1)))} {names (lv .impure {} (.fap `f #[.fvar y]))}"
  IO.println s!"safeToElim: {safe .impure (.fap `f #[])} {safe .impure (.fap `f #[.fvar x])} {safe .impure (.fvar x #[])} {safe .impure (.ctor ci #[])} {safe .pure (.fvar x #[])}"

/-- A code's shape: its binders and the variables it returns, jumps to and cases on. -/
partial def shape : Code .pure → String
  | .let d k => s!"let {d.fvarId.name}; {shape k}"
  | .fun d k _ => s!"fun {d.fvarId.name} ({shape d.value}); {shape k}"
  | .jp d k => s!"jp {d.fvarId.name} ({shape d.value}); {shape k}"
  | .return f => s!"return {f.name}"
  | .jmp f _ => s!"jmp {f.name}"
  | .cases c => s!"cases {c.discr.name} [{", ".intercalate (c.alts.toList.map fun a => shape a.getCode)}]"
  | .unreach _ => "unreach"
  | _ => "other"

def ty : Expr := .const ``Nat []
def a : FVarId := ⟨`a⟩
def b : FVarId := ⟨`b⟩
def f : FVarId := ⟨`f⟩
def letD (v : FVarId) (val : LetValue .pure) : LetDecl .pure := { fvarId := v, binderName := v.name, type := ty, value := val }
def funD (v : FVarId) (body : Code .pure) : FunDecl .pure := ⟨v, v.name, #[], ty, body⟩

-- `Code.elimDead`, `visitFunDecl` and the collectors in ElimDead's `StateRefT UsedLocalDecls CompilerM`.
#eval show CoreM Unit from do
  let elimDead ← unsafe evalConst (Purity → Code .pure → StateRefT FVarIdSet CompilerM (Code .pure)) (priv `Lean.Compiler.LCNF.Code.elimDead)
  let visitFun ← unsafe evalConst (Purity → FunDecl .pure → StateRefT FVarIdSet CompilerM (FunDecl .pure)) (priv `Lean.Compiler.LCNF.visitFunDecl)
  let collectArg ← unsafe evalConst (Purity → Arg .pure → StateRefT FVarIdSet CompilerM Unit) (priv `Lean.Compiler.LCNF.collectArgM)
  let collectLetValue ← unsafe evalConst (Purity → LetValue .pure → StateRefT FVarIdSet CompilerM Unit) (priv `Lean.Compiler.LCNF.collectLetValueM)
  let collectFVar ← unsafe evalConst (FVarId → StateRefT FVarIdSet CompilerM Unit) (priv `Lean.Compiler.LCNF.collectFVarM)
  let zero : LetValue .pure := .const ``Nat.zero [] #[]
  let succA : LetValue .pure := .const ``Nat.succ [] #[.fvar a]
  let codes : List (Code .pure) := [
    .let (letD a zero) (.let (letD b succA) (.return a)),
    .let (letD a zero) (.let (letD b succA) (.return b)),
    .let (letD a zero) (.fun (funD f (.return a)) (.return a)),
    .let (letD a zero) (.jp (funD f (.return a)) (.jmp f #[])),
    .let (letD a zero) (.let (letD b succA) (.cases ⟨``Bool, ty, x, #[.alt ``Bool.true #[] (.return b), .default (.return x)]⟩))]
  CompilerM.run do
    for c in codes do
      let (c', s) ← (elimDead .pure c).run {}
      IO.println s!"elimDead: {shape c} => {shape c'}, used {names s}"
    let (d, s) ← (visitFun .pure (funD f (.let (letD a zero) (.let (letD b succA) (.return a))))).run {}
    IO.println s!"visitFunDecl: {shape d.value}, used {names s}"
    let ((), s) ← (do collectFVar y; collectArg .pure (.fvar x); collectArg .pure .erased; collectLetValue .pure (.fvar z #[.fvar a])).run {}
    IO.println s!"collectors: {names s}"
