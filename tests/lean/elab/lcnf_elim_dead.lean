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
