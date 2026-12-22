import Lean

/-!
spec 002 FR16: Lean.Compiler.LCNF.CompilerM's ports, called from Lean: `Phase.ofNat` (an index past
the last constructor gives the last), `mkAuxParam` (its fresh `_y` name, borrow flag and local
context entry), `Decl.erase` (its parameter leaves the local context), and the private
`normExprImp.go`/`goApp` through `evalConst` on a substitution mapping to a variable, an erased
argument and a type, with and without the translator flag.
-/

open Lean Compiler LCNF

def priv (n : Name) : Name := mkPrivateNameCore `Lean.Compiler.LCNF.CompilerM n
def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def z : FVarId := ⟨`z⟩
def w : FVarId := ⟨`w⟩
def ty : Expr := .const ``Nat []
def phaseName : Phase → String
  | .base => "base"
  | .mono => "mono"
  | .impure => "impure"

#eval show CoreM Unit from do
  IO.println s!"Phase.ofNat: {phaseName (Phase.ofNat 0)} {phaseName (Phase.ofNat 1)} {phaseName (Phase.ofNat 2)} {phaseName (Phase.ofNat 7)}"
  let go ← unsafe evalConst (Purity → FVarSubst .pure → Bool → Expr → Expr) (priv `Lean.Compiler.LCNF.normExprImp.go)
  let goApp ← unsafe evalConst (Purity → FVarSubst .pure → Bool → Expr → Expr) (priv `Lean.Compiler.LCNF.normExprImp.goApp)
  let s : FVarSubst .pure := ((({} : FVarSubst .pure).insert x (.fvar y)).insert z .erased).insert w (.type ty)
  IO.println s!"go: {go .pure s false (.app (.fvar x) (.fvar z))} | {go .pure s true (.fvar x)} | {go .pure s false (.fvar w)} | {go .pure s false (.const ``Nat [])}"
  IO.println s!"goApp: {goApp .pure s false (.app (.app (.fvar x) (.fvar w)) (.fvar z))} | {goApp .pure s true (.app (.fvar x) (.fvar y))}"
  CompilerM.run do
    let p ← mkAuxParam (pu := .pure) ty true
    IO.println s!"mkAuxParam: {p.binderName} {p.borrow} {p.type} in lctx {(← findParam? (pu := .pure) p.fvarId).isSome}"
    let q ← mkAuxParam (pu := .pure) ty
    IO.println s!"mkAuxParam: {q.binderName} {q.borrow}"
    let decl : Decl .pure := { (default : Decl .pure) with name := `f, params := #[p], value := .code (.return p.fvarId) }
    decl.erase
    IO.println s!"Decl.erase: {(← findParam? (pu := .pure) p.fvarId).isSome} {(← findParam? (pu := .pure) q.fvarId).isSome}"
