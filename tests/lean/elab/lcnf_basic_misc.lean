import Lean

/-!
spec 002 FR16: LCNF.Basic batch 6, called from Lean: `Purity.ofNat` (an index past the last
constructor), `LetValue.isPersistent`, `attachCodeDecls.go` (all and a prefix of the declarations),
`Alt.getParams`, `Cases.extractAlt!` (a constructor's alternative and the default one),
`Decl.isCasesOnParam?.go`, `markRecDecls`' `go` and `visit`, and Code's equality: `==` (Lean's
`eqImp`) on equal, different and identical code, and `eqFunDecl`, `eqCases` and `eqAlt`. The
private ones go through `evalConst`.
-/

open Lean Compiler LCNF

def priv (n : Name) : Name := mkPrivateNameCore `Lean.Compiler.LCNF.Basic n
def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def z : FVarId := ⟨`z⟩
def ty : Expr := .const ``Nat []
def zero : LetValue .pure := .const ``Nat.zero [] #[]
def p (v : FVarId) : Param .pure := { fvarId := v, binderName := v.name, type := ty, borrow := false }
def ld (v : FVarId) (val : LetValue .pure) : LetDecl .pure := { fvarId := v, binderName := v.name, type := ty, value := val }
def fd (v : FVarId) (body : Code .pure) : FunDecl .pure := ⟨v, v.name, #[], ty, body⟩
def purityName : Purity → String
  | .pure => "pure"
  | .impure => "impure"
partial def shape : Code .pure → String
  | .let d k => s!"let {d.fvarId.name}; {shape k}"
  | .fun d k _ => s!"fun {d.fvarId.name}; {shape k}"
  | .jp d k => s!"jp {d.fvarId.name}; {shape k}"
  | .return f => s!"return {f.name}"
  | _ => "other"
def altName : Alt .pure → String
  | .alt n .. => toString n
  | .default .. => "default"
  | .ctorAlt i .. => toString i.name

#eval show CoreM Unit from do
  IO.println s!"Purity.ofNat: {purityName (Purity.ofNat 0)} {purityName (Purity.ofNat 1)} {purityName (Purity.ofNat 5)}"
  IO.println s!"isPersistent: {(LetValue.fap `f #[] : LetValue .impure).isPersistent} {(LetValue.fap `f #[.fvar x] : LetValue .impure).isPersistent} {(LetValue.erased : LetValue .impure).isPersistent}"
  let go ← unsafe evalConst (Purity → Array (CodeDecl .pure) → Nat → Code .pure → Code .pure) (priv `Lean.Compiler.LCNF.attachCodeDecls.go)
  let ds : Array (CodeDecl .pure) := #[.let (ld x zero), .fun (fd y (.return x)), .jp (fd z (.return y))]
  IO.println s!"attachCodeDecls.go: {shape (go .pure ds 3 (.return z))} | {shape (go .pure ds 1 (.return x))}"
  IO.println s!"getParams: {(Alt.getParams (.alt ``Bool.true #[p x, p y] (.return x))).map (·.binderName)} {(Alt.getParams (.default (.return x))).size}"
  let cs : Cases .pure := ⟨``Bool, ty, x, #[.alt ``Bool.true #[] (.return x), .default (.return y)]⟩
  let (a, c) := cs.extractAlt! ``Bool.true
  IO.println s!"extractAlt!: {altName a} rest {c.alts.map altName}"
  let (a, c) := cs.extractAlt! ``Bool.false
  IO.println s!"extractAlt! default: {altName a} rest {c.alts.map altName}"
  let isCasesGo ← unsafe evalConst (Purity → Decl .pure → Purity → Code .pure → Option Nat) (priv `Lean.Compiler.LCNF.Decl.isCasesOnParam?.go)
  let d : Decl .pure := { (default : Decl .pure) with name := `f, params := #[p x, p y], value := .code (.return x) }
  IO.println s!"isCasesOnParam?.go: {isCasesGo .pure d .pure (.let (ld z zero) (.cases ⟨``Bool, ty, y, #[]⟩))} {isCasesGo .pure d .pure (.return x)} {isCasesGo .pure d .pure (.cases ⟨``Bool, ty, z, #[]⟩)}"
  let mrVisit ← unsafe evalConst (Purity → Array (Decl .pure) → Purity → Code .pure → StateM NameSet Unit) (priv `Lean.Compiler.LCNF.markRecDecls.visit)
  let mrGo ← unsafe evalConst (Purity → Array (Decl .pure) → StateM NameSet Unit) (priv `Lean.Compiler.LCNF.markRecDecls.go)
  let f1 : Decl .pure := { (default : Decl .pure) with name := `f, value := .code (.let (ld x (.const `g [] #[])) (.return x)) }
  let g1 : Decl .pure := { (default : Decl .pure) with name := `g, value := .code (.let (ld x (.const `h [] #[])) (.return x)) }
  let ((), s) := (mrGo .pure #[f1, g1]).run {}
  IO.println s!"markRecDecls.go: {s.toList}"
  let ((), s) := (mrVisit .pure #[f1, g1] .pure (.let (ld y (.const `f [] #[])) (.let (ld z (.const `g [] #[])) (.return z)))).run {}
  IO.println s!"markRecDecls.visit: {s.toList}"
  let c1 : Code .pure := .let (ld x zero) (.return x)
  let c2 : Code .pure := .let (ld x zero) (.return x)
  let c3 : Code .pure := .let (ld x zero) (.return y)
  IO.println s!"Code ==: {c1 == c2} {c1 == c3} {c1 == c1} {(Code.cases cs) == (Code.cases cs)}"
  let eqFun ← unsafe evalConst (Purity → FunDecl .pure → FunDecl .pure → Bool) (priv `Lean.Compiler.LCNF.eqFunDecl)
  let eqCases ← unsafe evalConst (Purity → Cases .pure → Cases .pure → Bool) (priv `Lean.Compiler.LCNF.eqCases)
  let eqAlt ← unsafe evalConst (Purity → Alt .pure → Alt .pure → Bool) (priv `Lean.Compiler.LCNF.eqAlt)
  IO.println s!"eqFunDecl: {eqFun .pure (fd y c1) (fd y c2)} {eqFun .pure (fd y c1) (fd z c1)}"
  IO.println s!"eqCases: {eqCases .pure cs cs} {eqCases .pure cs ⟨``Bool, ty, y, cs.alts⟩}"
  IO.println s!"eqAlt: {eqAlt .pure (.default c1) (.default c2)} {eqAlt .pure (.default c1) (.alt ``Bool.true #[] c1)}"
