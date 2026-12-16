import Lean

/-!
spec 002 FR16: Simp.JpCases' helpers called from Lean, the private ones through `evalConst`:
- isJpCases? on a cases on the second parameter, on a declaration without parameters and on a
  cases on another variable;
- isJpCases?.go with a `let` prefix beyond and within the threshold;
- extractJpCases and its go;
- mkJpAlt for an alternative that does not and one that does depend on the cased parameter
  (its parameters are fresh, so it prints counts and flags);
- mkJmpNewArgs and mkJmpArgsAtJp, with an index past the arguments.
-/

open Lean Compiler LCNF Simp

def priv (n : Name) : Name := mkPrivateNameCore `Lean.Compiler.LCNF.Simp.JpCases n
def fv (s : String) : FVarId := ⟨Name.mkSimple s⟩
def nat : Expr := .const ``Nat []
def p (v : FVarId) : Param .pure := { fvarId := v, binderName := v.name, type := nat, borrow := false }
def ld (v : FVarId) : LetDecl .pure := { fvarId := v, binderName := v.name, type := nat, value := .const ``Nat.zero [] #[] }
def cs (d : FVarId) : Cases .pure := ⟨``Nat, nat, d, #[.default (.return d)]⟩
def fd (ps : Array (Param .pure)) (body : Code .pure) : FunDecl .pure := ⟨fv "jp", `jp, ps, nat, body⟩
def argNames (as : Array (Arg .pure)) : Array Name := as.map fun | .fvar f => f.name | _ => `other

#eval show CoreM Unit from do
  let d := fd #[p (fv "x"), p (fv "y")] (.let (ld (fv "z")) (.cases (cs (fv "y"))))
  let r₁ ← (isJpCases? d).run
  let r₂ ← (isJpCases? (fd #[] (.cases (cs (fv "y"))))).run
  let r₃ ← (isJpCases? (fd #[p (fv "x")] (.cases (cs (fv "w"))))).run
  IO.println s!"isJpCases?: {r₁} {r₂} {r₃}"
  let go ← unsafe evalConst (FunDecl .pure → Nat → Code .pure → Nat → Option Nat) (priv `Lean.Compiler.LCNF.Simp.isJpCases?.go)
  IO.println s!"isJpCases?.go: {go d 0 d.value 0} {go d 1 d.value 0} {go d 1 d.value 1}"
  let ex ← unsafe evalConst (Code .pure → Array (CodeDecl .pure) × Cases .pure) (priv `Lean.Compiler.LCNF.Simp.extractJpCases)
  let exGo ← unsafe evalConst (Code .pure → Array (CodeDecl .pure) → Array (CodeDecl .pure) × Cases .pure) (priv `Lean.Compiler.LCNF.Simp.extractJpCases.go)
  let (ds, c) := ex (.let (ld (fv "a")) (.let (ld (fv "b")) (.cases (cs (fv "y")))))
  IO.println s!"extractJpCases: {ds.map (·.fvarId.name)} on {c.discr.name}"
  let (ds, c) := exGo (.let (ld (fv "b")) (.cases (cs (fv "y")))) #[.let (ld (fv "a"))]
  IO.println s!"extractJpCases.go: {ds.map (·.fvarId.name)} on {c.discr.name}"
  let mkJpAlt ← unsafe evalConst (Array (CodeDecl .pure) → Array (Param .pure) → Nat → Array (Param .pure) → Code .pure → Bool → CompilerM JpCasesAlt) (priv `Lean.Compiler.LCNF.Simp.mkJpAlt)
  let ps := #[p (fv "x"), p (fv "y")]
  let a₁ ← (mkJpAlt #[] ps 1 #[p (fv "f")] (.return (fv "x")) false).run
  let a₂ ← (mkJpAlt #[] ps 1 #[p (fv "f")] (.return (fv "y")) true).run
  IO.println s!"mkJpAlt: {a₁.decl.params.size} {a₁.default} {a₁.dependsOnDiscr} | {a₂.decl.params.size} {a₂.default} {a₂.dependsOnDiscr}"
  let newArgs ← unsafe evalConst (Array (Arg .pure) → Nat → Array (Arg .pure) → Bool → Array (Arg .pure)) (priv `Lean.Compiler.LCNF.Simp.mkJmpNewArgs)
  let as : Array (Arg .pure) := #[.fvar (fv "a"), .fvar (fv "b"), .fvar (fv "c")]
  let fs : Array (Arg .pure) := #[.fvar (fv "f"), .fvar (fv "g")]
  IO.println s!"mkJmpNewArgs: {argNames (newArgs as 1 fs false)} {argNames (newArgs as 1 fs true)} {argNames (newArgs as 5 fs true)}"
  let atJp ← unsafe evalConst (Array (Param .pure) → Nat → Array (Param .pure) → Bool → Array (Arg .pure)) (priv `Lean.Compiler.LCNF.Simp.mkJmpArgsAtJp)
  IO.println s!"mkJmpArgsAtJp: {argNames (atJp ps 0 #[p (fv "f")] false)} {argNames (atJp ps 0 #[p (fv "f")] true)}"
