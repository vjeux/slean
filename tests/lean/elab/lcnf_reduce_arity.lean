import Lean

/-!
spec 002 FR16: Lean.Compiler.LCNF.ReduceArity's `FindUsed` visitors and `ReduceArity.reduce`, called
from Lean with their context and state: `visitFVar` of a parameter and of another variable,
`visitArg`, `visitLetValue` (an fvar application, a recursive call passing its own parameter in
place, a partial recursive application whose missing parameter counts as used), `visit`,
`collectUsedParams`, and `reduce` with a parameter mask and with every parameter unused.
-/

open Lean Compiler LCNF

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def z : FVarId := ⟨`z⟩
def ty : Expr := .const ``Nat []
def p (v : FVarId) : Param .pure := { fvarId := v, binderName := v.name, type := ty, borrow := false }
def decl : Decl .pure := { (default : Decl .pure) with name := `f, params := #[p x, p y], value := .code (.return x) }
def names (s : FVarIdHashSet) : List Name := s.toList.map (·.name)
def letZ (v : LetValue .pure) : LetDecl .pure := { fvarId := z, binderName := `z, type := ty, value := v }

#eval show CoreM Unit from do
  CompilerM.run do
    let ctx : FindUsed.Context := { decl, params := (({} : FVarIdSet).insert x).insert y }
    let run (act : FindUsed.FindUsedM Unit) : CompilerM FVarIdHashSet := do
      let ((), s) ← (act.run ctx).run {}
      return s.used
    IO.println s!"visitFVar: {names (← run (FindUsed.visitFVar x))} {names (← run (FindUsed.visitFVar z))}"
    IO.println s!"visitArg: {names (← run (FindUsed.visitArg (.fvar y)))} {names (← run (FindUsed.visitArg .erased))}"
    IO.println s!"visitLetValue: {names (← run (FindUsed.visitLetValue (.fvar z #[.fvar x, .fvar y])))} {names (← run (FindUsed.visitLetValue (.const `f [] #[.fvar x, .fvar z])))} {names (← run (FindUsed.visitLetValue (.const `f [] #[.fvar x])))}"
    IO.println s!"visit: {names (← run (FindUsed.visit (.let (letZ (.const ``Nat.succ [] #[.fvar y])) (.return z))))}"
    IO.println s!"collectUsedParams: {names (← FindUsed.collectUsedParams decl)}"
    let code : Code .pure := .let (letZ (.const `f [] #[.fvar x, .fvar y])) (.return z)
    let rctx : ReduceArity.Context := { declName := `f, auxDeclName := `f._redArg, paramMask := #[true, false], allUnused := false }
    for c in [rctx, { rctx with allUnused := true, paramMask := #[false, false] }] do
      match ← (ReduceArity.reduce code).run c with
      | .let d _ =>
        IO.println s!"reduce: {match d.value with | .const n _ args => s!"{n} {args.size}" | _ => "other"}"
      | _ => IO.println "reduce: other"
