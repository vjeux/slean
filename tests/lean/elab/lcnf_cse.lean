import Lean

/-!
spec 002 FR16: CSE's Code.cse and hasNeverExtract called from Lean. A repeated pure `let` value
is replaced by the first variable; with `shouldElimFunDecls` two identical local functions
become one, and without it both stay. hasNeverExtract is true for a `@[never_extract]` constant
only.
-/

open Lean Compiler LCNF

def x : FVarId := ⟨`x⟩
def y : FVarId := ⟨`y⟩
def f₁ : FVarId := ⟨`f₁⟩
def f₂ : FVarId := ⟨`f₂⟩
def ty : Expr := .const ``Nat []
def ld (v : FVarId) (val : LetValue .pure) : LetDecl .pure := { fvarId := v, binderName := v.name, type := ty, value := val }
def fd (v : FVarId) (body : Code .pure) : FunDecl .pure := ⟨v, v.name, #[], ty, body⟩
partial def shape : Code .pure → String
  | .let d k => s!"let {d.fvarId.name}; {shape k}"
  | .fun d k _ => s!"fun {d.fvarId.name}; {shape k}"
  | .return f => s!"return {f.name}"
  | _ => "other"

#eval show CoreM Unit from do
  let g : LetValue .pure := .const `g [] #[]
  let c : Code .pure := .let (ld x g) (.let (ld y g) (.return y))
  IO.println s!"cse lets: {shape (← (c.cse false).run)}"
  let body : Code .pure := .let (ld x g) (.return x)
  let c : Code .pure := .fun (fd f₁ body) (.fun (fd f₂ body) (.return f₂))
  IO.println s!"cse funs (elim): {shape (← (c.cse true).run)}"
  IO.println s!"cse funs (keep): {shape (← (c.cse false).run)}"
  let n₁ ← (CSE.hasNeverExtract (.const ``panicCore [] #[])).run
  let n₂ ← (CSE.hasNeverExtract (.const ``Nat.add [] #[])).run
  let n₃ ← (CSE.hasNeverExtract (.erased : LetValue .pure)).run
  IO.println s!"hasNeverExtract: {n₁} {n₂} {n₃}"
