import Lean

/-!
spec 002 FR16: ExtractClosed's ExtractM functions and isIrrelevantArg called from Lean, with
`let` declarations in the local context. extractFVar pushes a declaration before its
dependencies, without a visited set (a shared dependency appears twice); extractLetValue walks a
value's arguments; extractArg appends to a non-empty array and skips erased arguments.
-/

open Lean Compiler LCNF ExtractClosed

def nat : Expr := .const ``Nat []
def names (ds : Array (CodeDecl .pure)) : Array Name :=
  ds.map fun | .let d => d.binderName | _ => `other

#eval show CoreM Unit from do
  let r ← (do
    let a ← mkLetDecl `a nat (.const ``Nat.zero [] #[] : LetValue .pure)
    let b ← mkLetDecl `b nat (.const ``Nat.succ [] #[.fvar a.fvarId] : LetValue .pure)
    let c ← mkLetDecl `c nat (.fvar b.fvarId #[.fvar a.fvarId] : LetValue .pure)
    let ((), s₁) ← StateRefT'.run (extractFVar c.fvarId) #[]
    let ((), s₂) ← StateRefT'.run (extractLetValue (.const ``Nat.add [] #[.fvar a.fvarId, .fvar b.fvarId, .erased])) #[]
    let ((), s₃) ← StateRefT'.run (extractArg (.fvar b.fvarId)) #[.let a]
    let ((), s₄) ← StateRefT'.run (extractArg .erased) #[]
    return (names s₁, names s₂, names s₃, s₄.size) : CompilerM _).run
  IO.println s!"extract: {r.1} {r.2.1} {r.2.2.1} {r.2.2.2}"
  IO.println s!"isIrrelevantArg: {isIrrelevantArg (.erased : Arg .pure)} {isIrrelevantArg (.type nat : Arg .pure)} {isIrrelevantArg (.fvar ⟨`x⟩ : Arg .pure)}"
