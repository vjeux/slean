/-! spec 001 FR1: the unused variables linter against Lean, now that slean's port remembers each
syntax node's and each info node's range for the whole run instead of recomputing them for every
declaration it checks. Unused `let`s and `have`s nested in one body, binders introduced by a
user macro (whose expansion the linter inspects), pattern variables, `fun` binders, `do`
bindings, and variables used only in a later declaration or in a tactic proof. -/

set_option linter.unusedVariables true

def nested : Nat :=
  let a1 := 1
  let a2 := 2
  let a3 := a1 + 1
  let a4 := 4
  have h1 : a1 = a1 := rfl
  have h2 : a3 = a3 := rfl
  let a5 := a3 + a1
  have h3 : a5 = a5 := rfl
  a5

macro "mylet " x:ident " := " v:term "; " b:term : term => `(let $x := $v; $b)

def viaMacro : Nat :=
  mylet y := 3; mylet z := 4; z + 1

def patterns : Option (Nat × Nat) → Nat
  | some (a, b) => a
  | none => 0

def funs : Nat → Nat → Nat := fun x y => x

def doBlock : IO Nat := do
  let p ← pure 1
  let q ← pure 2
  let r := 3
  return q

theorem tacticUse (n m : Nat) (h : n = m) (h' : m = n) : n = m := by
  have k : m = m := rfl
  exact h

example (a b : Nat) : Nat :=
  let c := a
  let d := b
  have e : c = c := rfl
  d
