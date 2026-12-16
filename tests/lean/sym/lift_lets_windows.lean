import Lean

/-!
`Sym.liftLets` on terms whose traversal environments nest: a closed subterm with its own `let`s
inside a `let` chain (its environment starts empty while the chain's is live), binders under
`let`s (their bound occurrences of lifted `let`s substituted from deep in the environment),
merged declarations, and a long chain. slean keeps every environment as a window of one shared
stack.
-/

-- spec 001 FR1: slean's output is Lean v4.36.0's.

axiom S : Type
axiom P : S → Prop
axiom f : S → S → S
axiom c : S

open Lean Meta Sym

def chain (n : Nat) (body : Expr) : Expr := Id.run do
  let Sc : Expr := mkConst ``S
  let fc : Expr := mkConst ``f
  let cc : Expr := mkConst ``c
  let mut e := body
  for _ in [1:n] do
    e := .letE `x Sc (mkApp2 fc (.bvar 0) cc) e false
  return .letE `x Sc cc e false

def countTopLets : Expr → Nat
  | .letE _ _ _ b _ => countTopLets b + 1
  | _ => 0

def lift (e : Expr) : MetaM Expr :=
  SymM.run do
    let e ← shareCommon e
    Sym.liftLets e

run_meta do
  let Sc : Expr := mkConst ``S
  let fc : Expr := mkConst ``f
  let cc : Expr := mkConst ``c
  -- A closed subterm with `let`s (shared twice) under a chain whose body refers to the chain's
  -- innermost and outermost `let`s.
  let closed := chain 3 (.bvar 0)
  let body := mkApp2 fc (mkApp2 fc (.bvar 0) closed) (mkApp2 fc (.bvar 4) closed)
  let e := mkApp (mkConst ``P) (chain 5 body)
  logInfo m!"{← lift e}"
  -- Binders under `let`s: a lambda and a forall referring to `let`s at several depths.
  let lam := Expr.lam `y Sc (mkApp2 fc (.bvar 0) (mkApp2 fc (.bvar 1) (.bvar 3))) .default
  let pi := Expr.forallE `z Sc (mkApp (mkConst ``P) (mkApp2 fc (.bvar 2) (.bvar 0))) .default
  let body2 := mkApp2 (mkConst ``And) (mkApp (mkConst ``P) (mkApp2 fc (mkApp lam cc) (.bvar 1))) pi
  logInfo m!"{← lift (chain 4 body2)}"
  -- Merging: two identical chains side by side lift to one.
  let e3 := mkApp2 (mkConst ``And) (mkApp (mkConst ``P) (chain 3 (.bvar 0))) (mkApp (mkConst ``P) (chain 3 (.bvar 0)))
  logInfo m!"{← lift e3}"
  -- A long chain: every `let` lifted, in order.
  let n := 3000
  let e4 ← lift (mkApp (mkConst ``P) (chain n (.bvar 0)))
  logInfo m!"{countTopLets e4} top-level lets"
