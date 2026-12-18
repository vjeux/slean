import Lean

/-!
spec 036 FR5 (bug-log row 109): `reduceMatcher?` at reducible transparency asks `inferType` of a
matcher's value after `unfoldNestedDIte`. `Meta.Cache.inferType` is a `BudgetedCache`: its candidate
check (`Expr.equalBudgeted`, budget 64) finishes or not depending on how much of the two terms is
pointer-shared, and each miss mints fresh names. `unfoldNestedDIte` is `Core.transform`, whose
structural-equality cache decides which nodes come back shared, so slean's must share exactly as
Lean's does. Otherwise the cache hits where Lean's misses, a well-founded definition with a literal
pattern takes fewer fresh names (36 fewer here), and the compiler orders join-point parameters
differently (Mathlib.Tactic.Linter.Whitespace's .olean).
-/

open Lean Meta Elab Command

def f : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, 5 => f (n/2) 6
  | n+1, _ => f (n/2) 7
termination_by n => n
decreasing_by all_goals sorry

unsafe def collect (e : Expr) (acc : Std.HashSet USize) : Std.HashSet USize :=
  let p := ptrAddrUnsafe e
  if acc.contains p then acc else
  let acc := acc.insert p
  match e with
  | .app f a => collect a (collect f acc)
  | .lam _ t b _ | .forallE _ t b _ => collect b (collect t acc)
  | .letE _ t v b _ => collect b (collect v (collect t acc))
  | .mdata _ b | .proj _ _ b => collect b acc
  | _ => acc

/-- The sharing of `unfoldNestedDIte`'s result: its distinct nodes, how many of them are nodes of
its input, and the smallest budget that settles `equalBudgeted` against a second unfolding of a
fresh instantiation (what `inferType`'s cache check compares). -/
unsafe def sharing : MetaM String := do
  let unfold ← IO.ofExcept <| (← getEnv).evalConst (Expr → CoreM Expr) (← getOptions)
    (Name.mkNum `_private.Lean.Meta.WHNF 0 ++ `Lean.Meta.unfoldNestedDIte)
  let ci ← getConstInfo `f.match_1
  let v0 ← instantiateValueLevelParams ci [Level.one]
  let v1 ← unfold v0
  let s0 := collect v0 {}
  let s1 := collect v1 {}
  let common := s1.fold (fun n p => if s0.contains p then n + 1 else n) 0
  -- A second instantiation (the one-entry cache replaced first), unfolded again.
  let _ ← instantiateValueLevelParams ci [Level.zero]
  let w0 ← instantiateValueLevelParams ci [Level.one]
  let w1 ← unfold w0
  let mut settled := 0
  for b in [1:400] do
    if (← (Expr.equalBudgeted v1 w1 b.toUSize : BaseIO LBool)) != .undef then
      settled := b
      break
  return s!"distinct {s1.size}, kept from the input {common}, settled at budget {settled}"

#eval! show MetaM String from sharing

/-! The fresh names a well-founded definition with a literal pattern takes. -/

run_cmd do
  let a ← liftCoreM do return (← getNGen).idx
  elabCommand (← `(def g : Nat → Nat → Nat
      | 0, _ => 0
      | n+1, 5 => g (n/2) 6
      | n+1, _ => g (n/2) 7
    termination_by n => n
    decreasing_by all_goals sorry))
  let b ← liftCoreM do return (← getNGen).idx
  logInfo m!"fresh names: {b - a}"
