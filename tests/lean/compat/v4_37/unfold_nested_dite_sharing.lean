import Lean

/-!
spec 036 FR5 (bug-log row 109): `reduceMatcher?` at reducible transparency asks `inferType` of a
matcher's value after `unfoldNestedDIte`. `Meta.Cache.inferType` is a `BudgetedCache`: its candidate
check (`Expr.equalBudgeted`, budget 64) finishes or not depending on how much of the two terms is
pointer-shared. `unfoldNestedDIte` is `Core.transform`, whose structural-equality cache decides which nodes
come back shared, so slean's must share exactly as Lean's does.

The matcher's value is given once with every repeated subterm shared and once with none: as the elaborator
made it, slean's shares more than stock's (spec 001 DEC-8).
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

/-- `e` with its constants shared and nothing else. -/
unsafe def unshare (e : Expr) : Expr :=
  match e with
  | .app f a => .app (unshare f) (unshare a)
  | .lam n t b i => .lam n (unshare t) (unshare b) i
  | .forallE n t b i => .forallE n (unshare t) (unshare b) i
  | .letE n t v b d => .letE n (unshare t) (unshare v) (unshare b) d
  | .mdata d b => .mdata d (unshare b)
  | .proj s i b => .proj s i (unshare b)
  | e => e

/-- The sharing of `unfoldNestedDIte`'s result on the value `copy` makes of `f.match_1`'s: its distinct nodes, how many of them are nodes of
its input, and the smallest budget that settles `equalBudgeted` against a second unfolding of a
fresh instantiation (what `inferType`'s cache check compares). -/
unsafe def sharing (copy : Expr → Expr) : MetaM String := do
  let unfold ← IO.ofExcept <| (← getEnv).evalConst (Expr → CoreM Expr) (← getOptions)
    (Name.mkNum `_private.Lean.Meta.WHNF 0 ++ `Lean.Meta.unfoldNestedDIte)
  let ci ← getConstInfo `f.match_1
  let copy := fun e => copy (ShareCommon.shareCommon' e)
  let v0 := copy (← instantiateValueLevelParams ci [Level.one])
  let v1 ← unfold v0
  let s0 := collect v0 {}
  let s1 := collect v1 {}
  let common := s1.fold (fun n p => if s0.contains p then n + 1 else n) 0
  -- A second instantiation (the one-entry cache replaced first), unfolded again.
  let _ ← instantiateValueLevelParams ci [Level.zero]
  let w0 := copy (← instantiateValueLevelParams ci [Level.one])
  let w1 ← unfold w0
  let mut settled := 0
  for b in [1:400] do
    if (← (Expr.equalBudgeted v1 w1 b.toUSize : BaseIO LBool)) != .undef then
      settled := b
      break
  return s!"input {s0.size}, distinct {s1.size}, kept from the input {common}, settled at budget {settled}"

#eval! show MetaM String from sharing id
#eval! show MetaM String from sharing unshare
