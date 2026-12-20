/-! spec 027 FR28: a native `∀` (or `fun`) closes its binders as `mkForallFVars` does, keeping the
body's assigned universe metavariables (`elimMVarDeps` instantiates expression metavariables only).
Meta's `inferType` then normalizes the definition's universe with them still metavariables, which
`Level.normalize` orders by number, after `V`'s own (Mathlib's `WideSubquiver`): each type below is
`Sort (max u_2 (u_1 + 1))`, not `Sort (max (u_1 + 1) u_2)`. -/
universe v
set_option pp.universes true
def WSc (V) (f : V → V → Type v) := ∀ a b : V, Option (f a b)
#check @WSc
def WSd (V) (f : V → Type v) := ∀ a : V, List (f a)
#check @WSd
def WSe (V) (f : V → Type v) := (a : V) → Option (f a) → Prop
#check @WSe
