/-!
spec 023 FR37: maps keyed by `MVarId` (the metavariable context's assignments and instance-typed
metavariables) use the derived `Hashable MVarId` (`mixHash 0 name.hash`). The type class port once
read and wrote them with `Name.hash`: assignments made by compiled Lean code were missed and the
instance-typed marks it wrote were invisible to `isDefEq`, which flipped both outcomes below (the
scenario of Lean's tests/elab/9077.lean).
-/

class P (α : Type) where p : Nat
class Q (α : Type) extends P α where

structure H (α : Type) {p : P α} [p' : P α] (h : p = p') where
class N (β : Type) where
instance inst (α : Type) [q : Q α] : N (H α (p := q.toP) rfl) where

@[implicit_reducible]
def Copy (α : Type) := α

instance pCopy [P E] : P (Copy E) := (inferInstance : P E)

-- Unification assigns `?q : Q (Copy E) := iQ : Q E`: accepted without the check.
/-- info: inst (Copy E) -/
#guard_msgs in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
variable (E : Type) [iQ : Q E] in
#synth N (H (Copy E) rfl)

-- With the check, the instance-typed metavariable `?q` rejects it: no instance.
/--
error: failed to synthesize
  N (H (Copy E) ⋯)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true in
variable (E : Type) [iQ : Q E] in
#synth N (H (Copy E) rfl)

structure G (α : Type) (q : Q α) where
class M (β : Type) where
instance instG (α : Type) [q : Q α] : M (G α q) where

/-- info: instG (Copy E) -/
#guard_msgs in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
variable (E : Type) [iQ : Q E] in
#synth M (G (Copy E) iQ)

/--
error: failed to synthesize
  M (G (Copy E) iQ)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true in
variable (E : Type) [iQ : Q E] in
#synth M (G (Copy E) iQ)
