/-!
spec 036 FR5 (Layer 2): `LocalDeclKind.ofBinderName` on Lean v4.35 must treat hygienic
`inst✝` binders as `.default`, not `.implDetail` (only root `"__"` prefix is implDetail).
-/

section
variable {α : Type} [LE α] [DecidableRel (α := α) (· ≤ ·)]

def minOf (a b : α) : α :=
  if a ≤ b then a else b
end

/-- info: 3 -/
#guard_msgs in
#eval minOf 3 9
