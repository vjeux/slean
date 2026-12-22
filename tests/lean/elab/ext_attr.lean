/-!
spec 002 FR24: the `@[ext]` attribute's startup and its `add`/`erase` (Lean.Elab.Tactic.Ext), with
`realizeExtTheorem` and `realizeExtIffTheorem` proving the generated theorems by their tactic
scripts.
-/

structure Pt (α : Type) where
  x : α
  y : α

attribute [ext] Pt
#check @Pt.ext
#check @Pt.ext_iff

@[ext] structure Wrap (n : Nat) where
  val : Fin n
  ok : val.val < n

#check @Wrap.ext
#check @Wrap.ext_iff

@[ext (iff := false)] structure NoIff where
  a : Nat
  b : Bool

#check @NoIff.ext
/-- error: Unknown constant `NoIff.ext_iff` -/
#guard_msgs in #check @NoIff.ext_iff

def F := Nat → Nat
@[ext] theorem F.ext' (f g : F) (h : ∀ x, f x = g x) : f = g := funext h
#check @F.ext'_iff

example (p q : Pt Nat) (h1 : p.x = q.x) (h2 : p.y = q.y) : p = q := by ext <;> assumption

/-- error: `[ext]` attribute only applies to structures and to theorems proving `x = y` where `x` and `y` are variables, but this theorem proves
  1 = 1 -/
#guard_msgs in @[ext] theorem bad : 1 = 1 := rfl

theorem notFlat (f g : F) (h : ∀ x, f x = g x) : f = g := funext h
/-- error: Unexpected `flat` configuration on `[ext]` theorem -/
#guard_msgs in attribute [ext (flat := false)] notFlat

attribute [-ext] F.ext'
/-- error: Cannot erase `[ext]` attribute from `F.ext'`: It does not have this attribute -/
#guard_msgs in attribute [-ext] F.ext'
