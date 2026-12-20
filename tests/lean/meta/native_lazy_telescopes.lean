/-! spec 027 FR20: the native engine's telescopes instantiate each binder's type with the
variables of the binders before it, as Meta's `forallTelescopeReducing` does
(`instantiateRevRange`), and the body only where it is reduced or returned: `inferType` of a
projection of a late field of a structure whose fields depend on earlier ones, `getFunInfo` of
functions of many dependent binders (`simp`'s congruence), and `forallBoundedTelescope` through a
reducible definition give Lean's answers. -/

structure Big (α : Type) where
  a : α
  b : α → α
  c : b a = b a
  d : Fin 3
  e : d = d
  f : List α
  g : f.length = f.length
  h : α

def bigVal : Big Nat := ⟨0, id, rfl, 1, rfl, [], rfl, 7⟩

#eval bigVal.h
example (x : Big Nat) : x.g = rfl := rfl
example (x : Big Nat) : x.h = x.h := by simp
set_option pp.funBinderTypes true in
#check fun (x : Big Nat) => And.intro x.g (And.intro x.e x.c)

abbrev Fn (n : Nat) : Type 1 := (α : Type) → α → (β : Type) → β → Fin n → α

def mk (n : Nat) : Fn n := fun _ a _ _ _ => a

example : mk 3 Nat 1 Bool true 0 = 1 := rfl
example (k : Nat) (h : k = 1) : mk 3 Nat k Bool true 0 = 1 := by simp [mk, h]
#check @mk 3
