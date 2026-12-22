/-! spec 027 FR28: a literal's instance left pending under a closing binder is abstracted with
the binder (`?inst := ?n x`, `elimMVarDeps`), and Lean's next `synthesizeSyntheticMVars` (here at
the end of `fun y => y + 1`'s operator tree, or at the `let`'s body) still synthesizes it: an
instance for its type, unified with `?n x`. The native elaborator took an assigned literal
instance as synthesized and left `?n x` in the term. -/

class Q (f g : Nat → Nat) where
  ok : True

instance (f g : Nat → Nat) : Q f g := ⟨trivial⟩

set_option pp.explicit true
set_option pp.funBinderTypes true
#synth Q (fun (x : Nat) => x + 1) (fun (y : Nat) => y + 1)

def P (f : Nat → Nat) (x₀ : Nat) : Prop := f x₀ = f x₀

theorem convolution_like (f : Nat → Nat) (x₀ : Nat) :
    let L' : Nat → Nat := fun n => f n + 1
    P (fun t => L' (x₀ + t)) x₀ := by
  intro L'
  exact rfl

#print convolution_like
