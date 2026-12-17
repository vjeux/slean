/-! spec 020 FR10: native type class resolution makes a goal's out-param metavariables depend on
the goal's binders, as Lean's `preprocessOutParam` does (the metavariable made inside the
telescope, `mkForallFVars` then replacing it with `?n xs`). Under a `∀ n` goal the arguments of
`Lim.instMul` are `?m n`, so `isDefEqArgs` postpones the instance argument and `trySynthPending`
synthesizes it before unifying it with the goal's: the nested query's out-params are assigned terms
mentioning its binders `i j`, and the answer carries the synthesized instance, not the goal's
`(fun k => …) i`. -/

class FunLike' (F : Type) (α : outParam Type) (β : outParam Type) where
  coe : F → α → β

structure Hom (α β : Type) where
  toFun : α → β

instance Hom.instFunLike (α β : Type) : FunLike' (Hom α β) α β := ⟨Hom.toFun⟩

structure Lim (G : Nat → Type) [∀ i j, FunLike' (Hom (G i) (G j)) (G i) (G j)] where
  x : Nat

instance Lim.instMul (G : Nat → Type) [∀ i j, FunLike' (Hom (G i) (G j)) (G i) (G j)] :
    Mul (Lim G) := ⟨fun a _ => a⟩

section
variable (G : Nat → Nat → Type)
set_option pp.funBinderTypes true
set_option pp.beta false
set_option pp.explicit true
#synth ∀ n : Nat, Mul (@Lim (G n) (fun i j => (fun (k : Nat) => Hom.instFunLike (G n k) (G n j)) i))
end
