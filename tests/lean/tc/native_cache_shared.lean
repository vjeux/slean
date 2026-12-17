/-! spec 020 FR10: native type class resolution keeps its queries' answers for the next questions
while the environment's tracked generation and declaration log stay (Lean's `validEnvDeps` fast
path), in one cache with the answers of the questions asked from outside, as Lean's
`synthInstance?` keeps every query's answer in one cache: the second `inferInstance`'s nested
`trySynthPending` query, equal up to binder names to the first one's, finds the first one's
answer, whose binders are `i j`. -/

class FunLike' (F : Type) (α : outParam Type) (β : outParam Type) where
  coe : F → α → β

structure Hom (α β : Type) where
  toFun : α → β

instance Hom.instFunLike (α β : Type) : FunLike' (Hom α β) α β := ⟨Hom.toFun⟩

structure Lim (G : Nat → Type) [∀ i j, FunLike' (Hom (G i) (G j)) (G i) (G j)] where
  x : Nat

instance Lim.instMul (G : Nat → Type) [∀ i j, FunLike' (Hom (G i) (G j)) (G i) (G j)] :
    Mul (Lim G) := ⟨fun a _ => a⟩

instance Lim.instAdd (G : Nat → Type) [∀ a b, FunLike' (Hom (G a) (G b)) (G a) (G b)] :
    Add (Lim G) := ⟨fun a _ => a⟩

set_option pp.funBinderTypes true
set_option pp.explicit true
def test (G : Nat → Nat → Type) :
    (∀ n : Nat, Mul (@Lim (G n) (fun i j => (fun (k : Nat) => Hom.instFunLike (G n k) (G n j)) i))) ×
    (∀ n : Nat, Add (@Lim (G n) (fun i j => (fun (k : Nat) => Hom.instFunLike (G n k) (G n j)) i))) :=
  (inferInstance, inferInstance)
#print test
