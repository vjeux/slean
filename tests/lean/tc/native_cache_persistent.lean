/-! spec 023 FR83: native type class resolution reads and fills Meta's resolution cache for its
nested queries, as Lean's queries do: under the `SynthNorm` key (free variables by position),
whose entries the environment keeps for the declarations after. `test2`'s nested query, equal
to `test1`'s up to the variables and binder names, finds `test1`'s answer, whose binders are
`i j`. -/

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
def test1 (G : Nat → Nat → Type) :
    ∀ n : Nat, Mul (@Lim (G n) (fun i j => (fun (k : Nat) => Hom.instFunLike (G n k) (G n j)) i)) :=
  inferInstance

def test2 (H : Nat → Nat → Type) :
    ∀ n : Nat, Add (@Lim (H n) (fun i j => (fun (k : Nat) => Hom.instFunLike (H n k) (H n j)) i)) :=
  inferInstance
#print test2
