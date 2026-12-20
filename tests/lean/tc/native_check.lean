/-! spec 023 FR85: a type class answer that still has universe metavariables is checked natively
(`applyAbstractResult?`'s `check`, which propagates the universe constraints the answer implies):
a coercion in a theorem's header, elaborated while `α : Type ?u`, resolves to an answer holding
`?u`, and the declarations' universe levels are Lean's. -/

universe u v

structure Bag (α : Type u) where
  items : List α

def Bag.toList {α : Type u} (b : Bag α) : List α := b.items

instance {α : Type u} : Coe (Bag α) (List α) := ⟨Bag.toList⟩

structure Pair (α : Type u) (β : Type v) where
  fst : Bag α
  snd : List β

instance {α : Type u} {β : Type v} : CoeOut (Pair α β) (Bag α) := ⟨Pair.fst⟩

theorem bag_len {α : Type _} (b : Bag α) : (b : List α).length = b.items.length := rfl

theorem pair_len {α : Type _} {β : Type _} (p : Pair α β) :
    ((p : Bag α) : List α).length = p.fst.items.length := rfl

set_option pp.universes true in
#check @bag_len
set_option pp.universes true in
#check @pair_len
