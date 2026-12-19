/-! spec 023 FR83: the native engine's `getFunInfo` entry for a constant whose levels are all
unassigned universe metavariables is kept for the constant with its own parameters (each
resolution instantiates its candidates' universes with fresh metavariables, and their unification
asks `getFunInfo` of the class at each); the answers are Lean's. -/

universe u v

class Pointed (α : Type u) where
  pt : α

class Mapped (α : Type u) (β : Type v) [Pointed α] [Pointed β] where
  map : α → β

instance : Pointed Nat := ⟨0⟩
instance {α : Type u} [Pointed α] : Pointed (List α) := ⟨[Pointed.pt]⟩
instance {α : Type u} {β : Type v} [Pointed α] [Pointed β] : Pointed (α × β) :=
  ⟨(Pointed.pt, Pointed.pt)⟩
instance {α : Type u} [Pointed α] : Mapped α (List α) := ⟨fun a => [a]⟩
instance {α : Type u} {β : Type v} [Pointed α] [Pointed β] [Mapped α β] :
    Mapped (List α) (List β) := ⟨fun l => l.map Mapped.map⟩

def go {α : Type u} {β : Type v} [Pointed α] [Pointed β] [Mapped α β] (a : α) : β :=
  Mapped.map a

#eval (go (3 : Nat) : List Nat)
#eval (go [1, 2] : List (List Nat))
#eval (Pointed.pt : List (Nat × List Nat))
example : (go (3 : Nat) : List Nat) = [3] := rfl
