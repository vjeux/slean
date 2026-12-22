/-! spec 023 FR83: the same type class query in one declaration after another while its universes or terms are
not known yet: each header's default value is elaborated while `α : Type ?u`, so its query has a universe
metavariable; `g` asks the same query over a type of another universe, `h` a query the same up to a
variable's type, `k` one stuck on `?β` before `?β` is known. The answers are Lean's. -/

universe u v

class C (α : Type u) where
  name : String

instance : C Nat := ⟨"Nat"⟩
instance : C Int := ⟨"Int"⟩
instance {α : Type u} [C α] : C (List α) := ⟨"List " ++ C.name α⟩
instance : C (ULift.{v} Nat) := ⟨"ULift Nat"⟩

def f1 {α : Type _} [C α] (s : String := C.name (List α)) : String := s
def f2 {α : Type _} [C α] (s : String := C.name (List α)) : String := s
def g {α : Type _} [C α] (s : String := C.name (List (List α))) : String := s
def h {α : Type _} [C (List α)] (s : String := C.name (List α)) : String := s

#eval f1 (α := Nat)
#eval f2 (α := Int)
#eval g (α := ULift.{3} Nat)
#eval h (α := Int)

def k (n : Nat) : String :=
  let x := (fun (β : Type) [C β] (_ : β) => C.name β) _ n
  let y := (fun (β : Type) [C β] (_ : β) => C.name β) _ (n : Int)
  x ++ " " ++ y

#eval k 3

/-! A query stuck on a metavariable of type `Prop` (`Decidable ?p` meets `instDecidableTrue`
before `?p` is known) and then, once `?p := a`, the same query on the local `a : Prop`, which has
no metavariable (`Init.Classical`'s `not_not`): it finds the low-priority instance, as in Lean. -/

noncomputable instance (priority := low) propDecidableT (a : Prop) : Decidable a :=
  Classical.propDecidable a

theorem not_notT : ¬¬a ↔ a := Decidable.not_not
