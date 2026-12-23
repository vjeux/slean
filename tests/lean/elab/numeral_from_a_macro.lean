/-! spec 023 FR114: a numeral that a macro makes inside an operator's tree (`eval_prio high` is 10000) keeps the macro's
place in the source: a missing `OfNat` instance is reported there, not at the operator around it. -/

structure T where
  n : Nat
instance : Add T := ⟨fun a b => ⟨a.n + b.n⟩⟩

macro "ten" : term => `(10)

def f1 : T := eval_prio high + 3000
def f2 (x : T) : T := x + eval_prio high
def f3 (x : T) : T := x + (eval_prio high + ten)
def f4 (x : T) : T := x + ten
def f5 (x : T) : T := x + (ten)
def f6 (x : T) (p : T → Prop) (h : p (x + eval_prio high)) : True := trivial
example (α : Type) [Add α] (x : α) : α := x + eval_prio high
example (x : T) : x = x + eval_prio high ∨ True := .inr trivial
example (x : T) : x + eval_prio high ≠ x := by simp
