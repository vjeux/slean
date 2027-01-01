import Lean
open Lean

/-! spec 014 FR78: numbers that Lean itself never makes so, which a module of official Lean's can have: `unsafe` code casts an `Int`, and an `Int` is an object from
2^31 on, where Lean has every natural number below 2^63 as a scalar. To Lean no scalar is equal to an object. -/

unsafe def asObjectImpl (n : Int) : Nat := unsafeCast n
/-- `n`, from 2^31 on, as an object. -/
@[implemented_by asObjectImpl] opaque asObject (n : Int) : Nat

/-- Two names each, the same but for the form of their number. -/
def names : List (Name × Name) :=
  let two (f : Nat → Name) (n : Nat) := (f n, f (asObject n))
  [two (.num `x) (2 ^ 31 + 5), two (.num `x) (2 ^ 63 - 1), two (fun n => .str (.num `x n) "y") (2 ^ 40), two (fun n => .num (.num .anonymous n) 7) (2 ^ 31)]

/-- A name whose number is an object for Lean, too. -/
def usual : Name := .num `x (2 ^ 63 + 5)

def prop (name : Name) (levels : List Name) (value : Expr) : Declaration :=
  .defnDecl { name, levelParams := levels, type := mkSort 0, value, hints := .abbrev, safety := .safe }

def thm (name : Name) (type value : Expr) : Declaration :=
  .thmDecl { name, levelParams := [], type, value }

/-- `α` has room in `β`; and each `Type u` has some `Type v` with room for it. -/
def Fits (α : Type u) (β : Type v) : Prop := ∃ f : α → β, ∃ g : β → α, ∀ a, g (f a) = a
def AllFit.{u, v} : Prop := ∀ α : Type u, ∃ β : Type v, Fits α β
theorem allFit.{u} : AllFit.{u, u} := fun α => ⟨α, id, id, fun _ => rfl⟩

theorem cantor {S : Type} (i : (S → Prop) → S) (h : ∀ a b, i a = i b → a = b) : False := by
  have no : ¬ (fun s => ∃ A, i A = s ∧ ¬ A s) (i fun s => ∃ A, i A = s ∧ ¬ A s) := by
    intro ⟨A, hA, hn⟩
    have := h _ _ hA
    subst this
    exact hn ⟨_, rfl, hn⟩
  exact no ⟨_, rfl, no⟩

/-- No type in `Type` has room for all of them. -/
theorem notAllFit : ¬ AllFit.{1, 0} := by
  intro h
  obtain ⟨β, f, g, hg⟩ := h Type
  let S := Σ b : β, g b
  have hT : g (f (S → Prop)) = (S → Prop) := hg _
  refine cantor (S := S) (fun t => ⟨f (S → Prop), cast hT.symm t⟩) ?_
  intro a b e
  have : cast hT.symm a = cast hT.symm b := by injection e
  simpa using congrArg (cast hT) this
