import Lean
open Lean

/-! spec 014 FR119: beside each level and each term Lean keeps a word that says whether there's a parameter in it, a variable and so on, and its kernel goes by that. `unsafe` code can write
another one there, and a module of official Lean's keeps it. -/

inductive ALevel where
  | zero | succ (a : Level) (word : UInt64) | max (a b : Level) (word : UInt64) | imax (a b : Level) (word : UInt64) | param (n : Name) (word : UInt64)
inductive ATerm where
  | bvar (i : Nat) (word : UInt64) | fvar (n : Name) (word : UInt64) | mvar (n : Name) (word : UInt64) | sort (u : Level) (word : UInt64)
  | const (n : Name) (us : List Level) (word : UInt64) | app (f a : Expr) (word : UInt64)
unsafe def asLevelImpl (l : ALevel) : Level := unsafeCast l
@[implemented_by asLevelImpl] opaque asLevel (l : ALevel) : Level
unsafe def asTermImpl (e : ATerm) : Expr := unsafeCast e
@[implemented_by asTermImpl] opaque asTerm (e : ATerm) : Expr

/-- The word of `l`, but that it says that there's no parameter in it. -/
def noParam (l : Level) : UInt64 := (show UInt64 from l.data) &&& ~~~((1 : UInt64) <<< 33)
/-- The same of a term's. -/
def noLevelParam (e : Expr) : UInt64 := (show UInt64 from e.data) &&& ~~~((1 : UInt64) <<< 43)

def u : Level := .param `u
def allFit' (l : Level) : Expr := mkConst `AllFit [l, .zero]
def asItIs : Expr := .lam `x (mkSort 0) (.bvar 0) .default

/-- `AllFit.{u, 0}`, where some part of it says that there's no `u` in it. -/
def liars : List Expr :=
  [allFit' (asLevel (.param `u (noParam u))), allFit' (asLevel (.max u u (noParam (.max u u)))), asTerm (.const `AllFit [u, .zero] (noLevelParam (allFit' u))),
   asTerm (.app asItIs (allFit' u) (noLevelParam (mkApp asItIs (allFit' u))))]

def prop (name : Name) (value : Expr) : Declaration :=
  .defnDecl { name, levelParams := [`u], type := mkSort 0, value, hints := .abbrev, safety := .safe }

def thm (name : Name) (levelParams : List Name) (type value : Expr) : Declaration :=
  .thmDecl { name, levelParams, type, value }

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
