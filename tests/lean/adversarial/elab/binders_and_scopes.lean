/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): sections, variables, universes and
auto-bound names. Which `variable`s a declaration takes, in which order and binder, is part of its
type: used in the statement, only in the body, only in a proof, through an instance, by `include`,
after `omit`, renamed binders, shadowed ones, dependent ones, inside `mutual` and `where`; which
universe names are bound, in which order; which free names are taken for new variables.
-/

/-! What a declaration takes of its section. -/

section
variable (n m : Nat) {α : Type} [Inhabited α] (h : n = m) (xs : List α)
def takesNone : Nat := 0
def takesN : Nat := n
def takesInst : α := default
theorem statementOnly : n = n := by
  have : m = m := rfl
  rfl
theorem proofUses : n = m := by exact h
theorem viaInclude : n = n := rfl
include h in
theorem included : n = n := by have := h; rfl
omit [Inhabited α] in
theorem omitted (x : α) : x = x := rfl
theorem notOmitted (x : α) : x = x := rfl
def takesList := xs.length + n
instance takesInInstance : Inhabited (List α × Nat) := ⟨(xs, n)⟩
example : n = m := h
#check @takesNone
#check @takesN
#check @takesInst
#check @statementOnly
#check @viaInclude
#check @included
#check @omitted
#check @notOmitted
#check @takesList
#check @takesInInstance
variable {n} in
theorem reBound : n = n := rfl
#check @reBound
variable (α) in
def explicitType : List α := []
#check @explicitType
variable {n m}
theorem afterChange (h' : n = m) : m = n := h'.symm
#check @afterChange
variable (n) (m)
theorem changedBack (h' : n = m) : m = n := h'.symm
#check @changedBack
end

section
variable (x : Nat) (p : x = x) (x : String)
def shadowed := x
def shadowedProof := p
#check @shadowed
#check @shadowedProof
end

section
variable (f : Nat → Nat) (g : (n : Nat) → Fin (f n + 1))
def dependentOne := g 0
def dependentTwo (n : Nat) (h : f n = 0) := g n
#check @dependentOne
#check @dependentTwo
mutual
def even' : Nat → Bool | 0 => true | n + 1 => odd' n
def odd' : Nat → Bool | 0 => f 0 == 1 | n + 1 => even' n
end
#check @even'
#check @odd'
def withWhere (n : Nat) : Nat := go n where
  go : Nat → Nat | 0 => f 0 | n + 1 => go n
#check @withWhere
#check @withWhere.go
def withLetRec (n : Nat) : Nat :=
  let rec loop | 0 => f n | k + 1 => loop k
  loop n
#check @withLetRec.loop
inductive Tk (α : Type) | mk (a : α) (h : f 0 = 1)
#check @Tk
#check @Tk.mk
structure Sk where (v : Fin (f 0 + 1))
#check @Sk
#check @Sk.v
class Ck (α : Type) where (c : α → Fin (f 1 + 1))
#check @Ck
#check @Ck.c
end

/-! Universes. -/

universe u v w
def oneU (α : Type u) := α
def twoU (α : Type v) (β : Type u) := α × β
def ownU.{a, b} (α : Type b) (β : Type a) := α × β
def autoU (α : Type q) (β : Type p) := α × β
def sortStar (α : Sort _) (β : Type _) := PProd α β
def maxU (α : Type (max u v)) (β : Type (v + 1)) := α × β
def usedInBody (n : Nat) : Nat := let _ : Type w := PUnit; n
#check @oneU
#check @twoU
#check @ownU
#check @autoU
#check @sortStar
#check @maxU
#check @usedInBody
#print twoU
section
universe z
variable (γ : Type z)
def fromVariable := γ
#check @fromVariable
end
def zAfter (α : Type z) := α
#check @zAfter
def badLevel (α : Type (z + 1 + undefinedLevel)) := α
def numberedU (α : Type 1) (β : Type (1 + 1)) (γ : Type (2 + u)) := α × β × γ
#check @numberedU

/-! Names bound automatically. -/

def autoType (x : β) : β := x
def autoGreek (x : γ₁) (y : γ₁ → δ) : δ := y x
def autoProp (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩
def autoNat (v : Fin n) (w : Fin (n + 1)) : n = n := rfl
def autoFunction (h : ∀ x, P x) (a : Nat) : P a := h a
def notAuto (x : Undefined) := x
def notAutoLong (x : abc) := x
#check @autoType
#check @autoGreek
#check @autoProp
#check @autoNat
#check @autoFunction
inductive AutoVec : Type → Nat → Type | nil : AutoVec α 0 | cons : α → AutoVec α n → AutoVec α (n + 1)
#check @AutoVec.cons
section
set_option autoImplicit false
def noAuto (x : β) := x
set_option autoImplicit true
set_option relaxedAutoImplicit true
def relaxed (x : anything) := x
#check @relaxed
end
namespace N
def n := 5
def takesConstant (v : Fin n) := v
#check @takesConstant
end N
def twoPlaces (x : α) (y : List α) (h : α = β) : β := h ▸ x
#check @twoPlaces
theorem autoInst [Add α] (a b : α) (h : a + b = b + a) : b + a = a + b := h.symm
#check @autoInst

/-! Binders: kinds, defaults, `optParam`s, `autoParam`s, strict implicits, and binding by pattern. -/

def kinds (a : Nat) {b : Nat} ⦃c : Nat⦄ [d : Inhabited Nat] (e : Nat := a + b) (f : e = e := by rfl) := a + b + c + d.default + e
#check @kinds
#check kinds
#check kinds 1
#check kinds (b := 2) 1
#eval kinds (b := 2) (c := 3) 1
#eval @kinds 1 2 3 ⟨4⟩ 5 rfl
#eval kinds (e := 7) (b := 1) (c := 1) 1
#check fun ⦃x : Nat⦄ (h : x = x) => h
#check fun (x, y) (z : Nat × Nat) => x + y + z.1
#check fun | (0, y) => y | (x + 1, y) => x + y
#check fun x : Nat => fun x => x + 1
#check (fun {x : Nat} => x : {x : Nat} → Nat)
example : (∀ ⦃a b : Nat⦄, a = b → b = a) := fun _ _ h => h.symm
example : ∀ {a : Nat}, a = a := rfl
example : ∀ {a : Nat}, a = a := by intro a; rfl
example : ∀ {a : Nat}, a = a := @fun a => rfl
def implicitLambda : {α : Type} → [Inhabited α] → List α → α := fun xs => xs.headD default
#print implicitLambda
#check @(implicitLambda)
#check (· + 1)
#check (· + ·)
#check (fun x => · + x : Nat → Nat → Nat)
#check ((· , ·) : Nat → Nat → Nat × Nat)
#check ([·, (· + 1)] : Nat → List Nat)
#check ((·) : Nat → Nat)
#check (f · 2) where f (a b : Nat) := a + b
