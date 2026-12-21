/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR1): declarations stock Lean refuses. The file
exits 1; both sides must refuse each declaration at the same place (kernel rejections compared by
position and verdict, every other message exactly), and accept the ones between them.
-/

/-! Safety. -/

unsafe def unsafeNat : Nat := 5
theorem uses_unsafe : unsafeNat = 5 := rfl
def safe_uses_unsafe : Nat := unsafeNat
unsafe theorem unsafe_thm : unsafeNat = 5 := rfl
partial def part (n : Nat) : Nat := part (n + 1)
theorem uses_partial : part 0 = part 0 := rfl
theorem partial_unfolds : part 0 = 0 := rfl
partial def noInhabitant (n : Nat) : Fin 0 := noInhabitant n
partial theorem partial_thm : False := partial_thm
opaque noInstance : Fin 0
opaque opaqueFive : Nat := 5
theorem opaque_unfolds : opaqueFive = 5 := rfl

/-! Types. -/

axiom notAType : 5
def wrongValue : Nat := "five"
def wrongLambda : Nat → Bool := fun n => n + 1
theorem notAProp : Nat := 5
example : (0 : Nat) = 1 := rfl
example : False := by decide
theorem kernelRefuses : 2 + 2 = 5 := by decide +kernel
example : (2 ^ 64 : Nat) = 0 := by native_decide

/-! Inductive types. -/

inductive NonPositive where
  | mk : (NonPositive → Nat) → NonPositive
inductive NonPositiveNested : Type where
  | mk : List (NonPositiveNested → Nat) → NonPositiveNested
structure TooBig : Type where
  α : Type
inductive Even : Nat → Prop where
  | zero : Even 0
  | step : (Even n → False) → Even (n + 1)
inductive NotTheParameter (α : Type) : Type where
  | mk : NotTheParameter Nat → NotTheParameter α
inductive ShadowedType (α : Type) : Type where
  | mk (α : Nat) : ShadowedType α
inductive TooSmall : Type where
  | mk : Type → TooSmall
inductive WrongResult : Nat → Type where
  | mk : Nat
structure BadField (α : Type) where
  x : β

/-! Universes. -/

def universeMismatch.{u, v} (α : Type u) : Type v := α
example (α : Sort u) : Type u := α
def noLevel : List.{0} := []

/-! Termination. -/

def loops (n : Nat) : Nat := loops (n + 1)
theorem loops_thm (p : Prop) : p := loops_thm p
def hiddenLoop (n : Nat) : Nat := if n = 0 then 0 else hiddenLoop (n / 1)

/-! The declarations between these are fine. -/

theorem fine : 2 + 2 = 4 := rfl
#print axioms fine
#check @part
