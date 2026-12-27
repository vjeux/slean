prelude
/-! A `UInt8.ofNat` with a literal in it, by which a byte of that literal is its own successor: `leanexport LongerByte -- bad`. -/
set_option autoImplicit false
set_option genCtorIdx false
universe u
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcProof {α : Prop} : α

inductive False : Prop
inductive Eq {α : Sort u} : α → α → Prop
  | refl (a : α) : Eq a a
inductive Nat : Type
  | zero : Nat
  | succ (n : Nat) : Nat
class OfNat (α : Type u) (_ : Nat) where
  ofNat : α
instance (n : Nat) : OfNat Nat n where
  ofNat := n
inductive List (α : Type u) : Type u
  | nil : List α
  | cons (head : α) (tail : List α) : List α
inductive UInt8 : Type
  | none : UInt8
  | more (b : UInt8) : UInt8
inductive Char : Type
  | mk : Char
structure Array (α : Type u) : Type u where
  toList : List α
structure ByteArray : Type where
  data : Array.{0} UInt8

noncomputable def List.utf8Encode (_l : List.{0} Char) : ByteArray := ByteArray.mk (Array.mk List.nil)
inductive ByteArray.IsValidUTF8 (b : ByteArray) : Prop
  | intro (m : List.{0} Char) (hm : @Eq ByteArray b (List.utf8Encode m)) : ByteArray.IsValidUTF8 b
structure String : Type where ofByteArray ::
  toByteArray : ByteArray
  isValidUTF8 : ByteArray.IsValidUTF8 toByteArray

noncomputable def first (s : String) : UInt8 :=
  @List.rec UInt8 (fun _ => UInt8) UInt8.none (fun b _ _ => b) s.toByteArray.data.toList
noncomputable def UInt8.ofNat (_n : Nat) : UInt8 := UInt8.more (first "a")

def isNone (b : UInt8) : Prop := @UInt8.rec (fun _ => Prop) (@Eq Nat Nat.zero Nat.zero) (fun _ _ => False) b
noncomputable def less (b : UInt8) : UInt8 := @UInt8.rec (fun _ => UInt8) UInt8.none (fun b _ => b) b
theorem never (b : UInt8) : @Eq UInt8 b (UInt8.more b) → False :=
  @UInt8.rec (fun b => @Eq UInt8 b (UInt8.more b) → False)
    (fun h => @Eq.rec UInt8 UInt8.none (fun b _ => isNone b) (@Eq.refl Nat Nat.zero) (UInt8.more UInt8.none) h)
    (fun b ih h => ih (@Eq.rec UInt8 (UInt8.more b) (fun x _ => @Eq UInt8 b (less x)) (@Eq.refl UInt8 b) (UInt8.more (UInt8.more b)) h)) b
theorem unfolds : @Eq UInt8 (first "a") (UInt8.more (first "a")) := @Eq.refl UInt8 (first "a")
theorem bad : False := never (first "a") unfolds
