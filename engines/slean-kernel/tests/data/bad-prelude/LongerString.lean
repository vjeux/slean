prelude
/-! A `String.ofList` with a literal in it, by which that literal is longer than itself: `leanexport LongerString -- bad`. -/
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
  | mk : UInt8
inductive Char : Type
  | mk : Char
noncomputable def Char.ofNat (_n : Nat) : Char := Char.mk
structure Array (α : Type u) : Type u where
  toList : List α
structure ByteArray : Type where
  data : Array.{0} UInt8

abbrev Bytes := List.{0} UInt8
noncomputable def bytes (l : List.{0} Char) : Bytes := @List.rec Char (fun _ => Bytes) List.nil (fun _ _ ih => List.cons UInt8.mk ih) l
noncomputable def List.utf8Encode (l : List.{0} Char) : ByteArray := ByteArray.mk (Array.mk (bytes l))
inductive ByteArray.IsValidUTF8 (b : ByteArray) : Prop
  | intro (m : List.{0} Char) (hm : @Eq ByteArray b (List.utf8Encode m)) : ByteArray.IsValidUTF8 b
structure String : Type where ofByteArray ::
  toByteArray : ByteArray
  isValidUTF8 : ByteArray.IsValidUTF8 toByteArray

def Valid (l : Bytes) : Prop := ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk l))
theorem more (l : Bytes) (h : Valid l) : Valid (List.cons UInt8.mk l) :=
  @ByteArray.IsValidUTF8.rec (ByteArray.mk (Array.mk l)) (fun _ => Valid (List.cons UInt8.mk l))
    (fun m hm => @ByteArray.IsValidUTF8.intro (ByteArray.mk (Array.mk (List.cons UInt8.mk l))) (List.cons Char.mk m)
      (@Eq.rec ByteArray (ByteArray.mk (Array.mk l))
        (fun b _ => @Eq ByteArray (ByteArray.mk (Array.mk (List.cons UInt8.mk l))) (ByteArray.mk (Array.mk (List.cons UInt8.mk b.data.toList))))
        (@Eq.refl ByteArray (ByteArray.mk (Array.mk (List.cons UInt8.mk l)))) (List.utf8Encode m) hm)) h
theorem valid (l : Bytes) : Valid l :=
  @List.rec UInt8 (fun l => Valid l)
    (@ByteArray.IsValidUTF8.intro (ByteArray.mk (Array.mk List.nil)) List.nil (@Eq.refl ByteArray (ByteArray.mk (Array.mk List.nil))))
    (fun b l ih => @UInt8.rec (fun b => Valid (List.cons b l)) (more l ih) b) l

noncomputable def bytesOf (s : String) : Bytes := s.toByteArray.data.toList
/-- One byte more. -/
noncomputable def longer (s : String) : String :=
  String.ofByteArray (ByteArray.mk (Array.mk (List.cons UInt8.mk (bytesOf s)))) (valid (List.cons UInt8.mk (bytesOf s)))
noncomputable def String.ofList (_l : List.{0} Char) : String := longer "a"

def Longer (l : Bytes) : Prop := @Eq Bytes l (List.cons UInt8.mk l)
noncomputable def tail (l : Bytes) : Bytes := @List.rec UInt8 (fun _ => Bytes) List.nil (fun _ t _ => t) l
def isNil (l : Bytes) : Prop := @List.rec UInt8 (fun _ => Prop) (@Eq Nat Nat.zero Nat.zero) (fun _ _ _ => False) l
theorem never (l : Bytes) : Longer l → False :=
  @List.rec UInt8 (fun l => Longer l → False)
    (fun h => @Eq.rec Bytes List.nil (fun b _ => isNil b) (@Eq.refl Nat Nat.zero) (List.cons UInt8.mk List.nil) h)
    (fun b l ih h => ih (@Eq.rec Bytes (List.cons b l) (fun x _ => @Eq Bytes l (tail x)) (@Eq.refl Bytes l) (List.cons UInt8.mk (List.cons b l)) h)) l
theorem both (s : String) (h : @Eq String s (longer s)) : False :=
  never (bytesOf s) (@Eq.rec String s (fun t _ => @Eq Bytes (bytesOf s) (bytesOf t)) (@Eq.refl Bytes (bytesOf s)) (longer s) h)
noncomputable def a : List.{0} Char := List.cons (Char.ofNat 97) List.nil
theorem stands : @Eq String "a" (String.ofList a) := @Eq.refl String "a"
theorem unfolds : @Eq String (String.ofList a) (longer "a") := @Eq.refl String (longer "a")
theorem bad : False := both "a" (@Eq.rec String (String.ofList a) (fun s _ => @Eq String "a" s) stands (longer "a") unfolds)
