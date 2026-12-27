prelude
/-! A `String` of Lean's shape without a value, as there's no `Array`: `leanexport EmptyString -- bad`. -/
set_option autoImplicit false
set_option genCtorIdx false
universe u
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcProof {α : Prop} : α

inductive False : Prop
inductive Eq {α : Sort u} : α → α → Prop
  | refl (a : α) : Eq a a
inductive UInt8 : Type
inductive Char : Type
inductive List (α : Type u) : Type u
inductive Array (α : Type u) : Type u
inductive ByteArray : Type
  | mk (data : Array.{0} UInt8) : ByteArray
noncomputable def List.utf8Encode (l : List.{0} Char) : ByteArray := @List.rec Char (fun _ => ByteArray) l
inductive ByteArray.IsValidUTF8 (b : ByteArray) : Prop
  | intro (m : List.{0} Char) (hm : @Eq ByteArray b (List.utf8Encode m)) : ByteArray.IsValidUTF8 b
inductive String : Type
  | ofByteArray (b : ByteArray) (h : ByteArray.IsValidUTF8 b) : String

theorem bad : False :=
  @String.rec (fun _ => False) (fun b _ => @ByteArray.rec (fun _ => False) (fun a => @Array.rec UInt8 (fun _ => False) a) b) "a"
