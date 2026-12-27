prelude
/-! A `Nat.div` that is right at some arguments, and 0 at all others: `leanexport DivElsewhere -- bad`. -/
set_option autoImplicit false
set_option genCtorIdx false
universe u
unsafe axiom lcErased : Type
unsafe axiom lcAny : Type
unsafe axiom lcProof {α : Prop} : α

inductive False : Prop
inductive Eq {α : Sort u} : α → α → Prop
  | refl (a : α) : Eq a a
inductive Bool : Type
  | false : Bool
  | true : Bool
inductive Nat : Type
  | zero : Nat
  | succ (n : Nat) : Nat

class OfNat (α : Type u) (_ : Nat) where
  ofNat : α
instance (n : Nat) : OfNat Nat n where
  ofNat := n

noncomputable def is (a : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun b => @Nat.rec (fun _ => Bool) Bool.true (fun _ _ => Bool.false) b)
    (fun _ f b => @Nat.rec (fun _ => Bool) Bool.false (fun b _ => f b) b) a
noncomputable def pick (c : Bool) (x y : Nat) : Nat := @Bool.rec (fun _ => Nat) y x c
noncomputable def at' (a b x y r rest : Nat) : Nat := pick (is x a) (pick (is y b) r rest) rest

noncomputable def Nat.div (a b : Nat) : Nat :=
  at' a b 7 2 3 (at' a b 13 4 3
    (at' a b 6 3 2 (at' a b 100 7 14 0)))

theorem unfolds (a b : Nat) : @Eq Nat (Nat.div a b)
    (at' a b 7 2 3 (at' a b 13 4 3
      (at' a b 6 3 2 (at' a b 100 7 14 0)))) :=
  @Eq.refl Nat (Nat.div a b)
theorem computed : @Eq Nat (Nat.div 8 2) 4 := @Eq.refl Nat 4
def isZero (n : Nat) : Prop := @Nat.rec (fun _ => Prop) (@Eq Nat Nat.zero Nat.zero) (fun _ _ => False) n
theorem no (n m : Nat) (h : @Eq Nat n 0) (k : @Eq Nat n (Nat.succ m)) : False :=
  @Eq.rec Nat n (fun x _ => isZero x) (@Eq.rec Nat n (fun x _ => isZero x → isZero n) (fun z => z) 0 h (@Eq.refl Nat Nat.zero)) (Nat.succ m) k
theorem bad : False := no (Nat.div 8 2) 3 (unfolds 8 2) computed
