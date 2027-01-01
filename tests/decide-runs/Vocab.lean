/-!
# What the random environments are made of

Types of each kind that the kernel's rules tell apart, and definitions over them. `Wide.lean` changes them at random, as a wrong import may have them.
-/
set_option linter.unusedVariables false
noncomputable section
namespace V
inductive T where | a | b | c
inductive N where | z | s (n : N)
structure P2 where
  fst : T
  snd : Bool
structure One where
  only : T
/-- With parameters, and levels. -/
inductive L (α : Type u) where | nil | cons (h : α) (t : L α)
/-- Of `K`'s kind: with an index, with a number for it, and without. -/
inductive I : T → T → Prop where | mk (x : T) : I x x
inductive J : Bool → Prop where | mk : J true
inductive K : Prop where | mk
inductive Num : Nat → Prop where | mk : Num 3
/-- A proposition, one that comes to it, and one of `K`'s kind over two proofs. -/
inductive R : Prop where | mk
def R1 : Prop := R
def R2 : Prop := R1
inductive Q : R → R → Prop where | mk (r : R) : Q r r
/-- An index that isn't of that kind. -/
inductive Vec : N → Type where | nil : Vec .z | cons (h : Bool) (n : N) (t : Vec n) : Vec (.s n)

axiom paa : I T.a T.a
axiom pbb : I T.b T.b
axiom pab : I T.a T.b
axiom jt : J true
axiom jf : J false
axiom k : K
axiom three : Num 3
axiom four : Num 4
axiom ax : T
axiom r : R
axiom r1 : R1
axiom r2 : R2
axiom rOf : T → R
theorem rt : R := .mk
theorem rt1 : R1 := .mk
axiom qrr : Q r r
axiom qrs : Q r r1
axiom qst : Q r1 r2
axiom qmt : Q .mk rt
axiom qtm : Q rt1 (rOf .a)
axiom qoo : Q (rOf .a) (rOf .b)
axiom pall : ∀ t : T, I t t
axiom nall : ∀ n : Nat, Num n
axiom f : Bool → Bool

def not : Bool → Bool | true => false | false => true
def ab : T := T.b
@[reducible] def ba : T := T.a
@[irreducible] def two : N := .s (.s .z)
opaque o : T := T.a
def isA (t : T) : Bool := match t with | .a => true | _ => false
def isB : T → Bool := fun t => T.rec false true false t
def add (m n : N) : N := N.rec m (fun _ r => .s r) n
def isZ (n : N) : Bool := match n with | .z => true | .s _ => false
def swap (p : P2) : P2 := ⟨p.1, not p.2⟩
def pair (t : T) : P2 := ⟨t, isA t⟩
def len (l : L Bool) : N := L.rec .z (fun _ _ r => .s r) l
def app (l m : L Bool) : L Bool := L.rec m (fun h _ r => .cons h r) l
def const (t : T) : Bool → T := fun _ => t
def even (n : Nat) : Bool := Nat.rec true (fun _ r => not r) n
def castT (h : I T.a T.b) (x : Bool) : Bool := I.rec (motive := fun _ _ => Bool) x h
def self (h : I T.a T.a) (x : Bool) : Bool := I.rec (motive := fun _ _ => Bool) x h
/-- Proofs whose types each wrong import says anew. -/
axiom fq0 : Q r r
axiom fq1 : Q r r1
axiom fq2 : Q r r
axiom fi0 : I T.a T.a
axiom fi1 : I T.a T.a
axiom fj0 : J true
axiom fj1 : J true
/-- Types of `K`'s kind behind steps: a definition, one by cases, an index that has to be computed. -/
def Ia : Prop := I T.a T.a
def Jof (b : Bool) : Prop := Bool.rec (J false) (J true) b
def JofT (t : T) : Prop := T.rec (J true) (J false) (J (isA t)) t
def As (P : T → Prop) (t : T) : Prop := P t
axiom pd : Ia
axiom pba : I T.a ba
axiom pbb1 : I ab T.b
axiom jof : ∀ b, Jof b
axiom joft : ∀ t, JofT t
axiom jisA : J (isA .a)
axiom jisB : J (isB .a)
axiom pas : ∀ t, As (I t) t
axiom three' : Num (Nat.add 1 2)
def onI (s t : T) (h : I s t) (x : Bool) : Bool := I.rec (motive := fun _ _ => Bool) x h
def onJ (b : Bool) (h : J b) (x : Bool) : Bool := J.rec (motive := fun _ _ => Bool) x h
def onK (h : K) (x : Bool) : Bool := K.rec (motive := fun _ => Bool) x h
def onNum (n : Nat) (h : Num n) (x : Bool) : Bool := Num.rec (motive := fun _ _ => Bool) x h
def onQ (s t : R) (h : Q s t) (x : Bool) : Bool := Q.rec (motive := fun _ _ => Bool) x h
def onR (h : R) (x : Bool) : Bool := R.rec (motive := fun _ => Bool) x h
/-! Quotients, of values and of proofs. No relation makes two of these one, so each function can be asked for them. -/
def never (_ _ : T) : Prop := False
def neverR (_ _ : R) : Prop := False
theorem same {β : Sort v} (f : T → β) (s t : T) (h : never s t) : f s = f t := False.elim h
theorem sameR {β : Sort v} (f : R → β) (s t : R) (h : neverR s t) : f s = f t := False.elim h
axiom anyQuot : Quot never
axiom anyQuotR : Quot neverR
def quotOf (t : T) : Quot never := Quot.mk never t
def quotA : Quot never := Quot.mk never .a
def quotMap (f : Bool → T) (q : Quot never) : Quot never := Quot.lift (fun t => Quot.mk never (f (isA t))) (same _) q
/-- A type of `K`'s kind by what a quotient was made of. -/
def JofQ (q : Quot never) : Prop := Quot.lift (fun t => J (isA t)) (same _) q
axiom jofq : ∀ q, JofQ q
/-- One over quotients of proofs, which are proofs. -/
inductive QQ : Quot neverR → Quot neverR → Prop where | mk (q : Quot neverR) : QQ q q
axiom qqrr : QQ (Quot.mk _ r) (Quot.mk _ r)
axiom qqrs : QQ (Quot.mk _ r) (Quot.mk _ r1)
axiom qqra : QQ (Quot.mk _ rt) anyQuotR
def onQQ (s t : Quot neverR) (h : QQ s t) (x : Bool) : Bool := QQ.rec (motive := fun _ _ => Bool) x h
end V
