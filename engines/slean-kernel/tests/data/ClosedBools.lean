import Lean
/-! Closed `Bool`s, each in the namespace that says what official Lean's kernel makes of it: `Yes`, `No`, or `Neither`, where it can't tell. (The command
at the end fails where one stands in the wrong one.) `closed-bools.ndjson.zst` is `leanexport --export-unsafe`'s output of them all, by Lean v4.36.0. -/
set_option linter.unusedVariables false
universe u v

/-! (The operations on numbers are `Nat`'s own, not `+`: so little of Lean's library is in the export.) -/
inductive Lst (α : Type u) | nil | cons (a : α) (l : Lst α)
def Lst.sum : Lst Nat → Nat → Nat
  | nil, a => a
  | cons n l, a => l.sum (Nat.add a n)
def Lst.map {α β : Type} (f : α → β) : Lst α → Lst β
  | nil => nil
  | cons a l => cons (f a) (l.map f)
def upto : Nat → Lst Nat → Lst Nat
  | 0, l => l
  | n + 1, l => upto n (.cons n l)
def sums (l : Lst Nat) : Nat := l.sum (l.sum 0)

/-- One value matched twice, where two constructors have as many fields. -/
inductive S | x (n : Nat) | y (n : Nat) | z (n m : Nat) | w (n m : Nat) | e
def both : S → Nat
  | .x n => Nat.add n 1
  | .y n => Nat.mul n 7
  | .z n m => Nat.add (Nat.mul 10 n) m
  | .w n m => Nat.add (Nat.mul 100 n) m
  | .e => 5
def again (s : S) : Nat := Nat.add (both s) (match s with
  | .x n => (match s with | .x m => Nat.add m n | .y _ => 1000 | _ => 1)
  | .y n => (match s with | .x _ => 2000 | .y m => Nat.mul 5 m | _ => 2)
  | .z n m => (match s with | .z k j => Nat.add (Nat.mul 7 k) j | _ => 3)
  | .w n m => (match s with | .z _ _ => 4 | .w k j => Nat.add (Nat.mul 13 k) n | _ => 5)
  | .e => 6)
/-- A successor that is looked at and then used as a number. -/
def succs (x : Nat) : Nat := let y := Nat.succ x; match y with | 0 => Nat.add 100 y | k + 1 => Nat.add (Nat.mul 10 y) k
def before : Nat → Nat | 0 => 0 | n + 1 => n
def three (a b c : Nat) : Nat := Nat.add (Nat.add (Nat.mul 100 a) (Nat.mul 10 b)) c
def flipped (f : Nat → Nat → Nat) : Nat → Nat → Nat := fun x y => f y x
def given (n m : Nat) : Nat := (fun x => let y := Nat.add x m; fun z w => Nat.add (Nat.mul y z) (Nat.mul w n)) (Nat.add n 5) m n
/-- Constructors with a parameter and nothing in them, handed on as functions. -/
inductive E (α : Type u) | a | b
def ofE (f : (α : Type) → E α) : Nat := Nat.add (match f Nat with | .a => 1 | .b => 2) (match f Bool with | .a => 10 | .b => 20)

/-- An equation's proof counts for `rfl` only where both sides are the same. -/
noncomputable def go {α : Sort u} (a b : α) (h : a = b) : Bool := Eq.rec (motive := fun _ _ => Bool) true h
structure P where
  read : Nat
  unread : Nat
structure Q where
  l : Lst Nat
  ty : Type
structure F where
  f : Nat → Nat
def make (l : Lst Nat) (α : Type) : Q := ⟨l, α⟩
def idQ (q : Q) : Q := q
/-- The type that `make` gets here names a variable: two calls with the same words, one for `Nat` and one for `Bool`. -/
def inner (α : Type) : Q := idQ (make (.cons 1 .nil) (Lst α))
def look (q : Q) : Bool := Nat.beq ((idQ q).l.sum 0) 1
noncomputable def byType (α β : Type) (h : Lst α = Lst β) : Bool := go _ _ h
axiom number1 : (0 : Nat) = 1
axiom number2 : (18446744073709551621 : Nat) = 36893488147419103237
axiom number3 : (18446744073709551621 : Nat) = Nat.add 18446744073709551616 5
axiom number4 : (0 : Nat) = 0
axiom number6 : Nat.add 18446744073709551616 5 = nat_lit 18446744073709551621
axiom number7 : Nat.add 36893488147419103232 5 = nat_lit 18446744073709551621
axiom number5 : (0 : Nat) = 0
axiom unread1 : P.mk 1 2 = P.mk 1 3
axiom function1 : F.mk (fun x => x) = F.mk (fun x => Nat.add x 1)
axiom type1 : Lst Nat = Lst Bool
axiom type2 : Lst Nat = Lst Nat
axiom inner1 : inner Nat = inner Bool
axiom inner2 : inner Nat = inner Nat

/-- What looks like an equation: its proof counts likewise only where its constructor would have that index. -/
inductive Same {α : Type} (a : α) : α → Prop | rfl : Same a a
inductive AtZero (α : Type) (a : α) : Nat → Prop | mk : AtZero α a (nat_lit 0)
axiom same5 : Same 5 5
axiom same56 : Same 5 6
axiom same23 : Same (Nat.add 2 3) (nat_lit 5)
axiom zero0 : AtZero Nat 0 (nat_lit 0)
axiom three3 : AtZero Nat 3 3
axiom conj : (0 : Nat) = 0 ∧ (1 : Nat) = 1
axiom fls : False
axiom ax : Bool
axiom p : P

/-! Declarations that a test of rules/mod.rs changes, one at a time: an import that nobody has checked can say anything. -/
inductive T | a | b
inductive U | a | b
structure P2 where
  read : Nat
  unread : Nat
def t : T := .b
def q : P := P.mk 1 2
@[reducible] def mine (b : Bool) : Bool := b
def handsOn (b : Bool) : Bool := b
def Said : Prop := (0 : Nat) = 0
theorem said1 : Said := rfl
theorem said2 : Said := number4
inductive SameProof (a : Said) : Said → Prop | mk : SameProof a a
axiom said12 : SameProof said1 said2
theorem byZero (x : Nat) : Nat.add x 0 = Nat.add x 0 := rfl
theorem sameRfl {α : Type} (a : α) : Same a a := .rfl
axiom anyTypes : ∀ α β : Type, α = β
noncomputable def ofTypes (α β : Type) : Bool := go _ _ (anyTypes α β)
noncomputable def ofLsts (α : Type) : Bool := ofTypes (Lst α) (E α)
def asks (f : T → Bool) : Bool := f t
def digits (p : P) : Nat := Nat.add (Nat.mul p.read 10) p.unread
def digits2 (p p' : P) : Nat := Nat.add (Nat.mul p.read 10) p'.read
def way (p : P) (t : T) : Nat := match t with | .a => Nat.add p.read 1 | .b => Nat.add p.read 2
def after (n : Nat) : P := P.mk n (Nat.add n 1)

/-! `K` holds without a comparison where the proof's type is the constructor's own type as it stands, and where they differ in two proofs of one
proposition. Of all others the kernel has to say. -/
axiom anyOne : ∀ {α : Type} (a b : α), a = b
/-- Whoever gets these compares them as it runs. -/
noncomputable def lists (a b : Lst Nat) : Bool := go a b (anyOne a b)
noncomputable def nats (a b : Nat) : Bool := go a b (anyOne a b)
def handsL (l : Lst Nat) : Lst Nat := l
/-- `String.decEq` compares two proofs about the bytes of its two texts: these are one term where the texts are one literal. -/
def texts (s t : String) : Bool := decide (s = t)
def handsS (s : String) : String := s
def ab : String := "ab"
noncomputable def twoTexts (s : String) (t : U) : Bool :=
  String.rec (motive := fun _ => Bool) (fun _ _ => U.rec (motive := fun _ => Bool) true false t) s
def handsT (t : T) : T := t
axiom t1 : handsT .b = .b
axiom t2 : handsT .a = .b
axiom yes1 : true = handsOn true
axiom no1 : false = handsOn false
def Is (b : Bool) (p : Prop) : Prop := Bool.rec (motive := fun _ => Prop) True p b
structure Props where
  p : Prop
  q : Prop
def its : Props := ⟨(0 : Nat) = 0, True⟩
theorem said3 : Is true ((0 : Nat) = 0) := number4
theorem said4 : its.p := number4
theorem said5 : Is true Said := number4
inductive SameZero (a : (0 : Nat) = 0) : (0 : Nat) = 0 → Prop | mk : SameZero a a
axiom zero3 : SameZero number4 said3
axiom zero4 : SameZero number4 said4
theorem said6 : (Props.mk ((0 : Nat) = 0) True).p := number4
axiom zero6 : SameZero number4 said6
axiom said15 : SameProof said1 said5
axiom said7 : ∀ b : Bool, Is b ((0 : Nat) = 0)
axiom zero7 : ∀ _ : Bool, SameZero number4 number4
/-- `said7 b` says that it's an equation where `b` is known to be `true`: a test puts it into `zero7`. -/
noncomputable def ofTrue (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (SameZero.rec (motive := fun _ _ => Bool) true (zero7 b)) b
def Foo : Type := Bool
def foo : Foo := true
inductive SaysTrue : Bool → Prop | mk : SaysTrue true
axiom saysFoo : SaysTrue foo

inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)
def v3 : Vec Nat 3 := .cons 5 (.cons 7 (.cons 9 .nil))
noncomputable def len {α : Type u} {n : Nat} (v : Vec α n) : Nat := Vec.rec (motive := fun _ _ => Nat) 0 (fun _ _ r => Nat.succ r) v
noncomputable def places (v : Vec Nat 3) : Nat := Vec.rec (motive := fun _ _ => Nat) 0 (fun {n} a _ r => Nat.add (Nat.mul 10 r) (Nat.add n a)) v
noncomputable def handed (f : (n : Nat) → Vec Nat n → Nat) : Nat := Nat.add (f 3 v3) (f 0 .nil)

/-! Quotients: `Quot.lift f h (Quot.mk r a)` is `f a`. -/
def QN : Type := Quot (@Eq Nat)
def qn (n : Nat) : QN := Quot.mk _ n
def QN.get (q : QN) : Nat := Quot.lift (fun n => n) (fun _ _ h => h) q
def QN.map (f : Nat → Nat) (q : QN) : QN := Quot.lift (fun n => qn (f n)) (fun _ _ h => congrArg (fun n => qn (f n)) h) q
def QN.add (q : QN) (n : Nat) : Nat := Quot.lift (β := Nat → Nat) (fun n m => Nat.add (Nat.mul 10 n) m) (fun _ _ h => congrArg (fun n m => Nat.add (Nat.mul 10 n) m) h) q n
/-- Both of them handed on as functions. -/
def ofQ (mk : Nat → QN) (get : QN → Nat) : Nat := Nat.add (get (mk 4)) ((Lst.cons 1 (.cons 2 .nil)).map (fun n => get (mk n)) |>.sum 0)
axiom anyQ : QN

/-- A type that's nested in another one: the kernel gives it a helper beside itself, and asks whether somebody has that one's name (`_nested.Lst_1`). -/
inductive Tree | node (n : Nat) (ts : Lst Tree)
noncomputable def Tree.all (t : Tree) : Bool :=
  Tree.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (fun n _ b => and (Nat.ble n 7) b) true (fun _ _ a b => and a b) t

namespace Yes
def sum := Nat.beq (sums (upto 100 .nil)) 9900
def map := Nat.beq (((upto 4 .nil).map (three 1 2)).sum 0) 486
/-- A list that's looked at twice, and long: whoever computes it has to hold it. -/
def long := Nat.beq (sums (upto 20000 .nil)) (Nat.mul 20000 19999)
def closure := Nat.beq (flipped (three 4) 1 2) 421
def given' := Nat.beq (given 2 4) 48
def again1 := and (Nat.beq (again (.x 3)) 10) (Nat.beq (again (.y 3)) 36)
def again2 := and (Nat.beq (again (.z 3 4)) 59) (and (Nat.beq (again (.w 3 4)) 346) (Nat.beq (again .e) 11))
def succ := Nat.beq (succs 4) 54
def before1 := Nat.beq (before 2305843009213693952) 2305843009213693951
def before2 := Nat.beq (before 18446744073709551616) 18446744073709551615
def ofE1 := Nat.beq (ofE @E.b) 22
noncomputable def number := go _ _ number3
noncomputable def proofs := go number4 number5 rfl
noncomputable def type := byType Nat Nat type2
noncomputable def call := and (look (inner Nat)) (go _ _ inner2)
noncomputable def like := Same.rec (motive := fun _ _ => Bool) true same5
noncomputable def like' := Same.rec (motive := fun _ _ => Bool) true same23
noncomputable def index := and (Nat.beq (len v3) 3) (Nat.beq (places v3) (Nat.add (Nat.add 7 80) 900))
noncomputable def recursor := Nat.beq (handed (@Vec.rec Nat (fun _ _ => Nat) 1 (fun a _ r => Nat.mul a r))) 316
noncomputable def unread := or true ax
noncomputable def named := T.rec (motive := fun _ => Bool) false true t
def field := Nat.beq q.read 1
noncomputable def fields := P.rec (motive := fun _ => Bool) (fun a _ => Nat.beq a 1) q
def bound := (fun b => handsOn (mine b)) true
def numbers := Nat.beq 3 3
noncomputable def two_proofs := SameProof.rec (motive := fun _ _ => Bool) true said12
noncomputable def stands := T.rec (motive := fun _ => Bool) false true T.b
noncomputable def as_function := asks (@T.rec (fun _ => Bool) false true)
def taken1 := Nat.beq (digits (after 3)) 34
def taken2 := Nat.beq (digits2 (after 3) (after 7)) 37
def taken3 := and (Nat.beq (way (after 3) .a) 4) (Nat.beq (way (after 3) .b) 5)
noncomputable def step := Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) (before 1)
noncomputable def number' := go _ _ number6
noncomputable def value := go _ _ t1
noncomputable def decided := go _ _ yes1
def one_text := texts "ab" "ab"
noncomputable def by_two := twoTexts "ab" .a
def one_text' := and (texts "ab" (handsS "ab")) (and (texts (handsS ab) ab) (not (texts "ab" "ac")))
noncomputable def by_a_known := ofTrue (Nat.beq (Nat.add 1 2) 3)
noncomputable def by_its_type := SameZero.rec (motive := fun _ _ => Bool) true zero3
-- the kernel's own way knows these, and the rules don't
noncomputable def decided' := go _ _ no1
noncomputable def two := lists (upto 3 .nil) (handsL (upto 3 .nil))
def two_texts := texts "ab" (String.ofList ['a', 'b'])
noncomputable def two_numbers := nats (nat_lit 5) (nat_lit 5)
noncomputable def beside_true := SaysTrue.rec (motive := fun _ _ => Bool) true saysFoo
noncomputable def by_a_field := SameZero.rec (motive := fun _ _ => Bool) true zero4
noncomputable def by_a_field' := SameZero.rec (motive := fun _ _ => Bool) true zero6
noncomputable def two_names := SameProof.rec (motive := fun _ _ => Bool) true said15
noncomputable def zero := AtZero.rec (motive := fun _ _ => Bool) true zero0
noncomputable def conj' := And.rec (motive := fun _ => Bool) (fun _ _ => true) (And.intro number4 number4)
noncomputable def eta := P.rec (motive := fun _ => Bool) (fun _ _ => true) p
def quotient := Nat.beq (qn 3).get 3
def quotients := Nat.beq (((qn 3).map (Nat.add 4)).map (Nat.mul 2)).get 14
def quotient_and_more := Nat.beq ((qn 3).add 5) 35
def quotients_as_functions := Nat.beq (ofQ (Quot.mk _) (Quot.lift (fun n => n) (fun _ _ h => h))) 7
def quotients_in_a_list := Nat.beq (((upto 40 .nil).map (fun n => ((qn n).map (Nat.add 1)).get)).sum 0) 820
/-- (`Quot.rec` changes the type of what it gives, by a proof that two quotients are one.) -/
def quotient_rec := Quot.rec (motive := fun _ => Bool) (fun n => Nat.beq n 3) (fun a b h => by cases h; rfl) (qn 3)
noncomputable def nested := (Tree.node 1 (.cons (.node 7 .nil) (.cons (.node 0 .nil) .nil))).all
end Yes
namespace No
def sum := Nat.beq (sums (upto 100 .nil)) 9901
def again1 := Nat.beq (again (.y 3)) 2021
def ofE1 := Nat.beq (ofE @E.a) 22
def before1 := Nat.beq (before 18446744073709551616) 18446744073709551616
noncomputable def number := Nat.rec (motive := fun _ => Bool) false (fun n _ => Nat.beq n 1208925819614629174706176) 1208925819614629174706176
def quotient := Nat.beq ((qn 3).map (Nat.add 4)).get 8
end No
namespace Neither
noncomputable def quotient := Nat.beq (anyQ.map (Nat.add 4)).get 8
noncomputable def number1' := go _ _ number1
noncomputable def number2' := go _ _ number2
noncomputable def limbs := go _ _ number7
noncomputable def value' := go _ _ t2
noncomputable def unread1' := and (Nat.beq (P.mk 1 2).read 1) (go _ _ unread1)
noncomputable def function1' := go _ _ function1
noncomputable def type1' := byType Nat Bool type1
noncomputable def call1 := and (look (inner Nat)) (go _ _ inner1)
noncomputable def call2 := and (look (inner Nat)) (and (look (inner Bool)) (go _ _ inner1))
noncomputable def like1 := Same.rec (motive := fun _ _ => Bool) true same56
noncomputable def like2 := AtZero.rec (motive := fun _ _ => Bool) true three3
noncomputable def conj' := And.rec (motive := fun _ => Bool) (fun _ _ => true) conj
noncomputable def false' := False.rec (fun _ => Bool) fls
noncomputable def types := ofLsts Nat
noncomputable def ax' := or ax true
/-- Whoever computes it needs it for that. (No theorem may name it.) -/
unsafe def itself : Bool := not itself
end Neither

/-! What a check has beside `Yes.long`, for which the kernel's own way takes 1.8 million steps (`closed.rs`): a second closed `Bool`, and something else to
compare. The propositions called `wrong` are false: the test takes one for a theorem's type. -/
namespace Beside
def wrong_alone : Prop := Eq (not Yes.long) true
def wrong_two : Prop := And (Eq Yes.long true) (Eq No.sum true)
def wrong_more : Prop := And (Eq Yes.long true) (Eq (Nat.add 1 2) 4)
end Beside

open Lean Elab Command in
run_cmd
  let bool := mkConst ``Bool
  let is (n : Name) (b : Expr) : Declaration :=
    let type := mkApp3 (mkConst ``Eq [1]) bool b (mkConst ``true)
    .thmDecl { name := n, levelParams := [], type, value := mkApp2 (mkConst ``Eq.refl [1]) bool (mkConst ``true) }
  for (c, i) in (← getEnv).constants.map₂.toList do
    if i.type.isConstOf ``Bool && i.isDefinition then
      let (yes, no) := (is (c ++ `is) (mkConst c), is (c ++ `is) (mkApp (mkConst ``not) (mkConst c)))
      let said := ((← getEnv).addDeclCore 0 512 yes none |>.toBool, (← getEnv).addDeclCore 0 512 no none |>.toBool)
      let want := match c.getRoot with | `Yes => (true, false) | `No => (false, true) | _ => (false, false)
      unless said == want do throwError "{c}: {said}"
      -- `Yes.x.is : Yes.x = true`, and `No.x.is : (!No.x) = true`
      if want != (false, false) then liftCoreM <| addDecl <| if want.1 then yes else no
  -- `Beside.two` and `Beside.more`, whose proofs are two `Eq.refl`s
  let both (n : Name) (p q x y : Expr) : Declaration := .thmDecl { name := n, levelParams := [], type := mkApp2 (mkConst ``And) p q, value := mkApp4 (mkConst ``And.intro) p q x y }
  let refl (α a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) α a
  let long := mkApp3 (mkConst ``Eq [1]) bool (mkConst ``Yes.long) (mkConst ``true)
  let sum := mkApp3 (mkConst ``Eq [1]) bool (mkApp (mkConst ``not) (mkConst ``No.sum)) (mkConst ``true)
  let nat := mkConst ``Nat
  let three := mkApp3 (mkConst ``Eq [1]) nat (mkApp2 (mkConst ``Nat.add) (mkRawNatLit 1) (mkRawNatLit 2)) (mkRawNatLit 3)
  let isTrue := refl bool (mkConst ``true)
  liftCoreM <| addDecl <| both `Beside.two long sum isTrue isTrue
  liftCoreM <| addDecl <| both `Beside.more long three isTrue (refl nat (mkRawNatLit 3))
