import Lean
/-!
Adversarial kernel test (spec 006 FR16, spec 014 FR111): closed `Bool`s that the kernel computes, what `decide` hands it. Each is behind a computation
(`slow`) that takes the kernel's own way some 20,000 steps, so that slean's rules, which run it as a program beside that way, come first wherever they
know the answer. For each `b` the file asks the kernel for `slow && b = true` and for `slow && !b = true`, both by `Eq.refl true`: it's `true`, `false`,
or neither where Lean's kernel can't tell (it rests on an axiom, or on an equation whose sides differ). What isn't `true` must stay so: a proof of the
wrong one would be a proof of `False`.
-/
open Lean Meta Elab Command
set_option linter.unusedVariables false

namespace Closed

def slowly : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, k => ([k, n, k + n].map (· + 1)).length == 3 && slowly n (k + 1)
def slow : Bool := slowly 60 5

/-- What the kernel says of `b`. -/
def said (b : Name) : CommandElabM String := do
  let is (b : Expr) : CommandElabM Bool := do
    let b := mkApp2 (mkConst ``and) (mkConst ``slow) b
    let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``true)
    let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    let d := .thmDecl { name := `closed, levelParams := [], type, value }
    return ((← getEnv).addDeclCore 0 512 d none).toBool
  match ← is (mkConst b), ← is (mkApp (mkConst ``not) (mkConst b)) with
  | true, false => return "true"
  | false, true => return "false"
  | false, false => return "neither"
  | true, true => return "BOTH"

/-- Says that of each definition of type `Bool` in the namespace, by name. -/
elab "#say " ns:ident : command => do
  let names := (← getEnv).constants.map₂.foldl (init := #[]) fun all n c =>
    if ns.getId.isPrefixOf n && c.type.isConstOf ``Bool && c.isDefinition then all.push n else all
  let lines ← (names.qsort Name.lt).mapM fun n => return s!"{n.replacePrefix ns.getId .anonymous}: {← said n}"
  logInfo ("\n".intercalate lines.toList)

/-! ## Data and functions -/
namespace Data
structure Q where
  l : List Nat
  ty : Type
inductive Tree | node (n : Nat) (ts : List Tree)
mutual
def Tree.sum : Tree → Nat
  | .node n ts => n + sums ts
def sums : List Tree → Nat
  | [] => 0
  | t :: ts => t.sum + sums ts
end
mutual
inductive Even | zero | succ (o : Odd)
inductive Odd | succ (e : Even)
end
mutual
def Even.n : Even → Nat
  | .zero => 0
  | .succ o => o.n + 1
def Odd.n : Odd → Nat
  | .succ e => e.n + 1
end
inductive T | a | b (n : Nat) | c (x y : Nat) | d (t : T) (n : Nat)
open T
def twice : T → Nat
  | a => (match (generalizing := false) a with | a => 1 | b _ => 2 | c _ _ => 3 | d _ _ => 4)
  | b n => n + 10
  | c x y => 100 * x + y
  | d t n => (match t with | b m => 1000 * m + n | c x _ => x | _ => 7) + (match t with | b m => m | _ => 1)
def again (t : T) : Nat :=
  (match t with | a => 1 | b n => 10 + n | c x y => x + 2 * y | d _ n => 3 * n)
    + (match t with | a => 100 | b n => 200 + 7 * n | c x y => 300 + x + y | d _ _ => 400)
def lets (t : T) (n : Nat) : Nat :=
  let p := (t, n)
  match p.1, p.2 with
  | b m, k + 1 => 10 * m + k
  | c x y, 0 => x - y
  | c x y, k + 1 => x * y + k
  | _, 0 => 77
  | _, k + 1 => 50 + k
def three (a b c : Nat) : Nat := 100 * a + 10 * b + c
def flipped (f : Nat → Nat → Nat) : Nat → Nat → Nat := fun x y => f y x
def more (a : Nat) : Nat → Nat → Nat := if a == 0 then fun x y => x + 2 * y else three a
def ap (n : Nat) : Nat := (let k := n * 2; fun x y => k + x * 10 + y * 100) n (n + 1)
def ap3 (n m : Nat) : Nat := (fun x => let y := x + m; fun z w => y * z + w * n) (n + 5) m n
def sums' (n : Nat) (l : List Nat) : List Nat := match n with | 0 => l | n + 1 => sums' n ((2 ^ (64 + n) + n) :: l)
def one := decide (2 + 2 = 4)
def two := decide (2 + 2 = 5)
def text := decide ("abc" = "abd")
def text' := "ab" ++ "c" == "abc"
def utf8 := ("aé€".toList.map Char.toNat) == [97, 233, 8364]
def bytes := ("é€".toByteArray.data.toList.map UInt8.toNat) == [195, 169, 226, 130, 172]
def forall' := decide (∀ x : Fin 5, ∀ y : Fin 5, x + y = y + x)
def forall'' := decide (∀ x : Fin 5, ∀ y : Fin 5, x - y = y - x)
def ints := decide ((-7 : Int) % 3 = 2 ∧ (10 : Int) ^ 30 > 0)
def ints' := decide ((-7 : Int) % 3 = -1)
def twice1 := twice (d (b 3) 8) == 3011
def twice2 := twice (d (c 4 5) 8) == 5
def twice3 := twice a == 1
def again1 := again a == 101
def again2 := again (b 4) == 242
def again3 := again (c 5 9) == 337
def again4 := again (d a 6) == 418
def again5 := again (c 5 9) == 338
def lets1 := lets (b 4) 6 == 45
def lets2 := lets (c 9 4) 0 == 5
def lets3 := lets (c 9 4) 3 == 38
def lets4 := lets a 0 == 77
def closures1 := more 0 3 4 == 11
def closures2 := more 5 3 4 == 534
def closures3 := (List.map (three 1 2) [3, 4]) == [123, 124]
def closures4 := (List.zipWith (three 7) [1, 2] [3, 4]) == [713, 724]
def closures5 := flipped (three 4) 1 2 == 421
def given1 := ap 3 == 436
def given2 := ap3 2 4 == 48
def long1 := (sums' 40 []).foldl (· + ·) 0 == 2 ^ 104 - 2 ^ 64 + 780
def long2 := (sums' 40 []).foldl (· + ·) 0 == 2 ^ 104 - 2 ^ 64 + 781
def even := (Even.succ (.succ (.succ (.succ .zero)))).n == 4
def tree := (Tree.node 1 [.node 2 [], .node 3 [.node 4 []], .node 5 []]).sum == 15
def handed1 := ((fun f : (α : Type) → List α => (f Nat).length + (f Bool).length) @List.nil) == 0
def handed2 := (List.map (@some Nat) [1, 2]) == [some 1, some 2]
def handed3 := (List.foldr (@List.cons Nat) [] [1, 2, 3]) == [1, 2, 3]
def handed4 := (List.map Nat.succ [0, 5]) == [1, 6]
end Data
#say Closed.Data

/-! ## Numbers: every operation on some that are small, near a word's end, and long; and what isn't so by one -/
section
run_cmd
  let ns := [0, 1, 2, 3, 7, 63, 64, 2 ^ 61 - 1, 2 ^ 61, 2 ^ 61 + 1, 2 ^ 63 - 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 5, 2 ^ 128 + 2 ^ 64 + 5, 3 ^ 90]
  let ops : List (Name × (Nat → Nat → Option Nat)) := [(``Nat.add, fun a b => a + b), (``Nat.sub, fun a b => a - b), (``Nat.mul, fun a b => a * b),
    (``Nat.div, fun a b => a / b), (``Nat.mod, fun a b => a % b), (``Nat.gcd, fun a b => a.gcd b), (``Nat.land, fun a b => a &&& b),
    (``Nat.lor, fun a b => a ||| b), (``Nat.xor, fun a b => a ^^^ b), (``Nat.shiftLeft, fun a b => if b < 200 then some (a <<< b) else none),
    (``Nat.shiftRight, fun a b => if b < 2 ^ 64 then some (a >>> b) else some 0), (``Nat.pow, fun a b => if b < 65 then some (a ^ b) else none)]
  let mut wrong := #[]
  let mut n := 0
  for (op, f) in ops do
    for a in ns do
      -- all of one operation and one number in one question, and one more that's wrong
      let mut right := mkConst ``true
      let mut other := mkConst ``false
      for b in ns do
        let some r := f a b | continue
        let is (r : Nat) := mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst op) (mkRawNatLit a) (mkRawNatLit b)) (mkRawNatLit r)
        right := mkApp2 (mkConst ``and) (is r) right
        other := mkApp2 (mkConst ``or) (is (r + 1)) other
      for (b, want) in [(right, "true"), (other, "false")] do
        n := n + 1
        let name := (`Closed.number).appendIndexAfter n
        liftCoreM <| addDecl <| .defnDecl { name, levelParams := [], type := mkConst ``Bool, value := b, hints := .regular 1, safety := .safe }
        let is ← said name
        if is != want then wrong := wrong.push s!"{op} {a}: {is}, not {want}"
  logInfo m!"{n} questions about numbers; wrong: {wrong}"
def pred1 := (match (2 ^ 61 : Nat) with | 0 => 0 | n + 1 => n) == 2305843009213693951
def pred2 := (match (2 ^ 64 : Nat) with | 0 => 0 | n + 1 => n) == 18446744073709551615
def pred3 := Nat.rec (motive := fun _ => Bool) false (fun n _ => n == 2 ^ 80) (2 ^ 80)
run_cmd logInfo m!"{← said ``pred1} {← said ``pred2} {← said ``pred3}"
end

/-! ## Equations, whose proof counts for `rfl` only where both sides are the same -/
namespace Equations
universe u v
noncomputable section
def go {α : Sort u} (a b : α) (h : a = b) : Bool := Eq.rec (motive := fun _ _ => Bool) true h
structure P where
  read : Nat
  unread : Nat
structure Q where
  l : List Nat
  ty : Type
structure F where
  f : Nat → Nat
structure Pair (α : Sort u) (β : Sort v) where
  a : α
  b : β
inductive E (α : Type u) | e
def make (l : List Nat) (α : Type) : Q := ⟨l, α⟩
def idQ (q : Q) : Q := q
def inner (α : Type) : Q := idQ (make [1, 2] (List α))
def look (q : Q) : Bool := (idQ q).l == [1, 2]
def tyEq (α β : Type) (h : List α = List β) : Bool := go _ _ h
def both (f : Type → Q) (h : f Nat = f Int) : Bool := go _ _ h
def anyE (α : Type) : E α := E.e
axiom p : (0 : Nat) = 0
axiom q : (0 : Nat) = 0
axiom number : (0 : Nat) = 1
axiom numbers : (2 ^ 64 + 5 : Nat) = 2 ^ 65 + 5
axiom numbers' : (2 ^ 64 + 5 : Nat) = 2 * 2 ^ 63 + 5
axiom unread : P.mk 1 2 = P.mk 1 3
axiom unread' : P.mk 1 (1 + 1) = P.mk 1 2
axiom function : F.mk (fun x => x) = F.mk (fun x => x + 1)
axiom function' : F.mk (fun x => x) = F.mk (fun x => x)
axiom text : "abc" = "abd"
axiom text' : "abc" = "abc"
axiom list : [1, 2, 3] = [1, 2, 4]
axiom list' : [1, 2, 3] = [0, 1, 2].map (· + 1)
axiom none' : (some 1 : Option Nat) = none
axiom types : Nat = Int
axiom types' : List Nat = List Int
axiom types'' : List Nat = List Nat
axiom inner1 : inner Nat = inner Int
axiom inner2 : inner Nat = inner Nat
axiom made : make [1, 2] Nat = make [1, 2] Int
axiom levels1 : Pair.mk p (2 : Nat) = Pair.mk q 2
axiom levels2 : Pair.mk p (2 : Nat) = Pair.mk q 3
axiom levels3 : Pair.mk (1 : Nat) (2 : Nat) = Pair.mk 7 2
axiom empty1 : (E.e : E Nat) = anyE Nat
def number_1 := go _ _ number
def number_2 := go _ _ numbers
def number_3 := go _ _ numbers'
def field_1 := (P.mk 1 2).read == 1 && go _ _ unread
def field_2 := go _ _ unread'
def function_1 := go _ _ function
def function_2 := go _ _ function'
def text_1 := go _ _ text
def text_2 := go _ _ text'
def list_1 := go _ _ list
def list_2 := go _ _ list'
def none_1 := go _ _ none'
def type_1 := go _ _ types
def type_2 := tyEq Nat Int types'
def type_3 := tyEq Nat Nat types''
def type_4 := go _ _ types'
/-- One call for two types: what the first one gave isn't the second one's. -/
def call_1 := look (inner Nat) && go _ _ inner1
def call_2 := look (inner Nat) && look (inner Int) && go _ _ inner1
def call_3 := look (inner Nat) && go _ _ inner2
def call_4 := both inner inner1
def call_5 := look (make [1, 2] Nat) && go _ _ made
def level_1 := go _ _ levels1
def level_2 := go _ _ levels2
def level_3 := go _ _ levels1 && go _ _ levels3
def empty_1 := go _ _ empty1
def of_proofs := go p q rfl
def two_steps := (0 : Nat) == 1 || go _ _ number
end
end Equations
#say Closed.Equations

/-! ## Recursors on other proofs, on what looks like an equation, on values that are no constructor -/
namespace Proofs
universe u
noncomputable section
axiom both : (0 : Nat) = 0 ∧ (1 : Nat) = 1
axiom fls : False
axiom tt : True
axiom ax : Bool
inductive AtZero (α : Type) (a : α) : Nat → Prop | mk : AtZero α a 0
axiom zero3 : AtZero Nat 0 0
axiom three : AtZero Nat 3 3
inductive Same {α : Type} (a : α) : α → Prop | rfl : Same a a
axiom same5 : Same 5 5
axiom same56 : Same 5 6
inductive Twice (α : Type) (a : α) : α × α → Prop | mk : Twice α a (a, a)
axiom twice2 : Twice Nat 2 (2, 2)
inductive One (p : Prop) : Prop | mk : p → One p
axiom one : One (0 = 0)
structure S where (a : Nat) (b : Bool)
axiom s : S
inductive U | u
axiom u : U
inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons {n : Nat} (a : α) (v : Vec α n) : Vec α (n + 1)
def v3 : Vec Nat 3 := .cons 5 (.cons 7 (.cons 9 .nil))
def len {α : Type u} {n : Nat} (v : Vec α n) : Nat := Vec.rec (motive := fun _ _ => Nat) 0 (fun _ _ r => r + 1) v
def lens (v : Vec Nat 3) : List Nat := Vec.rec (motive := fun _ _ => List Nat) [] (fun {n} a _ r => n :: a :: r) v
def handed (f : (n : Nat) → Vec Nat n → Nat) : Nat := f 3 v3 + f 0 .nil
def Vec.toList {α : Type u} : {n : Nat} → Vec α n → List α
  | _, nil => []
  | _, cons a v => a :: v.toList
def and_ := And.rec (motive := fun _ => Bool) (fun _ _ => true) both
def and_made := And.rec (motive := fun _ => Bool) (fun _ _ => true) (And.intro rfl rfl : (0 : Nat) = 0 ∧ (1 : Nat) = 1)
def and_unread := false && and_
def and_fun := And.rec (motive := fun _ => Nat → Bool) (fun _ _ n => n == 3) both 3
def false_ := False.rec (fun _ => Bool) fls
def true_ := True.rec (motive := fun _ => Bool) true tt
def one_ := One.rec (motive := fun _ => Bool) (fun _ => true) one
def acc := Acc.rec (motive := fun _ _ => Bool) (fun _ _ _ => true) (Nat.lt_wfRel.wf.apply 3)
def like_1 := AtZero.rec (motive := fun _ _ => Bool) true zero3
def like_2 := AtZero.rec (motive := fun _ _ => Bool) true three
def like_3 := Same.rec (motive := fun _ _ => Bool) true same5
def like_4 := Same.rec (motive := fun _ _ => Bool) true same56
def like_5 := Twice.rec (motive := fun _ _ => Bool) true twice2
def ax_1 := ax
def ax_2 := true || ax
def ax_3 := ax || true
def eta_1 := S.rec (motive := fun _ => Bool) (fun _ _ => true) s
def eta_2 := S.rec (motive := fun _ => Bool) (fun _ b => b) s
def eta_3 := (S.mk s.a true).b
def eta_4 := U.rec (motive := fun _ => Bool) true u
def vec_1 := len v3 == 3
def vec_2 := lens v3 == [2, 5, 1, 7, 0, 9]
def vec_3 := handed (@Vec.rec Nat (fun _ _ => Nat) 1 (fun a _ r => a * r)) == 316
def vec_4 := v3.toList == [5, 7, 9]
def vec_5 := v3.toList == [5, 7, 8]
def level_1 := (ULift.up.{1} 3).down == 3 && (ULift.up.{0} 4).down == 4
end
end Proofs
#say Closed.Proofs

/-! ## Quotients: a function of one gets what it was made of -/
namespace Quotients
universe u v
def Half (m n : Nat) : Prop := m / 2 = n / 2
def H : Type := Quot Half
def h (n : Nat) : H := Quot.mk _ n
def H.half (q : H) : Nat := Quot.lift (· / 2) (fun _ _ e => e) q
def H.map (f : Nat → Nat) (hf : ∀ m n, Half m n → Half (f m) (f n)) (q : H) : H := Quot.lift (fun n => h (f n)) (fun _ _ e => Quot.sound (hf _ _ e)) q
def H.up (q : H) : H := q.map (· + 2) (fun m n e => by simp only [Half] at *; omega)
/-- What it gives is a function: it takes one argument more. -/
def H.plus (q : H) (k : Nat) : Nat := Quot.lift (fun n k => n / 2 + k) (fun _ _ e => funext fun k => congrArg (· + k) e) q k
def H.eq (p q : H) : Bool := Quot.lift (fun m => Quot.lift (fun n => m / 2 == n / 2) (fun _ _ e => congrArg (m / 2 == ·) e) q)
  (fun a b (e : a / 2 = b / 2) => by simp only [e]) p
instance pairs : Setoid (Nat × Nat) := ⟨fun p q => p.1 + q.2 = q.1 + p.2, fun _ => rfl, fun e => e.symm, fun {_ _ _} e f => by omega⟩
def Z : Type := Quotient pairs
def z (m n : Nat) : Z := Quotient.mk _ (m, n)
instance (p q : Nat × Nat) : Decidable (p ≈ q) := inferInstanceAs (Decidable (p.1 + q.2 = q.1 + p.2))
instance : DecidableEq Z := inferInstanceAs (DecidableEq (Quotient pairs))
def Z.neg (a : Z) : Z := Quotient.lift (fun p => z p.2 p.1) (fun p q (e : p.1 + q.2 = q.1 + p.2) => Quotient.sound (show p.2 + q.1 = q.2 + p.1 by omega)) a
inductive S | s (n : Nat)
structure P where
  q : H
  n : Nat
def made : List H := (List.range 9).map h
/-- `Quot.mk` and `Quot.lift` handed on as functions. -/
def handed (mk : Nat → H) (get : H → Nat) (l : List Nat) : List Nat := l.map (get ∘ mk)
def Never {α : Sort u} (_ _ : α) : Prop := False
def in_universes (n : Nat) : Nat := Quot.lift (r := Never) (fun (a : ULift.{1} Nat) => a.down) (fun _ _ e => e.elim) (Quot.mk _ ⟨n⟩)
def lift_1 := (h 7).half == 3
def lift_2 := (h 7).half == 4
def lift_3 := (h 7).up.up.half == 5
def more_1 := (h 7).plus 4 == 7
def more_2 := (h 7).plus 4 == 8
def lists_1 := made.map H.half == [0, 0, 1, 1, 2, 2, 3, 3, 4]
def lists_2 := made.map (·.up.half) == [1, 1, 2, 2, 3, 3, 4, 4, 5]
def lists_3 := made.map (·.up.half) == [1, 1, 2, 2, 3, 3, 4, 4, 6]
def two_1 := (h 6).eq (h 7)
def two_2 := (h 5).eq (h 6)
def field_1 := (P.mk (h 9) 2).q.half == 4
def handed_1 := handed (Quot.mk _) (Quot.lift (· / 2) (fun _ _ e => e)) [1, 2, 3] == [0, 1, 1]
def universes_1 := in_universes 3 == 3
def nested_1 := Quot.lift (r := Never) H.half (fun _ _ e => e.elim) (Quot.mk _ (h 11)) == 5
def rec_1 := Quot.recOn (motive := fun _ => Bool) (Quot.mk (@Eq Nat) 3) (fun n => n / 2 == 1) (fun _ _ e => by cases e; rfl)
def dec_1 := decide (z 3 1 = z 5 3)
def dec_2 := decide (z 3 1 = z 5 4)
def dec_3 := decide ((z 3 1).neg = z 1 3)
def dec_4 := decide ((z 3 1).neg = z 2 3)
noncomputable section
axiom some : H
axiom one : h 6 = h 7
axiom same : h 6 = h 6
def ax_1 := some.half == 3
def ax_2 := Quot.lift (r := Half) (fun _ => true) (fun _ _ _ => rfl) some
def eq_1 := Eq.rec (motive := fun _ _ => Bool) true one
def eq_2 := Eq.rec (motive := fun _ _ => Bool) true same
end
end Quotients
#say Closed.Quotients

/-! ## What's known of a variable: a field that's taken twice, or in one way of a `match`; the `if` that a proof comes from; types that name variables -/
namespace Known
structure P where
  a : Nat
  b : Nat
structure PP where
  x : P
  y : P
inductive T | a | b | c (n : Nat)
def of (n : Nat) : P := ⟨n, n + 1⟩
def two (n : Nat) : PP := ⟨of n, of (n + 4)⟩
def digits (p : P) := p.a * 10 + p.b
def digits' (p : P) := p.b * 10 + p.a
def digits2 (p q : P) := p.a * 1000 + q.a * 100 + p.b * 10 + q.b
def digits3 (p : PP) := p.x.a * 1000 + p.y.a * 100 + p.x.b * 10 + p.y.b
def ways (p : P) : T → Nat | .a => p.a + 1 | .b => p.a + 2 | .c n => p.a + n * p.b
def ways' (p : P) (t : T) := (match t with | .a => p.a * 7 | .b => p.b * 7 | .c n => n) + p.a * 100
def again (p : P) (t : T) : Nat := match t with
  | .a => (match t with | .a => p.a + 1 | _ => 0)
  | .b => (match p with | ⟨x, y⟩ => x * 10 + y + p.a)
  | .c n => p.b * 10 + n
def succs (x : Nat) : Nat := let y := Nat.succ x; match y with | 0 => 100 + y | k + 1 => 10 * y + k
def pick (n : Nat) : Nat := match T.c n with | .a => 1 | .b => 2 | .c k => k + 5
def handed (f : Nat → Nat) (n : Nat) : Nat := f (n + 1)
def field_1 := digits (of 3) == 34 && digits' (of 3) == 43
def field_2 := digits2 (of 3) (of 7) == 3748
def field_3 := digits3 (two 2) == 2637
def field_4 := digits (of 3) == 33
def field_5 := digits2 (of 3) (of 7) == 3348
def way_1 := ways (of 3) .a == 4 && ways (of 3) .b == 5 && ways (of 3) (.c 5) == 23
def way_2 := ways' (of 3) .a == 321 && ways' (of 3) .b == 328 && ways' (of 3) (.c 9) == 309
def way_3 := again (of 3) .a == 4 && again (of 3) .b == 37 && again (of 3) (.c 1) == 41
def way_4 := ways (of 3) .b == 4
def rule_1 := handed succs 3 == 54
def rule_2 := handed pick 2 == 8
noncomputable section
axiom all : ∀ α β : Type, α = β
axiom each : ∀ α : Type, α = α
def same (α β : Type) : Bool := Eq.rec (motive := fun _ _ => Bool) true (all α β)
def itself (α : Type) : Bool := Eq.rec (motive := fun _ _ => Bool) true (each α)
def lists (γ δ : Type) := same (List γ) (List δ)
def other (γ : Type) := same (List γ) (Option γ)
theorem byZero (x : Nat) : x + 0 = x + 0 := rfl
axiom zeros : ∀ x y : Nat, HEq (byZero x) (byZero y)
def proofs (x y : Nat) : Bool := HEq.rec (motive := fun _ _ => Bool) true (zeros x y)
def nested (x y : Nat) : Bool := if h : x = y then (if h' : y = x then Eq.rec (motive := fun _ _ => Bool) true (h.trans h') else false) else true
def cast (x y : Nat) (v : Fin x) : Nat := if h : x = y then (h ▸ v : Fin y).val else 100
def Said : Prop := (0 : Nat) = 0
theorem said : Said := rfl
theorem said' : Said := rfl
axiom saids : ∀ f : Said → Said, f said = said'
def type_1 := same Nat Nat
def type_2 := same Nat Int
def type_3 := lists Nat Nat
def type_4 := lists Nat Int
def type_5 := other Nat
def type_6 := (fun γ => itself (List γ)) Nat
def proof_1 := proofs 1 1
def proof_2 := proofs 1 2
def proof_3 := (fun n => proofs (n + 1) (1 + n)) 3
def proof_4 : Bool := Eq.rec (motive := fun _ _ => Bool) true (saids id)
def if_1 := nested 4 4 && nested 4 5
def if_2 := cast 5 5 3 == 3 && cast 5 6 3 == 100
def if_3 := cast 5 5 3 == 100
end
end Known
#say Closed.Known

/-! ## Functions too large for one piece of code: terms that share parts, long chains, types of many constructors, matches inside each other -/
namespace Large
inductive P | leaf (n : Nat) | two (a b : P) | three (a : P) (n : Nat) (b : P)
def P.left : P → Nat
  | leaf n => n
  | two a _ => a.left
  | three a n _ => a.left + n
def P.right : P → Nat
  | leaf n => n
  | two _ b => b.right
  | three _ n b => b.right * 2 + n
run_meta do
  for (name, n) in [(`d9, 9), (`d13, 13), (`d30, 30)] do
    let (x, y) := (mkBVar 1, mkBVar 0)
    let mut t := mkApp (mkConst ``P.leaf) x
    let mut s := mkApp (mkConst ``P.leaf) y
    for i in [0:n] do (t, s) := (mkApp2 (mkConst ``P.two) t s, mkApp3 (mkConst ``P.three) s (if i % 3 == 0 then x else y) t)
    let v := mkLambda `x .default (mkConst ``Nat) (mkLambda `y .default (mkConst ``Nat) (mkApp2 (mkConst ``P.two) t s))
    let type ← mkArrow (mkConst ``Nat) (← mkArrow (mkConst ``Nat) (mkConst ``P))
    addDecl <| .defnDecl { name := `Closed.Large ++ name, levelParams := [], type, value := v, hints := .regular 1, safety := .safe }
  let add := mkConst ``Nat.add
  let type ← mkArrow (mkConst ``Nat) (← mkArrow (mkConst ``Nat) (mkConst ``Nat))
  let two (b : Expr) := mkLambda `x .default (mkConst ``Nat) (mkLambda `y .default (mkConst ``Nat) b)
  let mut t := mkBVar 1
  for i in [0:300] do t := mkApp2 add t (if i % 2 == 0 then mkBVar 0 else mkApp2 add (mkBVar 1) (mkRawNatLit i))
  addDecl <| .defnDecl { name := `Closed.Large.sum300, levelParams := [], type, value := two t, hints := .regular 1, safety := .safe }
  let mut b := mkBVar 0
  for _ in [0:300] do b := .letE `z (mkConst ``Nat) (mkApp2 (mkConst ``Nat.mod) (mkApp2 add (mkBVar 0) (mkBVar 1)) (mkRawNatLit 1000003)) b false
  addDecl <| .defnDecl { name := `Closed.Large.lets, levelParams := [], type, value := two b, hints := .regular 1, safety := .safe }
def eat : Nat → Nat → Nat → Nat
  | 0, _, b => b
  | n + 1, a, b => eat n b ((b + a) % 1000003)
set_option hygiene false in
macro "mkE" t:ident n:num : command => do
  let ids := (List.range n.getNat).map fun i => mkIdent (Name.mkSimple s!"c{i}")
  `(inductive $t where $[| $(ids.toArray):ident]*)
mkE E30 30
mkE E300 300
def E30.n : E30 → Nat | .c0 => 7 | .c13 => 13 | .c29 => 29 | .c28 => 281 | _ => 1
def E300.n : E300 → Nat | .c0 => 7 | .c13 => 13 | .c299 => 299 | .c298 => 2981 | _ => 1
def pair (a b : E30) : Nat :=
  match a, b with | .c1, .c2 => 12 | .c2, .c1 => 21 | .c29, x => 100 + x.n | x, .c29 => 200 + x.n | _, _ => 0
def deep : List Bool → Nat
  | [true, false, true, false, true, false, true, false, true, false] => 1
  | [true, false, true, false, true, false, true, false, true, true] => 2
  | [true, false, true, false, true, false, true, true, _, _] => 3
  | [false, a, b, c, d, e, f, g, h, i] => (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) + (if d then 8 else 0) + (if e then 16 else 0)
    + (if f then 32 else 0) + (if g then 64 else 0) + (if h then 128 else 0) + (if i then 256 else 0)
  | [_, _] => 5
  | _ => 6
def alt (b : Bool) : Nat → List Bool | 0 => [] | n + 1 => b :: alt (!b) n
noncomputable section
def shared_1 := (d9 3 4).left == (d9 3 4).left && (d9 3 4).right > 7
def shared_2 := (d13 5 6).right % 1000 == ((d13 5 6).right + 1000) % 1000
def shared_3 := (d30 1 2).left + (d30 1 2).right > 100
def shared_4 := (d30 1 2).left == (d30 2 1).left
def chain_1 := sum300 1 2 == 1 + 150 * 2 + 150 * 1 + 22500
def chain_2 := sum300 1 2 == 1 + 150 * 2 + 150 * 1 + 22501
def chain_3 := lets 0 1 == eat 300 0 1
def chain_4 := lets 1 0 == lets 0 1
def many_1 := E30.c29.n == 29 && E30.c28.n == 281 && E30.c0.n == 7 && E30.c13.n == 13 && E30.c14.n == 1
def many_2 := E300.c299.n == 299 && E300.c298.n == 2981 && E300.c0.n == 7 && E300.c13.n == 13 && E300.c200.n == 1
def many_3 := pair .c1 .c2 == 12 && pair .c2 .c1 == 21 && pair .c29 .c28 == 381 && pair .c0 .c29 == 207 && pair .c29 .c29 == 129 && pair .c3 .c4 == 0
def many_4 := pair .c2 .c2 == 21
def deep_1 := deep (alt true 10) == 1 && deep (alt true 9) == 6 && deep (alt true 2) == 5 && deep (alt false 10) == 341
def deep_2 := deep [true, false, true, false, true, false, true, false, true, true] == 2
def deep_3 := deep [true, false, true, false, true, false, true, true, true, true] == 1
end
end Large
#say Closed.Large
end Closed
