/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): `match`. The compiled matcher's type and
alternatives, its splitters and equations, and the errors: overlapping and redundant patterns,
literals of every kind, dependent motives, inaccessible patterns, named patterns and equations,
discriminants generalized or not, `nomatch`/`nofun`, patterns by `@[match_pattern]`, structures and
anonymous constructors, arrays, `fun` alternatives, and the order in which cases are missing.
-/

set_option pp.mvars false

/-! Overlap, redundancy and missing cases. -/

def overlap : Nat → Nat → Nat
  | 0, _ => 0 | _, 0 => 1 | n + 1, m + 1 => n + m
#print overlap
#check @overlap.match_1
#print overlap.match_1
#check @overlap.match_1.splitter
theorem overlap_split (a b : Nat) : overlap a b ≤ a + b + 1 := by
  unfold overlap; split <;> omega
def redundant : Nat → Nat | 0 => 0 | n => n | 5 => 5
def redundantLater : Bool → Bool → Nat | true, _ => 0 | _, true => 1 | false, false => 2 | false, true => 3
def missing1 : Nat → Nat → Bool → Nat | 0, 0, true => 0 | _ + 1, _, false => 1
def missing2 : Option (Option Nat) → List Nat → Nat | none, [] => 0 | some (some 0), _ => 1 | _, [_] => 2
def missing3 (x : Nat × Bool × Option Nat) : Nat := match x with | (0, true, none) => 0 | (_, false, _) => 1
def missingLit (n : Nat) (s : String) (c : Char) : Nat := match n, s, c with | 3, "a", 'b' => 0
def lits : Nat → String → Char → Nat | 3, "a", 'b' => 0 | 100000, "é", '\n' => 1 | _, _, _ => 2
#eval (lits 3 "a" 'b', lits 100000 "é" '\n', lits 100001 "é" '\n')
#check @lits.match_1
def fins : Fin 3 → Nat | 0 => 10 | 1 => 11 | 2 => 12
def finsMissing : Fin 3 → Nat | 0 => 10 | 2 => 12
def bits (b : BitVec 4) : Nat := match b with | 0#4 => 0 | 15#4 => 1 | _ => 2
def ints : Int → Nat | 0 => 0 | 5 => 1 | -3 => 2 | .ofNat n => n | .negSucc n => n + 100
#eval [ints 0, ints 5, ints (-3), ints 7, ints (-1)]
def uints : UInt8 → Nat | 0 => 0 | 255 => 1 | _ => 2
def offsets : Nat → Nat | 0 => 0 | 1 => 1 | n + 2 => n
def offsetGap : Nat → Nat | 0 => 0 | n + 2 => n
def bigOffset : Nat → Nat | n + 40 => n | _ => 1000
#eval (bigOffset 39, bigOffset 40, bigOffset 45)

/-! Dependent types and motives. -/

inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons : α → Vec α n → Vec α (n + 1)
namespace Vec
def head : Vec α (n + 1) → α | cons a _ => a
def tail : Vec α (n + 1) → Vec α n | cons _ v => v
def zip : Vec α n → Vec β n → Vec (α × β) n
  | nil, nil => nil | cons a v, cons b w => cons (a, b) (zip v w)
def last : {n : Nat} → Vec α (n + 1) → α | 0, cons a nil => a | _ + 1, cons _ v => last v
def noWay (v : Vec α 0) (h : v ≠ nil) : False := match v with | nil => h rfl
def lengthTwo : Vec α 2 → α × α | cons a (cons b nil) => (a, b)
def inaccessible : (n : Nat) → Vec α n → Nat | .(0), nil => 0 | .(n + 1), @cons _ n _ _ => n
def named : Vec α n → Nat | v@(cons _ w@(cons _ _)) => (match v with | cons _ _ => 1) + (match w with | cons _ _ => 1) | _ => 0
#print head
#check @zip.match_1
#check @last.match_1
#print inaccessible
end Vec
def castMotive (n : Nat) (h : n = 0) : Fin (n + 1) := match n, h with | 0, rfl => 0
def byRfl {a b : Nat} : a = b → b = a | rfl => rfl
def byHEq {α β : Type} {a : α} {b : β} : HEq a b → α = β | .rfl => rfl
def refine1 (n : Nat) (h : n > 0) : Nat := match n with | 0 => absurd h (by decide) | k + 1 => k
def refine2 (n : Nat) (h : n > 0) : Nat := match n, h with | k + 1, _ => k
def refine3 (n : Nat) (h : n > 0) : Nat := match h' : n with | 0 => by subst h'; omega | k + 1 => k
def refine4 (n : Nat) (h : n > 0) : Nat := match (generalizing := false) n with | 0 => absurd h (by decide) | k + 1 => k
def refine5 (n : Nat) : n = n := match n with | 0 => rfl | k + 1 => rfl
def motiveGiven (n : Nat) : Fin (n + 1) := match (motive := ∀ n, Fin (n + 1)) n with | 0 => 0 | k + 1 => k.succ.toFin
def motiveGiven' (n : Nat) : Fin (n + 1) := match (motive := (n : Nat) → Fin (n + 1)) n with | 0 => 0 | k + 1 => Fin.last (k + 1)
def discrTypes (b : Bool) (x : if b then Nat else String) : Nat := match b, x with | true, x => x | false, s => s.length
def withEq (xs : List Nat) : xs.length = xs.length := match h : xs, h2 : xs.length with | [], n => rfl | x :: ys, 0 => rfl | x :: ys, n + 1 => rfl

/-! What a pattern may hold. -/

@[match_pattern] def two : Nat := 2
@[match_pattern] def succ2 (n : Nat) : Nat := n + 2
@[match_pattern] abbrev Pt.mk' (x y : Nat) := (x, y)
def usesTwo : Nat → Nat | two => 0 | _ => 1
def usesSucc2 : Nat → Nat | succ2 n => n | _ => 100
#eval (usesTwo 2, usesTwo 3, usesSucc2 5, usesSucc2 1)
def notPattern (n : Nat) : Nat := n + 2
def badPattern : Nat → Nat | notPattern n => n | _ => 1
def constantPattern : Nat → Nat | Nat.zero => 0 | .succ n => n
structure S where (a b : Nat) (c : Bool := true)
def byStruct : S → Nat | { a := 0, b, .. } => b | { a, c := true, .. } => a | ⟨a, b, false⟩ => a + b
#eval [byStruct ⟨0, 5, false⟩, byStruct { a := 3, b := 4 }, byStruct ⟨3, 4, false⟩]
def byArray : Array Nat → Nat | #[] => 0 | #[a] => a | #[a, b] => a + b | xs => xs.size
#eval [byArray #[], byArray #[5], byArray #[5, 6], byArray #[1, 2, 3]]
def byList : List Nat → Nat | [] => 0 | [a, b] => a + b | a :: 5 :: _ => a | _ => 1
def binderNames (p : Nat × Nat) : Nat := match p with | (x, y) => x + y
def shadowing (x : Nat) : Nat := match x with | 0 => 1 | x + 1 => x
def twice (p : Nat × Nat) : Nat := match p with | (x, x) => x
def asPattern : List Nat → List Nat | all@(x :: _) => x :: all | all => all
def altsShare : Nat → Nat | 0 | 1 => 10 | 2 | 3 => 20 | n => n
def altsBind : Nat ⊕ Nat → Nat | .inl n | .inr n => n
def altsBindBad : Nat ⊕ Bool → Nat | .inl n | .inr n => 0
#print altsShare
def dotIdent (x : Except String Nat) : Nat := match x with | .ok n => n | .error e => e.length
def dotUnknown (x : Except String Nat) : Nat := match x with | .fine n => n | _ => 0
def typeAscription (x : Nat) : Nat := match (x : Nat) with | (0 : Nat) => 0 | (n : Nat) => n
def withNumeralType (x : Nat) := match x with | (0 : Int) => 0 | _ => 1
def noAlts (h : False) : Nat := nomatch h
def noAlts2 (h : 1 = 2) (n : Nat) : n = 5 := nomatch h
def noFun : 1 = 2 → Nat := nofun
def noAltsBad (n : Nat) : Nat := nomatch n
def emptyMatch (h : False) : Nat := match h with.
def funAlts : Nat → Nat → Nat := fun | 0, y => y | x + 1, y => x + y
def tooFew : Nat → Nat → Nat | 0 => 1
def tooMany : Nat → Nat | 0, 1 => 1
def mixed : Nat → Nat | 0 => 1 | _, _ => 2

/-! `match` in terms: expected types, `if let`, `let` patterns, several discriminants. -/

#check fun (x : Nat) => match x with | 0 => "a" | _ => "b"
#check fun (x : Option Nat) => if let some y := x then y else 0
#check fun (x : Option Nat) => if let some (y + 1) := x then y else 0
#check fun (p : Nat × Nat × Nat) => let (a, b, c) := p; a + b + c
#check fun (p : Nat × Nat) => let ⟨a, b⟩ := p; a + b
#check fun (p : { n : Nat // n > 1 }) => let ⟨a, h⟩ := p; (⟨a, h⟩ : { n : Nat // n > 1 })
#check fun (h : ∃ n : Nat, n > 1) => match h with | ⟨n, hn⟩ => (⟨n, hn⟩ : ∃ m, m > 1)
#check fun (h : ∃ n : Nat, n > 1) => (match h with | ⟨n, hn⟩ => n : Nat)
example (h : p ∧ q ∨ q ∧ p) : q := match h with | .inl ⟨_, hq⟩ | .inr ⟨hq, _⟩ => hq
example : (match 3 with | 0 => 1 | n + 1 => n) = 2 := rfl
example (x : Nat) : (match x with | 0 => 1 | n + 1 => n + 1) > 0 := by split <;> simp
example (x y : Nat) (h : (match x, y with | 0, 0 => 1 | _, _ => 0) = 1) : x = 0 := by split at h; rfl; contradiction
theorem overlap_eq1 : overlap 0 n = 0 := by simp [overlap]
theorem overlap_eq2 (h : m ≠ 0) : overlap m 0 = 1 := by cases m; contradiction; simp [overlap]
#check @overlap.eq_1
#check @overlap.eq_2
#check @overlap.eq_3
#check @overlap.eq_def
#check @byList.eq_4
