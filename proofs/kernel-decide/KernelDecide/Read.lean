import KernelDecide.CheckCode
import Std.Data.HashMap
/-!
# A program that was written down

What the kernel's test writes: the terms, the environment that the maker asked, and the program after the run. Everything is put into tables; the tables are the environment and the program
that the proof speaks of, and each function's code is held against its term.
-/
open Std
namespace Rules

structure File where
  question : String := ""
  /-- The number of the term that was asked about. -/
  asked : Nat := 0
  ended : String := ""
  nodes : Array Node := #[]
  names : Array String := #[]
  /-- 0: nobody knows that it's 0; 1: it's 0 whatever its parameters are; 2: it's 0 as it stands. -/
  zeros : Array Nat := #[]
  prelude_ : Array Nat := #[]
  /-- Whether `Nat` is Lean's own, by the kernel's word: only then `Nat.zero` and `Nat.succ` are numbers'. -/
  leansNat : Bool := false
  /-- Whether the kernel has checked itself all that the question rests on: only then the machine goes by types. -/
  grounded : Bool := false
  /-- Where the declaration stands that was checked, and each constant that the maker was given. -/
  place : Option Nat := none
  places : List (Nat × Option Nat) := []
  /-- The constants that the maker was given, by their names. -/
  given : List Nat := []
  /-- The operations on numbers, by their names. -/
  ops : HashMap Nat String := {}
  texts : HashMap Nat Nat := {}
  infos : HashMap Nat Const_ := {}
  types : HashMap (Nat × Nat) Nat := {}
  values : HashMap (Nat × Nat) Nat := {}
  sides : HashMap (Nat × Nat × Nat) Nat := {}
  cons : Array (Nat × Nat) := #[]
  /-- The closed terms, and their looks as they're written. -/
  terms : Array (Nat × List String) := #[]
  /-- The functions: how many variables, where the code begins, what each is. -/
  funs : Array (Nat × Option Nat × (Nat × Nat × Nat ⊕ Nat × List Nat × Nat)) := #[]
  code : Array (List String) := #[]

def num (s : String) : Nat := s.toNat?.getD 0
def nums (l : List String) : List Nat := (l.filter (· ≠ "")).map num

def rulesOf : List Nat → List (Nat × Nat) × List Nat
  | d :: nf :: e :: r => let (a, b) := rulesOf r; ((d, nf) :: a, e :: b)
  | _ => ([], [])

/-- A name behind the one with this number. -/
def File.behindName (f : File) (p : String) (n : String) : String := match (f.names[num p]?).getD "" with
  | "" => n
  | p => p ++ "." ++ n

/-- One line. (`U`, a list of levels, and `S`, a text, are for official Lean, which is asked about the question itself, `Questions.lean`.) -/
def File.line (f : File) (l : String) : File := match l.splitOn " " with
  | "q" :: e :: q => { f with question := " ".intercalate q, ended := e }
  | ["P", n] => { f with place := n.toNat? }
  | ["h", c, n] => { f with places := (num c, n.toNat?) :: f.places }
  | ["Q", e] => { f with asked := num e }
  | ["n", "a"] => { f with names := f.names.push "" }
  | "n" :: "s" :: p :: cs => { f with names := f.names.push (f.behindName p (String.ofList ((nums cs).map Char.ofNat))) }
  | ["n", "i", p, i] => { f with names := f.names.push (f.behindName p i) }
  | "u" :: z :: _ => { f with zeros := f.zeros.push (num z) }
  | "k" :: r => { f with prelude_ := (nums r).toArray }
  | ["N", y] => { f with leansNat := y = "1" }
  | ["G", y] => { f with grounded := y = "1" }
  | ["o", n, op] => { f with ops := f.ops.insert (num n) op }
  | ["T", s, e] => { f with texts := f.texts.insert (num s) (num e) }
  | "e" :: k :: r =>
    let n : Node := match k, nums r with
      | "b", [i] => .bvar i
      | "s", [i] => .sort i
      | "c", [c, l] => .const c l
      | "a", [a, b] => .app a b
      | "l", [a, b] => .lam a b
      | "p", [a, b] => .pi a b
      | "z", [a, b, c] => .letE a b c
      | "n", [n] => .num n
      | "t", [s] => .str s
      | "d", [m, x] => .data m x
      | "j", [s, i, x] => .proj s i x
      | _, _ => .sort 0
    { f with nodes := f.nodes.push n }
  | "i" :: c :: ty :: k :: r =>
    let kind : Kind_ := match k, nums r with
      | "I", cs => .induct cs
      | "C", [i, x, p, n] => .ctor i x p n
      | "R", p :: m :: mi :: ix :: k :: of :: rs => let (rules, sides) := rulesOf rs; .recursor { params := p, motives := m, minors := mi, indices := ix, k := k = 1, of, rules } sides
      | "D", [v, a] => .defn v (a = 1)
      | "T", _ => .thm
      | "A", _ => .axiom_
      | "X", _ => .quot
      | _, _ => .other
    { f with infos := f.infos.insert (num c) { kind, type := num ty }, given := num c :: f.given }
  | ["y", c, l, t] => { f with types := f.types.insert (num c, num l) (num t) }
  | ["v", c, l, t] => { f with values := f.values.insert (num c, num l) (num t) }
  | ["r", c, j, l, t] => { f with sides := f.sides.insert (num c, num j, num l) (num t) }
  | ["K", n, e] => { f with cons := f.cons.push (num n, num e) }
  | "t" :: e :: look => { f with terms := f.terms.push (num e, look) }
  | "f" :: vars :: "c" :: n :: l :: p :: at_ :: _ => { f with funs := f.funs.push (num vars, at_.toNat?, .inl (num n, num l, num p)) }
  | "f" :: vars :: "t" :: e :: lams :: at_ :: ns => { f with funs := f.funs.push (num vars, at_.toNat?, .inr (num e, nums ns, num lams)) }
  | "x" :: r => { f with code := f.code.push r }
  | _ => f

/-! ## The program -/

def File.wordOf (f : File) (s : String) : Word := match s.toList with
  | 'n' :: r => .num (num (String.ofList r))
  | 'i' :: r => .idle (num (String.ofList r))
  | 'c' :: r =>
    let c := num (String.ofList r)
    let (n, e) := (f.cons[c]?).getD (0, 0)
    -- (the closed term that this constructor is, by the number behind those that the maker has)
    .con0 (f.terms.size + 1 + c + 0 * e) n
  | _ => .hole

def waysIn : List Nat → List (Nat × Nat × Nat)
  | d :: to :: n :: r => (d, to, n) :: waysIn r
  | _ => []

def File.insOf (f : File) (r : List String) : Ins Nat String :=
  let conOf := fun c => ((f.cons[num c]?).getD (0, 0)).1
  match r with
  | ["w", x, w] => .word (num x) (f.wordOf w)
  | ["k", x, k] => .closed (num x) (num k)
  | "c" :: x :: c :: xs => .con (num x) (conOf c) (nums xs)
  | "f" :: x :: g :: xs => .closure (num x) (num g) (nums xs)
  | "l" :: x :: g :: xs => .later (num x) (num g) (nums xs)
  | "C" :: x :: g :: xs => .call (num x) (num g) (nums xs)
  | "A" :: x :: y :: xs => .apply (num x) (num y) (nums xs)
  | ["o", x, o, y, z] => .op (num x) o (num y) (num z)
  | ["p", x, y, s, i] => .proj (num x) (num y) (num s) (num i)
  | "m" :: x :: fields :: ws => .case (num x) (waysIn (nums ws)) (num fields)
  | ["n", x, z, b] => .nat (num x) (num z) (num b)
  | ["T", x, y, other] => .twin (num x) (num y) (num other)
  | ["s", x, y] => .same (num x) (num y)
  | ["r", x] => .ret (num x)
  | "g" :: g :: xs => .goes (num g) (nums xs)
  | "G" :: y :: xs => .gives (num y) (nums xs)
  | _ => .leave

def File.lookOf (f : File) : List String → Option (Look Nat)
  | "n" :: n :: _ => some (.number (num n))
  | "f" :: g :: _ => some (.closure (num g))
  | "i" :: g :: _ => some (.is (num g))
  | "c" :: c :: its => some (.con ((f.cons[num c]?).getD (0, 0)).1 ((its.filter (· ≠ "")).map fun s => match s.toList with
      | 't' :: r => .inr (num (String.ofList r))
      | _ => .inl (f.wordOf s)))
  | _ => none

/-- A constant that the maker was given and that doesn't stand before the declaration that was checked, or of which nobody says where it stands, if there's one: a theorem or a safe definition
may name none of these. -/
def File.behind (f : File) : Option Nat := match f.place with
  | none => some 0
  | some p => ((f.places.find? fun (_, k) => match k with | some k => decide (p ≤ k) | none => true).map (·.1)).or (f.given.find? fun c => !f.places.any (·.1 == c))

def readFile (text : String) : File := (text.splitOn "\n").foldl File.line {}

end Rules
