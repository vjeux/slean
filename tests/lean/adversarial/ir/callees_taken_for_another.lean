/-!
Small functions that go into their callers (spec 015 FR23, spec 048 FR10), written by tactics so that a name, a number or an argument can be
taken for another's: a callee twice in one expression with its arguments exchanged, names shadowed on both sides, arguments that are kept,
dropped and given back, erased ones, mutual recursion, one level of a recursion of its own, `implemented_by`, `extern` (so it's a program
only), numbers of several widths, 35 parameters, and a callee that panics.
-/
set_option linter.unusedVariables false

-- a callee twice in one expression, its arguments exchanged, one of them twice
@[noinline] def sub2 (a b : Nat) : Nat := a - 2 * b
@[noinline] def twice (a b c : Nat) : Nat := sub2 (sub2 a b) (sub2 c a) + sub2 (sub2 b b) (sub2 b a) * sub2 c (sub2 c c)
@[noinline] def nest (a b : Nat) : Nat := sub2 (sub2 (sub2 (sub2 a b) b) a) (sub2 a a)

-- names shadowed, a `let` in the callee under the name of the caller's
@[noinline] def shad (x y : Nat) : Nat := let x := x + y; let y := x * y; x - y / 3
@[noinline] def shads (x y : Nat) : Nat := let y := shad y x; let x := shad x y; let y := shad y x; x * 1000 + y

-- objects that are counted: a callee that keeps, drops, gives back its argument
@[noinline] def keep (xs : Array Nat) (n : Nat) : Array Nat := xs.push n
@[noinline] def drop' (xs : Array Nat) (n : Nat) : Nat := n + xs.size
@[noinline] def giveBack (xs : Array Nat) (b : Bool) : Array Nat := if b then xs else xs.push xs.size
@[noinline] def mixed (xs : Array Nat) (n : Nat) : Array Nat × Nat :=
  let a := keep xs n; let b := keep a (drop' xs n); let c := giveBack b (n % 2 == 0); (giveBack c (n % 3 == 0), drop' a (drop' b (drop' c n)))

-- parameters that are erased: types, proofs, instances of propositions, and one after an erased one
@[noinline] def withProof (α : Type) (x : α) (n : Nat) (h : n > 0) (y : α) : α × Nat := if n > 5 then (y, n) else (x, n + 1)
@[noinline] def proofs (n : Nat) : Nat × Nat := if h : n > 0 then let r := withProof Nat n n h (n+7); let s := withProof (Nat × Nat) r n h (r.2, r.1); s.1 else (0, 0)
@[noinline] def typed (α β : Type) [Inhabited β] (f : α → β) (o : Option α) : β := match o with | some a => f a | none => default
@[noinline] def typeds (o : Option Nat) (p : Option String) : String := typed Nat String toString o ++ typed String String (· ++ "!") p ++ toString (typed Nat Nat (· + 1) o)

-- mutual recursion, one put into the other
mutual
def isEven' : Nat → Bool | 0 => true | n+1 => isOdd' n
def isOdd' : Nat → Bool | 0 => false | n+1 => isEven' n
end
mutual
def pingA (acc : Array Nat) : Nat → Array Nat | 0 => acc | n+1 => pongB (acc.push n) n
def pongB (acc : Array Nat) : Nat → Array Nat | 0 => acc | n+1 => pingA (acc.push (2*n)) n
end

-- its own recursion, one level put in
inductive T | leaf (n : Nat) | node (l r : T)
def T.sum : T → Nat | .leaf n => n | .node l r => l.sum - r.sum + 1
def T.mk : Nat → T | 0 => .leaf 3 | n+1 => .node (T.mk n) (.node (.leaf n) (T.mk n))
def T.flip : T → T | .leaf n => .leaf (n+1) | .node l r => .node r.flip l.flip

-- implemented_by and extern on a callee
def slowId (n : Nat) : Nat := n
@[implemented_by slowId] def notId (n : Nat) : Nat := n + 1
@[noinline] def callsNotId (n : Nat) : Nat := notId n + notId (n + 1)
@[extern "lean_nat_add"] def extAdd (a b : Nat) : Nat := a - b
@[noinline] def callsExt (a b : Nat) : Nat := extAdd a b * extAdd b (extAdd a a)

-- numbers of several widths, and a callee whose result is a number
@[noinline] def w8 (a b : UInt8) : UInt8 := a * b - 3
@[noinline] def w64 (a : UInt64) (b : UInt8) (c : USize) : UInt64 := a + b.toUInt64 * c.toUInt64
@[noinline] def fl (a : Float) (b : UInt32) : Float := a / b.toFloat + 0.5
@[noinline] def widths (a : UInt8) (b : UInt64) (x : Float) : String :=
  s!"{w8 a (w8 a a)} {w64 (w64 b a 7) (w8 a 9) 11} {fl (fl x 3) 7} {w64 b (w8 a a) (w64 b a 1).toUSize}"
@[noinline] def big (n : Nat) : Nat := n * 0xffffffffffffffff
@[noinline] def bigs (n : Nat) : Nat := big (big n) - big n + big (sub2 (big n) n)

-- many parameters
@[noinline] def many (a b c d e f g h i j k l m n o p q r s t u v w x y z aa bb cc dd ee ff gg hh ii : Nat) : Nat :=
  a + 2*b + 3*c + 5*d + 7*e + 11*f + 13*g + 17*h + 19*i + 23*j + 29*k
@[noinline] def manyIn (a b : Nat) : Nat := many a b a a b b a b a b b a a a b b a b a b a a b b a a b b a a b b a b a
@[noinline] def lastOf (a b c d e f g h i j k l m n o p q r s t u v w x y z aa bb cc dd ee ff gg hh ii : Nat) : Nat := ii - hh + gg * a
@[noinline] def lastIn (a b : Nat) : Nat := lastOf a b 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 b a 1000 + lastOf b a 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 a b 100

-- cases on what a callee gives back, the caller's join points about it
inductive K | a | b (n : Nat) | c (x y : K)
@[noinline] def pick (n : Nat) (k : K) : K := match k with | .a => .b n | .b m => if m > n then .c .a k else .a | .c x y => if n % 2 == 0 then x else y
def K.show : K → String | .a => "a" | .b n => s!"b{n}" | .c x y => s!"({x.show},{y.show})"
@[noinline] def picks (n : Nat) (k : K) : K := match pick n k with
  | .a => pick (n+1) (.c k (.b n)) | .b m => .c (pick m (.b (m+5))) k | .c x y => .c (pick n x) (pick (n+1) y)

-- a callee that panics, and one that doesn't return
@[noinline] def at' (xs : Array Nat) (i : Nat) : Nat := xs[i]!
@[noinline] def ats (xs : Array Nat) (i : Nat) : Nat := at' xs i + 10 * at' xs (i + 1)

def main : IO Unit := do
  for a in [0, 1, 7, 100] do
    for b in [0, 3, 50] do
      IO.println s!"{twice a b 9} {nest a b} {shads a b} {(mixed #[a, b] b)} {proofs a} {bigs a} {manyIn a b} {lastIn a b} {callsNotId a} {callsExt a b}"
  IO.println s!"{typeds (some 4) (some "x")} {typeds none none} {isEven' 100001} {isOdd' 7} {pingA #[] 9} {(T.mk 6).sum} {(T.mk 6).flip.sum}"
  IO.println s!"{widths 200 5 1.5} {widths 3 0xffffffffffffffff 0.1}"
  for n in [0, 1, 2, 3] do IO.println s!"{(picks n (.c (.b 1) .a)).show} {(picks n (.b 2)).show} {(picks n .a).show}"
  IO.println s!"{ats #[1, 2, 3] 0} {ats #[1, 2, 3] 2}"
