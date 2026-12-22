import Lean
/-!
spec 023 FR96: a number the user writes acts as in Lean whatever its size: past 32 bits, past Lean's boxed numbers
(2^63) and past 64 bits. Read as a machine number, `synthInstance.maxSize` of 2^63 ended the process, other options
of 2^63 and more had their defaults, an instance of priority 2^32 came after one of priority 1000, and
`rotate_left` and `conv => arg` went by a rest of the number.
-/

/-! Options -/

set_option synthInstance.maxSize 9223372036854775808 in
#synth Monad (StateT Nat (ExceptT String IO))
set_option synthInstance.maxSize 18446744073709551617 in
example (a b : Nat) : a + b = b + a := by simp [Nat.add_comm]
set_option synthInstance.maxHeartbeats 18446744073709551616 in
#synth DecidableEq (Nat × List Nat)
set_option maxSynthPendingDepth 4294967296 in
#synth Inhabited (Nat × Nat)

set_option exponentiation.threshold 9223372036854775808 in
example : 2 ^ 300 % 7 = 1 := by simp
set_option exponentiation.threshold 18446744073709551617 in
example : 2 ^ 300 = 2 ^ 299 * 2 := by decide

set_option match.maxCounterExamples 9223372036854775808 in
def missing : Nat → Nat → Nat → Bool
  | 0, 0, 1 => true
  | 1, 1, 2 => false
  | 2, 3, 4 => true

def f : Nat → Nat
  | 0 => 0
  | n + 1 => f n + 1
set_option diagnostics true in
set_option diagnostics.threshold 9223372036854775808 in
theorem quiet : f 30 = 30 := by decide

@[inline] def twice (n : Nat) : Nat := n + n
set_option trace.Compiler.result true in
set_option compiler.small 9223372036854775808 in
def useTwice (n : Nat) : Nat := twice (twice n)

set_option maxRecDepth 4294967300 in
example : f 20 = 20 := by decide
set_option maxRecDepth 18446744073709551617 in
example (a b : Nat) (h : a = b) : f a = f b := by simp [h]

set_option maxUniverseOffset 9223372036854775808 in
#check Type 35
set_option format.width 9223372036854775808 in
#eval List.range 60
set_option pp.maxSteps 18446744073709551616 in
#check fun (a b c d : Nat) => a + b + c + d

/-! Priorities: which instance is tried first, which simp theorem -/

class C (α : Type) where
  x : Nat
section
local instance (priority := 4294967296) c1 : C Nat := ⟨1⟩
local instance c2 : C Nat := ⟨2⟩
#eval C.x Nat
local instance (priority := 4294967297) c3 : C Nat := ⟨3⟩
#eval C.x Nat
local instance (priority := 18446744073709551616) c4 : C Nat := ⟨4⟩
local instance (priority := 18446744073709551615) c5 : C Nat := ⟨5⟩
#eval C.x Nat
local instance (priority := 18446744073709551618) c6 : C Nat := ⟨6⟩
local instance (priority := 18446744073709551617) c7 : C Nat := ⟨7⟩
#eval C.x Nat
end

def g (n : Nat) : Nat := n
theorem g1 (n : Nat) : g n = n := rfl
theorem g2 (n : Nat) : g n = n + 0 := rfl
section
attribute [local simp 18446744073709551617] g2
attribute [local simp 18446744073709551616] g1
set_option trace.Meta.Tactic.simp.rewrite true in
example (n : Nat) : g n = n := by simp
end
section
attribute [local simp 18446744073709551616] g2
attribute [local simp 18446744073709551617] g1
set_option trace.Meta.Tactic.simp.rewrite true in
example (n : Nat) : g n = n := by simp
end

/-! Numbers in tactics -/

example : True ∧ 2 = 2 ∧ 1 = 1 := by
  refine ⟨?a, ?b, ?c⟩
  rotate_left 18446744073709551616
  skip
example : True ∧ 2 = 2 ∧ 1 = 1 := by
  refine ⟨?a, ?b, ?c⟩
  rotate_right 9223372036854775809
  skip

example (a b : Nat) : a + b = b + a := by
  conv => arg 9223372036854775808
example (a b : Nat) : a + b = b + a := by
  conv => arg @9223372036854775808
example (a b : Nat) : a + b = b + a := by
  conv => arg -18446744073709551616
example (a b : Nat) : a + b = b + a := by
  conv => enter [1, 18446744073709551617]
example (a b : Nat) : a + a + b = b + a + a := by
  conv => pattern (occs := 9223372036854775808) a
example (a b : Nat) : a + a + b = b + a + a := by
  conv => pattern (occs := 1 18446744073709551617) a

/-! Precedences -/

infixl:9223372036854775807 " +++ " => Nat.add
#check 1 +++ 2
infixr:18446744073709551615 " *** " => Nat.mul
#check 1 *** 2

/-! The position of a subterm is a number too, past 64 bits from 32 levels down. -/

open Lean Meta PrettyPrinter in
set_option trace.pp.analyze.annotate true in
#eval show MetaM Unit from do
  let nat := mkConst ``Nat
  let mut e := Expr.lam `x nat (.bvar 0) .default
  for _ in [0 : 40] do
    e := mkApp2 (mkConst ``id [1]) (← mkArrow nat nat) e
  discard <| Delaborator.topDownAnalyze e
