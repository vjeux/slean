/-!
Adversarial elaborator test (spec 040 FR92, spec 023 FR1): what follows an error. After each wrong
declaration or command the file goes on, and what the wrong one leaves behind, a constant with `sorry`,
none at all, a namespace still open, an attribute that was not applied, a message once or twice,
is what the next lines find. Then `#guard_msgs` in all its forms, `sorry` and its warnings, `mutual`
blocks where one member is wrong, and parse errors at the end of terms, tactics, blocks and the file.
-/

/-! What a wrong declaration leaves. -/

def wrongBody : Nat := "a"
#check wrongBody
#print wrongBody
#print axioms wrongBody
def wrongType : Undefined := 5
#check wrongType
theorem wrongProof (n : Nat) : n = n + 1 := by rfl
#check wrongProof
#print axioms wrongProof
theorem usesWrong : 1 = 2 := wrongProof 1
#print axioms usesWrong
theorem halfProof (a b : Nat) (h : a = b) : a = b ∧ b = a ∧ a + 0 = b := by
  refine ⟨h, ?_, ?_⟩
  · exact h
  · simp
    exact h
#check halfProof
def twiceDefined := 1
def twiceDefined := 2
#eval twiceDefined
@[undefined_attr] def withBadAttr := 1
#eval withBadAttr
@[simp] def notSimp (n : Nat) (h : n = 0) : Nat := n
@[simp] theorem badSimp (n : Nat) : n = n := rfl
@[inline, simp, undefined_attr2] def manyAttrs := 3
#eval manyAttrs
instance wrongInstance : Inhabited Nat := ⟨"a"⟩
#eval (default : Nat)
inductive WrongInd | a (n : Undefined2) | b
#check WrongInd
#check WrongInd.b
inductive NonPos | mk (f : NonPos → Nat)
#check NonPos
structure WrongStruct where (a : Undefined3) (b : Nat)
#check WrongStruct
#check WrongStruct.b
namespace Open
def wrongInside : Nat := x
def rightInside := 1
end Wrong
#check rightInside
end Open
#check Open.rightInside
section S
variable (n : Undefined4) (m : Nat)
def usesM := m
end S
#check usesM
def terminates (n : Nat) : Nat := terminates (n + 1)
#eval terminates 1
#print axioms terminates
def terminatesToo (n : Nat) : Nat := if n = 0 then 0 else terminatesToo (n / 2)
decreasing_by all_goals skip
#check @terminatesToo.eq_1
def structuralBad (n : Nat) : Nat := structuralBad n
termination_by structural n
#check structuralBad
mutual
def goodOne : Nat → Nat | 0 => 0 | n + 1 => badOne n
def badOne : Nat → Nat | 0 => "x" | n + 1 => goodOne n
end
#check goodOne
#check badOne
mutual
theorem t1 : 1 = 1 := rfl
theorem t2 : 1 = 2 := rfl
end
#check t1
#print axioms t1
#print axioms t2
example : 1 = 2 := by
  have h1 : 2 = 3 := by rfl
  have h2 : 1 = 3 := by omega
  omega
example (p q : Prop) (hp : p) : p ∧ q ∧ p := by
  constructor
  · exact hp
  constructor
  · assumption
  · exact hp
example : ∃ n : Nat, n > 3 ∧ n < 3 := by
  refine ⟨?n, ?a, ?b⟩
  case n => exact 4
  case a => decide
  case c => decide
def unusedAndWrong (unused : Nat) (alsoUnused : String) : Nat := undefinedThing
def withSorry (n : Nat) : Nat := sorry
def withSorryAndError (n : Nat) : Nat := sorry + "a"
theorem sorryTwice : 1 = 2 ∧ 2 = 3 := ⟨sorry, sorry⟩
#print axioms sorryTwice
example : Nat := by sorry
#eval withSorry 3
#check (sorry : Nat)
#reduce withSorry 1

/-! `#guard_msgs`. -/

/-- info: 5 -/
#guard_msgs in #eval 5
/-- info: 6 -/
#guard_msgs in #eval 5
#guard_msgs in #eval 5
/-- error: Unknown identifier `nothingHere` -/
#guard_msgs in #check nothingHere
/-- warning: declaration uses `sorry` -/
#guard_msgs in theorem guarded : 1 = 2 := sorry
#check guarded
/-- info: 5 -/
#guard_msgs (info) in example : Nat := by trace "5"; exact "a"
#guard_msgs (drop info) in #eval 5
#guard_msgs (drop error, info) in #check nothingHere2
/-- info: a  b -/
#guard_msgs (whitespace := lax) in #eval IO.println "a b"
/-- info: a b -/
#guard_msgs (whitespace := exact) in #eval IO.println "a  b"
/--
info: b
---
info: a
-/
#guard_msgs (ordering := sorted) in run_cmd Lean.logInfo "b"; Lean.logInfo "a"
/--
info: b
---
info: a
-/
#guard_msgs in run_cmd Lean.logInfo "b"; Lean.logInfo "a"
/-- info: 5 -/
#guard_msgs in
/-- info: 5 -/
#guard_msgs in #eval 5
#guard 1 + 1 == 2
#guard 1 + 1 == 3
#guard_expr 1 + 1 =~ 2
#guard_expr 1 + 1 = 2

/-! Parse errors. -/

#eval 1 +
#eval (1 + 2
#eval [1, 2
def p1 := 1 )
def p2 : Nat := by
  exact (1
#eval p2
def p3 := fun x =>
#eval 7
def p4 := let x := 5
#eval 8
def p5 (n : Nat := match n with | 0 => 1
#eval 9
theorem p6 : 1 = 1 ∧ 2 = 2 := by
  constructor
  · rfl
  · rfl rfl
  · rfl
theorem p7 : 1 = 1 := by
  simp only [
#eval 10
theorem p8 (a b : Nat) (h : a = b) : b = a := by
  rw [h
  exact h
theorem p9 : 1 = 1 := by {
  rfl
theorem p10 : 1 = 1 := by cases
#eval 11
inductive P11 | a | 
#eval 12
#eval 13
#eval 'ab'
#eval 0x
#eval 1e
#eval 1.5.2
#eval `a.b.
#eval ``Nat.undefined
#eval s!"{1 + }"
#eval s!"{1"
#eval 14
open Undefined5
export Nat (undefined6 succ)
import Lean
set_option undefined.option true
set_option maxRecDepth "a"
#eval 15
@[simp]
/-- a doc comment before nothing -/
#eval 16
/-- another -/
end
#eval 17
#eval show Nat from by
def last := 18
#eval last
theorem unfinished : 1 = 1 := by
#eval 19
#eval "unterminated
#eval 20
