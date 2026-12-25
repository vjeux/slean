import Lean
/-
A tactic's number, or an option's, may be any number: how many arguments, which argument, how deep, how often. Each is asked with
numbers around the end of a machine word, where one that's cut would be another: the last argument, a count one more than which
is 0, or a number that the message names.
-/
open Std.Do

-- how many arguments to revert: the message says how many were asked for
example (Q : Nat → Nat → Prop) : ⊢ₛ (fun (a b : Nat) => (⌜Q a b⌝ : SPred [])) 1 2 := by
  mrevert ∀ 0
  trace_state
  mrevert ∀ 2
  trace_state
  sorry
example (Q : Nat → Nat → Prop) : ⊢ₛ (fun (a b : Nat) => (⌜Q a b⌝ : SPred [])) 1 2 := by
  fail_if_success mrevert ∀ 3
  first
  | mrevert ∀ 18446744073709551616
  | mrevert ∀ 18446744073709551618
  sorry
example (Q : Nat → Prop) : ⊢ₛ (fun (a : Nat) => (⌜Q a⌝ : SPred [])) 1 := by mrevert ∀ 3
example (Q : Nat → Prop) : ⊢ₛ (fun (a : Nat) => (⌜Q a⌝ : SPred [])) 1 := by mrevert ∀ 9223372036854775808
example (Q : Nat → Prop) : ⊢ₛ (fun (a : Nat) => (⌜Q a⌝ : SPred [])) 1 := by mrevert ∀ 18446744073709551615
example (Q : Nat → Prop) : ⊢ₛ (fun (a : Nat) => (⌜Q a⌝ : SPred [])) 1 := by mrevert ∀ 18446744073709551616
example (Q : Nat → Prop) : ⊢ₛ (fun (a : Nat) => (⌜Q a⌝ : SPred [])) 1 := by mrevert ∀ 18446744073709551617
example (Q : Nat → Prop) : ⊢ₛ (fun (a : Nat) => (⌜Q a⌝ : SPred [])) 1 := by mrevert ∀ 100000000000000000000000000000000000000000

-- which argument
example (a b : Nat) (h : a = b) : a + 0 = b := by conv => arg 9223372036854775807
example (a b : Nat) (h : a = b) : a + 0 = b := by conv => arg 9223372036854775809
example (a b : Nat) (h : a = b) : a + 0 = b := by conv => arg 18446744073709551615
example (a b : Nat) (h : a = b) : a + 0 = b := by conv => arg 18446744073709551616
example (a b : Nat) (h : a = b) : a + 0 = b := by conv => arg 18446744073709551617
example (a b : Nat) (h : a = b) : a + 0 = b := by conv => arg -9223372036854775809
example (a b : Nat) (h : a = b) : a + 0 = b := by conv => arg -18446744073709551615
example (a b : Nat) (h : a = b) : a + 0 = b := by conv => arg -18446744073709551616
example (a b : Nat) (h : a = b) : a + 0 = b := by conv => arg @18446744073709551617
example (a b : Nat) (h : a = b) : a + 0 = b := by conv => arg @-18446744073709551615

-- how deep
example (a b : Nat) (f g : Nat → Nat) : f (g (f a)) = f (g (f b)) := by congr 0; trace_state; sorry
example (a b : Nat) (f g : Nat → Nat) : f (g (f a)) = f (g (f b)) := by congr 1; trace_state; sorry
example (a b : Nat) (f g : Nat → Nat) : f (g (f a)) = f (g (f b)) := by congr 2; trace_state; sorry
example (a b : Nat) (f g : Nat → Nat) : f (g (f a)) = f (g (f b)) := by congr 9223372036854775808; trace_state; sorry
example (a b : Nat) (f g : Nat → Nat) : f (g (f a)) = f (g (f b)) := by congr 18446744073709551616; trace_state; sorry
example (a b : Nat) (f g : Nat → Nat) : f (g (f a)) = f (g (f b)) := by congr 18446744073709551617; trace_state; sorry
example (a b : Nat) (f g : Nat → Nat) : f (g (f a)) = f (g (f b)) := by congr 18446744073709551618; trace_state; sorry
example (f g : Nat → Nat → Nat) (h : ∀ x y, f x y = g x y) : f = g := by
  ext x y : 18446744073709551616; trace_state; apply h
example (f g : Nat → Nat → Nat) (h : ∀ x y, f x y = g x y) : f = g := by
  ext x y : 18446744073709551617; trace_state; apply h

-- how far to turn
example : 1 = 1 ∧ 2 = 2 ∧ 3 = 3 := by refine ⟨?a, ?b, ?c⟩; rotate_left 18446744073709551615; trace_state; all_goals rfl
example : 1 = 1 ∧ 2 = 2 ∧ 3 = 3 := by refine ⟨?a, ?b, ?c⟩; rotate_left 18446744073709551616; trace_state; all_goals rfl
example : 1 = 1 ∧ 2 = 2 ∧ 3 = 3 := by refine ⟨?a, ?b, ?c⟩; rotate_left 18446744073709551617; trace_state; all_goals rfl
example : 1 = 1 ∧ 2 = 2 ∧ 3 = 3 := by refine ⟨?a, ?b, ?c⟩; rotate_right 18446744073709551615; trace_state; all_goals rfl
example : 1 = 1 ∧ 2 = 2 ∧ 3 = 3 := by refine ⟨?a, ?b, ?c⟩; rotate_right 18446744073709551616; trace_state; all_goals rfl
example : 1 = 1 ∧ 2 = 2 ∧ 3 = 3 := by refine ⟨?a, ?b, ?c⟩; rotate_right 18446744073709551617; trace_state; all_goals rfl

-- from how many constructors on, how large a value may be, how many to show
set_option deriving.beq.linear_construction_threshold 18446744073709551616 in
set_option deriving.ord.linear_construction_threshold 18446744073709551616 in
set_option deriving.decEq.linear_construction_threshold 18446744073709551616 in
inductive Many | a (n : Nat) | b (s : String) | c | d
  deriving BEq, Ord, DecidableEq
set_option deriving.beq.linear_construction_threshold 0 in
set_option deriving.ord.linear_construction_threshold 0 in
set_option deriving.decEq.linear_construction_threshold 0 in
inductive None | a (n : Nat) | b (s : String) | c | d
  deriving BEq, Ord, DecidableEq
#print axioms instBEqMany.beq
open Lean Elab Command in
run_cmd liftTermElabM do
  for n in [``instBEqMany.beq, ``instBEqNone.beq, ``instOrdMany.ord, ``instOrdNone.ord, ``instDecidableEqMany.decEq,
      ``instDecidableEqNone.decEq] do
    logInfo m!"{n}: {(← getConstInfo n).value!.getUsedConstants}"
set_option pp.showLetValues.threshold 18446744073709551616 in
example : let x := 5 + 6 + 7; x = 18 := by intro x; trace_state; rfl
set_option pp.showLetValues.threshold 0 in
set_option pp.showLetValues.tactic.threshold 18446744073709551616 in
example : let x := 5 + 6 + 7; x = 18 := by intro x; trace_state; rfl
set_option match.maxCounterExamples 18446744073709551616 in
example (a b c : Bool) : Nat := match a, b, c with
  | true, true, true => 1
set_option match.maxCounterExamples 1 in
example (a b c : Bool) : Nat := match a, b, c with
  | true, true, true => 1

-- how many of a trace's parts an editor gets at once
open Lean Elab Command Server Widget in
run_cmd liftTermElabM do
  let children := (Array.range 7).map fun i => .ofFormat s!"part {i}"
  let msg := MessageData.trace { cls := `a, collapsed := false } "head" children
  for n in [0, 1, 2, 5, 6, 7, 2^63, 2^64 - 2, 2^64 - 1, 2^64, 2^64 + 1] do
    let msg := MessageData.withContext { env := ← getEnv, mctx := {}, lctx := {}, opts := maxTraceChildren.set {} n } msg
    let t ← msgToInteractive msg false
    logInfo m!"{n}: {t.stripTags}"
