import Lean
/-!
A function and one under the name that Lean's compiler gives to one of its own for it, in one file: the second of them is
an error, whichever it is, and the first is what it says. For each kind of name.
-/

namespace First
def r._redArg (n : Nat) : Nat := n + 100
/-- error: cannot compile `First.r`: Lean's compiler makes a function `First.r._redArg` for it, and this file declares one of that name. Rename that one. -/
#guard_msgs in
@[noinline] def r (n : Nat) (_unused : Nat) : Nat := n + 1
def usesIt (n : Nat) : Nat := r._redArg n + 1

def b._boxed (n : UInt8) : UInt8 := n + 100
/-- error: cannot compile `First.b`: Lean's compiler makes a function `First.b._boxed` for it, and this file declares one of that name. Rename that one. -/
#guard_msgs in
@[noinline] def b (n : UInt8) : UInt8 := n + 1

/-! The compiler numbers its functions around one that is there. -/
def fs._lam_0 (x : Nat) : Nat := x + 100
@[noinline] def fs : List (Nat → Nat) := [fun x => x + 7]

def word._closed_0 : String := "not zero"
/-- error: cannot compile `First.word`: Lean's compiler makes a function `First.word._closed_0` for it, and this file declares one of that name. Rename that one. -/
#guard_msgs in
@[noinline] def word (n : Nat) : String := if n = 0 then "zero" else "some"

def _root_.List.mapTR.loop._at_.First.s.spec_0 (_ _ : List Nat) : List Nat := [666]
/-- error: cannot compile `First.s`: Lean's compiler makes a function `List.mapTR.loop._at_.First.s.spec_0` for it, and this file declares one of that name. Rename that one. -/
#guard_msgs in
@[noinline] def s (xs : List Nat) : List Nat := xs.map (· + 1)

theorem right : r._redArg 0 = 100 ∧ usesIt 0 = 101 ∧ b._boxed 0 = 100 ∧ [0].map b._boxed = [100] ∧
    fs._lam_0 0 = 100 ∧ fs.map (· 0) = [7] ∧ word._closed_0 = "not zero" ∧
    List.mapTR.loop._at_.First.s.spec_0 [] [] = [666] := by native_decide
end First

namespace Second
@[noinline] def r (n : Nat) (_unused : Nat) : Nat := n + 1
/-- error: cannot compile `Second.r._redArg`: Lean's compiler made a function of that name for `Second.r`. Rename this one. -/
#guard_msgs in
def r._redArg (n : Nat) : Nat := n + 100
def usesR (n : Nat) : Nat := r n 0 + 1

@[noinline] def b (n : UInt8) : UInt8 := n + 1
/-- error: cannot compile `Second.b._boxed`: Lean's compiler made a function of that name for `Second.b`. Rename this one. -/
#guard_msgs in
def b._boxed (n : UInt8) : UInt8 := n + 100

@[noinline] def fs : List (Nat → Nat) := [fun x => x + 8]
/-- error: cannot compile `Second.fs._lam_0`: Lean's compiler made a function of that name for `Second.fs`. Rename this one. -/
#guard_msgs in
def fs._lam_0 (x : Nat) : Nat := x + 100

@[noinline] def word (n : Nat) : String := if n = 0 then "zero" else "some"
/-- error: cannot compile `Second.word._closed_0`: Lean's compiler made a function of that name for `Second.word`. Rename this one. -/
#guard_msgs in
def word._closed_0 : String := "not zero"

@[noinline] def s (xs : List Nat) : List Nat := xs.map (· + 1)
/-- error: cannot compile `List.mapTR.loop._at_.Second.s.spec_0`: Lean's compiler made a function of that name for `Second.s`. Rename this one. -/
#guard_msgs in
def _root_.List.mapTR.loop._at_.Second.s.spec_0 (_ _ : List Nat) : List Nat := [666]

theorem right : r 0 0 = 1 ∧ usesR 0 = 2 ∧ b 0 = 1 ∧ [0].map b = [1] ∧ fs.map (· 0) = [8] ∧ word 0 = "zero" ∧ s [1] = [2] := by
  native_decide
end Second

/-! Compiled together. -/
/-- error: cannot compile `t`: Lean's compiler makes a function `t._redArg` for it, and this file declares one of that name. Rename that one. -/
#guard_msgs in
mutual
def t (n : Nat) (_unused : Nat) : Nat := match n with | 0 => 1 | n + 1 => t._redArg n + 1
def t._redArg (n : Nat) : Nat := match n with | 0 => 100 | n + 1 => t n 0 + 1
end

/-! Neither of these is one of two: a function under a name that the compiler gives to none here, also where there is one
that it could be for; and a declaration without code. -/
def alone._redArg (n : Nat) : Nat := n + 100
@[noinline] def o (xs : List Nat) : List Nat := 1 :: xs
@[noinline] def o._boxed (xs : List Nat) : List Nat := 2 :: xs
theorem u._redArg : 1 = 1 := rfl
noncomputable def u._boxed (n : Nat) : Nat := n + 100
@[noinline] def u (n : @& Nat) (_unused : Nat) : Nat := n + 1
theorem right : alone._redArg 0 = 100 ∧ (o [], o._boxed []) = ([1], [2]) ∧ ([[]].map o, [[]].map o._boxed) = ([[1]], [[2]]) ∧
    u 0 0 = 1 := by native_decide

/-! Nor is a function that is compiled again. -/
open Lean Elab Command in
run_cmd liftCoreM do
  for f in [`Second.r, `Second.b, `Second.fs, `Second.word, `alone._redArg, `o, `o._boxed, `u] do
    Lean.Compiler.compile #[f]
theorem right_again : Second.r 0 0 = 1 ∧ Second.usesR 0 = 2 ∧ Second.b 0 = 1 ∧ [0].map Second.b = [1] ∧
    Second.fs.map (· 0) = [8] ∧ Second.word 0 = "zero" ∧ alone._redArg 0 = 100 ∧ (o [], o._boxed []) = ([1], [2]) ∧
    ([[]].map o, [[]].map o._boxed) = ([[1]], [[2]]) ∧ u 0 0 = 1 := by native_decide
