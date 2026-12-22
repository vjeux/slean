import Lean
import Std.Tactic.Do

/-!
spec 023 FR26: an error goes through its monad's `AddErrorMessageContext`. `TermElabM`'s and
`CommandElabM`'s add the macro stack: with `pp.macroStack` the expansions the error came through,
and in any case the position of the innermost macro call that has one, for an error whose syntax
has none. The monads above `TermElabM` (`TacticM`, `DoElabM`, `StructElabM`, an application's or an
eliminator's, `syntax`'s) have the default one, and add nothing.
-/

open Lean Elab Command Term

/-- `d` with its value dropped, as `def … ensures`'s macro does when its value is missing. -/
macro "drop_value " d:command : command => do
  let d := d.raw
  return ⟨mkNullNode #[d.setArg 1 (d[1].setArg 3 .missing)]⟩

drop_value def noValue (n : Nat) : Nat := 1

set_option pp.macroStack true

drop_value def noValue2 (n : Nat) : Nat := 1

-- `TermElabM`: terms.
macro "t1" : term => `((1 : Nat → Nat))
macro "t2" : term => `(zork)
macro "t3" : term => `(match 1 with | 0 => 1)
macro "t4" : term => `({ x := 1 : Nat })
macro "t5" : term => `(fun (x : 1) => x)
macro "t6" : term => `(⟨1, 2⟩)
macro "t7" : term => `(show Nat from "a")
macro "t8" : term => `(let rec f (n : Nat) : Nat := g n; f 1)
macro "t9" : term => `(by exact "a")
macro "t10" : term => `((for x in 1 do pure () : Id Unit))
macro "t11" : term => `(unsafe zork)
macro "t12" : term => `(binrel% Zork 1 2)
macro "t13" : term => `(value_of% zork)
macro "t14" : term => `((panic! 1 : Nat))
macro "t15" : term => `(open Zork in 1)
macro "t16" : term => `(open Nat hiding zork in 1)
macro "t17" : term => `(calc 1 = 1 := rfl
  _ = 2 := "a")
#check t1
#check t2
#check t3
#check t4
#check t5
#check (t6 : Nat)
#check t7
#check t8
example : Nat := t9
#check t10
#check t11
#check t12
#check t13
#check t14
#check t15
#check t16
#check t17

-- Above `TermElabM`: an application's arguments, an eliminator's, `do`'s elements.
macro "a1" : term => `(Nat.succ 1 2)
macro "a2" : term => `(Nat.add (zork := 1) 2)
macro "a3" : term => `(id (x := 1) 2)
macro "a4" : term => `(Nat.rec (motive := fun _ => Nat) 1)
macro "a5" : term => `(Nat.rec 1 (fun _ _ => 1) 2 (n := 3))
macro "a6" : term => `((do let x ← 1; pure x : Id Nat))
macro "a7" : term => `((do x := 1; pure 1 : Id Nat))
macro "a8" : term => `((do break : Id Nat))
macro "a9" : term => `((do return ← (fun x => (← pure x)) 1 : Id Nat))
#check a1
#check a2
#check a3
#check a4
#check a5
#check a6
#check a7
#check a8
#check a9

-- `TacticM`.
macro "tac1" : tactic => `(tactic| exact "a")
macro "tac2" : tactic => `(tactic| rw [Nat.add_comm])
macro "tac3" : tactic => `(tactic| simp only [zork])
macro "tac4" : tactic => `(tactic| simp only [- zork])
macro "tac5" : tactic => `(tactic| cases zork)
macro "tac6" : tactic => `(tactic| induction 1 using zork)
macro "tac7" : tactic => `(tactic| grind [zork])
macro "tac8" : tactic => `(tactic| grind (zork := 1))
macro "tac9" : tactic => `(tactic| omega)
macro "tac10" : tactic => `(tactic| case zork => skip)
macro "tac11" : tactic => `(tactic| match 1 with | 0 => skip)
macro "tac12" : tactic => `(tactic| guard_expr 1 = 2)
macro "tac13" : tactic => `(tactic| unfold zork)
macro "tac14" : tactic => `(tactic| induction (1 : Nat) using Nat.add_comm)
macro "tac15" : tactic => `(tactic| grind [!Nat.succ])
macro "tac16" : tactic => `(tactic| ext)
example : False := by tac1
example : False := by tac2
example : False := by tac3
example : False := by tac4
example : False := by tac5
example : False := by tac6
example : False := by tac7
example : False := by tac8
example : False := by tac9
example : False := by tac10
example : False := by tac11
example : False := by tac12
example : False := by tac13
example : False := by tac14
example : False := by tac15
example : False := by tac16

