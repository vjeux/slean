import Reading
import Own.Inline
open Own

/-! # A function with others' code in the place of calls, as slean writes it, for the check of `Own.Inline` -/

namespace Inlining
open IrOwnership (P nat tok list)

/-- A number, or `_` for none. -/
def maybe : P (Option Nat) := do
  let t ← tok
  if t == "_" then return none
  match t.toNat? with
  | some n => return n
  | none => throw s!"no number: {t}"

def ties : P Ties := list do
  let x ← nat
  let z ← maybe
  return ⟨x, match z with | some v => .var v | none => .erased, (← nat) != 0⟩

def place : P Place := do
  let x ← nat
  let g ← tok
  let k ← maybe
  let num ← nat
  return { x, g, k, num := num != 0, m := ← ties }

def joint : P Joint := return { at_ := ← maybe, j := ← nat, j' := ← nat, m := ← ties }

/-- What slean says it did (`Found::text`). -/
def cert : P (List Place × List Joint) := return (← list place, ← list joint)

/-- The most steps of a way through both codes. -/
def fuel : Nat := 100000

/-- What the check says of `new`, `old` with the code of some of `callees` in the place of calls, as `cert` has it. -/
def verdict (old new : IrOwnership.Fn) (callees : List IrOwnership.Fn) (told : String) : String :=
  match Dump.fn old, Dump.fn new, callees.mapM fun g => return (g.name, ← Dump.fn g) with
  | some o, some n, some gs => match cert.run (told.splitOn " ") with
    | .ok ((places, joints), []) => if (Inl.mk o n gs places joints).ok fuel then "yes" else "no"
    | .ok _ => "a certificate and more"
    | .error e => s!"unreadable certificate: {e}"
  | _, _, _ => "skip"

/-! What the check says of small functions, each of two objects: `f` before and after, `g`'s code, and what the pass says it did. -/
def small (f body : String) : Option IrOwnership.Fn :=
  let two := "2 1 o tobj 2 o tobj tobj"
  let calls := " ".intercalate (["g", "h", "k"].map fun g => s!"{g} code {two} 0")
  match IrOwnership.pFn.run (s!"fn exe {f} {two} notes 0 0 0 0 0 0 0 whole calls 3 {calls} body {body}".splitOn " ") with
  | .ok (f, []) => some f
  | _ => none
def says (g was now told : String) : String := match small "f" was, small "f" now, small "g" g with
  | some was, some now, some g => verdict was now [g] told
  | _, _, _ => "unreadable"
/-- `let x_3 := k x_1 x_2; ret x_3` -/
def g := "1 let 3 tobj fap k 2 1 2 ret 3"
/-- `let x_3 := g x_1 x_2; let x_4 := h x_3 x_1; ret x_4`, the call's result as the type `t` -/
def was (t : String := "tobj") := s!"2 let 3 {t} fap g 2 1 2 let 4 tobj fap h 2 3 1 ret 4"
/-- That with `g`'s code: the rest of `f` is the join point 9. -/
def now (rest : String := "1 let 4 tobj fap h 2 3 1 ret 4") (own : String := "let 5 tobj fap k 2 1 2") (to : String := "jmp 9 1 5") :=
  s!"2 block 9 1 3 o tobj {rest} {own} {to}"
def told := "1 3 g 9 0 2 1 1 0 2 2 0 0"
#guard says g was now told == "yes"
-- the callee's code: another call, its arguments exchanged, its variable under a number that `f` still needs
#guard says g was (now (own := "let 5 tobj fap h 2 1 2")) told == "no" && says g was (now (own := "let 5 tobj fap k 2 2 1")) told == "no"
#guard says g was (now (own := "let 1 tobj fap k 2 1 2") (to := "jmp 9 1 1")) told == "no"
-- its return: left one, a jump with something else, and one to nothing
#guard says g was (now (to := "ret 5")) told == "no" && says g was (now (to := "jmp 9 1 1")) told == "no"
#guard says g was (now (to := "jmp 8 1 5")) told == "no"
-- the rest of `f`: with another variable, left out, and something before the call that wasn't there
#guard says g was (now (rest := "1 let 4 tobj fap h 2 3 2 ret 4")) told == "no" && says g was (now (rest := "0 ret 3")) told == "no"
#guard says g was ("3 inc 1 1 1 0" ++ (now.drop 1).toString) told == "no"
-- what the pass says: nothing, another function, another join point, that something else stands for `x_1`, that `g` returns a number
#guard ["0 0", "1 3 h 9 0 2 1 1 0 2 2 0 0", "1 3 g 8 0 2 1 1 0 2 2 0 0", "1 3 g 9 0 2 1 2 0 2 2 0 0",
  "1 3 g 9 1 2 1 1 0 2 2 0 0"].all fun told => says g was now told == "no"
-- an object where the call's type is a number's
#guard says g (was "u8") now "1 3 g 9 1 2 1 1 0 2 2 0 0" == "no"
-- the last call: no join point, and none that isn't said
def last := "1 let 3 tobj fap g 2 1 2 ret 3"
#guard says g last "1 let 5 tobj fap k 2 1 2 ret 5" "1 3 g _ 0 2 1 1 0 2 2 0 0" == "yes"
#guard says g last "1 let 5 tobj fap k 2 1 2 ret 1" "1 3 g _ 0 2 1 1 0 2 2 0 0" == "no"
#guard says g last (now (rest := "0 ret 3")) "1 3 g _ 0 2 1 1 0 2 2 0 0" == "no"
-- a loop of `g`'s, `block 1 (x_3) := let x_4 := k x_3 x_2; jmp 1 x_4`, whose join points are said to be one or aren't
def loop (j x y : String) := s!"block {j} 1 {x} o tobj 1 let {y} tobj fap k 2 {x} 2 jmp {j} 1 {y}"
def looped := s!"1 {loop "1" "3" "4"} jmp 1 1 1"
def loopNow (y : String := "7") := s!"1 {loop "2" "6" y} jmp 2 1 1"
#guard says looped last loopNow "1 3 g _ 0 2 1 1 0 2 2 0 1 3 1 2 2 1 1 0 2 2 0" == "yes"
#guard says looped last loopNow "1 3 g _ 0 2 1 1 0 2 2 0 0" == "no" && says looped last loopNow "1 3 g _ 0 2 1 1 0 2 2 0 1 _ 1 2 0" == "no"
#guard says looped last (loopNow "2") "1 3 g _ 0 2 1 1 0 2 2 0 1 3 1 2 2 1 1 0 2 2 0" == "no"

end Inlining
