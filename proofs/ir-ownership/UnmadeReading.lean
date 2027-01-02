import Reading
import Own.Unmade
open Own

/-! # A function without some of its closures, as slean writes it, for the check of `Own.Unmade` -/

namespace Unmaking
open IrOwnership (P nat tok list)

/-- What slean says it did: which function it's a copy of for a closure that it's given, if it is one, and what its check goes by. -/
structure Told where
  copy : Option (Nat × Clo)
  out : List Nat
  waits : List (Nat × Clo)
  specs : List Spec

def clo : P Clo := return ⟨← nat, ← tok, ← list nat⟩

def told : P Told := do
  let copy ← match ← tok with
    | "copy" => some <$> (return (← nat, ← clo))
    | _ => pure none
  let out ← list nat
  let waits ← list (do return (← nat, ← clo))
  let specs ← list (do return ⟨← tok, ← nat, ← tok, ← nat, ← tok⟩)
  return { copy, out, waits, specs }

/-- How many steps the check has for a way through the code. -/
def fuel : Nat := 100000

/-- What the check says of `new`, which is `old` without some closures as `t` has it. -/
def verdict (old new : IrOwnership.Fn) (t : String) : String :=
  match Dump.fn old, Dump.fn new with
  | some o, some n => match told.run (t.splitOn " ") with
    | .ok (t, []) =>
      let lens g := match o.callees.lookup g <|> n.callees.lookup g with | some σ => σ.params.length | none => 0
      let c : Unm := { old := o, new := n, out := t.out, waits := t.waits, specs := t.specs, lens }
      let said := match t.copy with
        | none => c.ok fuel
        | some (k, q) => c.okCopy fuel k q
      if said then "yes" else "no"
    | .ok _ => "a certificate and more"
    | .error e => s!"unreadable certificate: {e}"
  | _, _ => "skip"

/-! What the check says of `f (x_1 x_2 x_3 : obj)`, which makes a closure of `h` with `x_1` and uses it. -/
def small (name body : String) (ps : String := "3 1 o obj 2 o obj 3 o obj") : Option IrOwnership.Fn :=
  let two := "1 o obj 2 o obj obj 0"
  let calls := s!"5 h code 2 {two} g code 2 {two} g' code 2 {two} k code 1 1 o obj obj 0 b code 0 u8 0"
  match IrOwnership.pFn.run (s!"fn exe {name} {ps} obj notes 0 0 0 0 0 0 0 whole calls {calls} body {body}".splitOn " ") with
  | .ok (f, []) => some f
  | _ => none
def says (was now told : String) : String := match small "f" was, small "f" now with
  | some was, some now => verdict was now told
  | _, _ => "unreadable"
/-- `let x_4 := pap h x_1`, and the use. -/
def was (use : String) (rest : String := "dec 3 1 1 0 ret 5") := s!"3 let 4 obj pap h 1 1 {use} {rest}"
def now (use : String) (rest : String := "dec 3 1 1 0 ret 5") := s!"2 {use} {rest}"
def cert (out : String := "1 4") (copies : String := "1 g 0 h 1 g'") := s!"no {out} 0 {copies}"
-- It's applied: `h` is called.
#guard says (was "let 5 obj ap 4 1 2") (now "let 5 obj fap h 2 1 2") (cert) == "yes"
-- with another argument, in another order, another function, and with the closure made for nothing
#guard says (was "let 5 obj ap 4 1 2") (now "let 5 obj fap h 2 1 3") (cert) == "no" && says (was "let 5 obj ap 4 1 2") (now "let 5 obj fap h 2 2 1") (cert) == "no"
#guard says (was "let 5 obj ap 4 1 2") (now "let 5 obj fap g 2 1 2") (cert) == "no" && says (was "let 5 obj ap 4 1 2") (was "let 5 obj fap h 2 1 2") (cert) == "no"
-- one that lacks two, and one where something else isn't told of
#guard says (was "let 5 obj ap 4 2 2 3") (now "let 5 obj fap h 3 1 2 3") (cert) == "no" && says (was "let 5 obj ap 4 1 2") (now "let 5 obj fap h 2 1 2") (cert "0") == "no"
-- It's given to `g`: the copy is called.
#guard says (was "let 5 obj fap g 2 4 2") (now "let 5 obj fap g' 2 1 2") (cert) == "yes"
#guard says (was "let 5 obj fap g 2 4 2") (now "let 5 obj fap g' 2 2 1") (cert) == "no" && says (was "let 5 obj fap g 2 2 4") (now "let 5 obj fap g' 2 2 1") (cert) == "no"
#guard says (was "let 5 obj fap g 2 4 2") (now "let 5 obj fap g' 2 1 2") (cert (copies := "0")) == "no" && says (was "let 5 obj fap g 2 4 2") (now "let 5 obj fap g' 2 1 2") (cert (copies := "1 g 0 h 2 g'")) == "no"
-- twice, which would take the closure's contents twice
#guard says (was "let 5 obj fap g 2 4 4") (now "let 5 obj fap g' 2 1 1") (cert) == "no"
-- It's released, and what it holds is.
#guard says (was "dec 4 1 1 0" "let 5 obj fap k 1 2 ret 5") (now "dec 1 1 1 0" "let 5 obj fap k 1 2 ret 5") (cert) == "yes"
#guard says (was "dec 4 1 1 0" "let 5 obj fap k 1 2 ret 5") (now "dec 2 1 1 0" "let 5 obj fap k 1 2 ret 5") (cert) == "no"
-- it's not used at all, or what it holds is used before its use
#guard says "1 let 4 obj pap h 1 1 ret 2" "0 ret 2" (cert) == "no"
/-- On one of two ways it's applied, on the other one released; a join point is entered while it waits. -/
def two (made one other : String) := s!"2 {made} let 6 u8 fap b 0 case 6 u8 2 alt Bool.false 0 0 0 0 {one} alt Bool.true 1 0 0 0 {other}"
def oneWay := "1 let 5 obj fap h 2 1 2 ret 5"
#guard says (two "let 4 obj pap h 1 1" "1 let 5 obj ap 4 1 2 ret 5" "1 dec 4 1 1 0 ret 2") ("1" ++ (two "" oneWay "1 dec 1 1 1 0 ret 2").drop 2) (cert) == "yes"
#guard says (two "let 4 obj pap h 1 1" "1 let 5 obj ap 4 1 2 ret 5" "0 ret 2") ("1" ++ (two "" oneWay "0 ret 2").drop 2) (cert) == "no"
def joined (made use : String) (k : String := "2") := s!"{k} {made}block 1 1 7 o obj 1 {use} ret 5 jmp 1 1 2"
#guard says (joined "let 4 obj pap h 1 1 " "let 5 obj ap 4 1 7") (joined "" "let 5 obj fap h 2 1 7" "1") "no 1 4 1 1 4 h 1 1 0" == "yes"
#guard says (joined "let 4 obj pap h 1 1 " "let 5 obj ap 4 1 7") (joined "" "let 5 obj fap h 2 1 7" "1") (cert) == "no"
-- What it holds is bound again while it waits.
#guard says "3 let 4 obj pap h 1 1 let 1 obj fap k 1 3 let 5 obj ap 4 1 2 ret 5" "2 let 1 obj fap k 1 3 let 5 obj fap h 2 1 2 ret 5" (cert) == "no"
/-- `g (x_1 x_2)`, which applies `x_1`, and its copy for a closure of `h` with one value, `x_9`. -/
def copied (was now : String) (ps : String := "2 9 o obj 2 o obj") (told : String := "copy 0 1 h 1 9 2 1 9 0 0") : String :=
  match small "g" was "2 1 o obj 2 o obj", small "g'" now ps with
  | some was, some now => verdict was now told
  | _, _ => "unreadable"
#guard copied "1 let 3 obj ap 1 1 2 ret 3" "1 let 3 obj fap h 2 9 2 ret 3" == "yes"
#guard copied "1 let 3 obj ap 1 1 2 ret 3" "1 let 3 obj fap h 2 2 9 ret 3" == "no" && copied "1 let 3 obj ap 1 1 2 ret 3" "1 let 3 obj fap h 2 9 2 ret 3" "2 2 o obj 9 o obj" == "no"
-- the parameter that it lacks is used, or nothing says that it's there no more
#guard copied "1 let 3 obj fap k 1 1 ret 3" "1 let 3 obj fap k 1 1 ret 3" == "no" && copied "1 let 3 obj ap 1 1 2 ret 3" "1 let 3 obj fap h 2 9 2 ret 3" (told := "copy 0 1 h 1 9 1 9 0 0") == "no"

end Unmaking
