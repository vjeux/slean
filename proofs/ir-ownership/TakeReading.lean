import Reading
import Own.Taken
open Own

/-! # A function with fields taken out, as slean writes it, for the check of `Own.Taken` -/

namespace Taking
open IrOwnership (P nat tok list)

/-- What slean says it did, and what its check goes by. -/
structure Told where
  sites : Sites
  released : List Nat
  flags : List Nat
  cert : List (Nat × St)

def site : P (Nat × Site) := do
  let j ← nat
  let x ← nat
  let takes ← list (do return (← nat, ← nat, ← list (do return (← nat, ← nat))))
  return (j, { x, takes })

def told : P Told := return { sites := ← list site, released := ← list nat, flags := ← list nat, cert := ← Cert.states }

/-- What the checks say of `new`, which is `old` with fields taken out as `t` has it: the first one's, then `takesOk`. -/
def verdict (old new : IrOwnership.Fn) (t : String) : String :=
  match Dump.fn old, Dump.fn new with
  | some o, some n => match told.run (t.splitOn " ") with
    | .ok (t, []) => match certified n t.cert with
      | .ok () => if takesOk t.sites t.released t.flags t.cert n o then "yes" else "no"
      | .error e => "no " ++ e
    | .ok _ => "places and more"
    | .error e => s!"unreadable places: {e}"
  | _, _ => "skip"

/-! What the check says of `f (x_1 : obj)`, which counts field 0 of `x_1`, gives it to `g`, looks at field 1 and releases `x_1`. -/
def small (body : String) : Option IrOwnership.Fn :=
  let calls := "2 g code 1 1 o obj obj 0 h code 1 1 b obj obj 0"
  match IrOwnership.pFn.run (s!"fn exe f 1 1 o obj obj notes 0 0 0 0 0 0 0 whole calls {calls} body {body}".splitOn " ") with
  | .ok (f, []) => some f
  | _ => none
/-- `let x_3 := g x_2; let x_4 := h x_1; dec x_1; ret x_3`, what's read of `x_1` as `look`. -/
def rest (look : String := "let 4 u8 sproj 2 0 1") := s!"3 let 3 obj fap g 1 2 {look} dec 1 1 1 0 ret 3"
def was (rest : String := rest) := s!"{(rest.takeWhile (·.isDigit)).toString.toNat! + 2} let 2 obj proj 0 1 inc 2 1 1 0{(rest.dropWhile (·.isDigit)).toString}"
/-- That with the field taken out: what's asked, and what's done if nobody else holds `x_1`, and if somebody does. -/
def now (rest : String := rest) (ask : String := "isshared 1") (alone : String := "1 set 1 0 _ jmp 9 0") (shared : String := "1 inc 2 1 1 0 jmp 9 0") :=
  s!"3 let 2 obj proj 0 1 block 9 0 {rest} let 8 u8 {ask} case 8 u8 2 alt Bool.false 0 0 0 0 {alone} alt Bool.true 1 0 0 0 {shared}"
/-- The place, and the states of its join point: `x_1` whole, and `x_2`, one reference to each. -/
def says (was now : String) (site : String := "9 1 1 2 0 1 9 1") (released : String := "0") (flags : String := "1 8") : String :=
  let whole := "1 . 0 0 0 0 0 0"
  let cert := s!"1 9 2 1 r0 2 r1 2 1 .a 0 0 0 0 0 0 {whole}"
  match small was, small now with
  | some was, some now => verdict was now s!"1 {site} {released} {flags} {cert}"
  | _, _ => "unreadable"
#guard says was now == "yes"
-- the field is read again, for nothing, by `h`, and released at once
#guard says (was (rest "let 4 obj proj 0 1")) (now (rest "let 4 obj proj 0 1")) == "no"
#guard says (was (rest "let 4 obj fap h 1 1")) (now (rest "let 4 obj fap h 1 1")) != "yes"
#guard says (was "4 let 3 obj fap g 1 2 let 4 obj proj 0 1 dec 4 1 1 0 dec 1 1 1 0 ret 3") (now "4 let 3 obj fap g 1 2 let 4 obj proj 0 1 dec 4 1 1 0 dec 1 1 1 0 ret 3") != "yes"
-- another field is taken out than what's counted, another object asked, and somebody else's way takes it out
#guard says was (now (alone := "1 set 1 1 _ jmp 9 0")) != "yes" && says was (now (ask := "isshared 2")) != "yes"
#guard says was (now (alone := "1 inc 2 1 1 0 jmp 9 0") (shared := "1 set 1 0 _ jmp 9 0")) != "yes"
-- other code than before, a place that isn't told of, and an answer that the old code reads
#guard says was (now (rest "let 4 u8 sproj 2 1 1")) == "no" && says (was "1 dec 1 1 1 0 ret 2") now == "no"
#guard says was now "9 1 0" == "no" && says was now "7 1 1 2 0 1 7 1" == "no" && says was now "9 1 1 2 1 1 9 1" == "no"
#guard says was now (flags := "0") == "no" && says was now (flags := "2 1 8") == "no"
-- nobody says who holds the object behind the place
#guard says was now "9 1 1 2 0 0" == "no"

end Taking
