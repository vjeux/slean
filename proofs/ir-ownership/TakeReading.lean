import Reading
import Own.Taken
open Own

/-! # A function with fields taken out, slots of arrays emptied, or lengths asked for early, as slean writes it, for the check of `Own.Taken` -/

namespace Taking
open IrOwnership (P nat tok list)

/-- What slean says it did, and what its check goes by. -/
structure Told where
  marks : Marks
  released : List Nat
  cert : List (Nat × St)

def site : P (Nat × Site) := do
  let j ← nat
  let x ← nat
  let takes ← list (do return (← nat, ← nat, ← list (do return (← nat, ← nat))))
  return (j, { x, takes })

def slot : P (Nat × Slot) := return (← nat, { g := ← nat, e := ← nat, k := ← nat, before := ← list nat })

def told : P Told := do
  let there := list (do return (← nat, ← list nat))
  let fields ← list site
  let slots ← list slot
  let early ← list nat
  let released ← list nat
  let flags ← list nat
  let force ← there
  let gone ← there
  let arrays := { size := ← list tok, less := ← list tok, sets := ← list tok, lens := ← list (do return (← tok, ← list tok)) }
  return { marks := { fields, slots, early, flags, force, gone, arrays }, released, cert := ← Cert.states }

/-- What the checks say of `new`, which is `old` with fields taken out, slots emptied and lengths asked for early as `t` has it: the first one's, then `takesOk`. -/
def verdict (old new : IrOwnership.Fn) (t : String) : String :=
  match Dump.fn old, Dump.fn new with
  | some o, some n => match told.run (t.splitOn " ") with
    | .ok (t, []) => match certified n t.cert with
      | .ok () => if takesOk t.marks t.released t.cert n o then "yes" else "no"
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
  | some was, some now => verdict was now s!"1 {site} 0 0 {released} {flags} 0 0 0 0 0 0 {cert}"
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

/-! What it says of `f (x_1 : obj) (x_2 : @& tobj) (x_3 : tobj)`, which gives row `x_2` of `x_1` to `g`, and writes what that returns into the same slot. -/
def grid (body : String) : Option IrOwnership.Fn :=
  let calls := "5 Array.getInternalBorrowed extern 4 1 o ◾ 2 b obj 3 b tobj 4 o ◾ tobj lean_array_fget_borrowed Array.set! extern 4 1 o ◾ 2 c obj 3 b tobj 4 o tobj obj lean_array_set \
    Array.size extern 2 1 o ◾ 2 r obj tagged lean_array_get_size Nat.decLt extern 2 1 b tobj 2 b tobj u8 lean_nat_dec_lt g code 2 1 o obj 2 o tobj obj 0"
  match IrOwnership.pFn.run (s!"fn exe f 3 1 o obj 2 b tobj 3 o tobj obj notes 0 0 0 0 0 0 0 whole calls {calls} body {body}".splitOn " ") with
  | .ok (f, []) => some f
  | _ => none
/-- `let x_6 := g x_5 x_3; let x_7 := set! x_1 x_2 x_6; ret x_7`, where `x_1` is called `a`, and `look` stands before it; and what comes before it in both codes. -/
def write (a : Nat) (look : String := "") (k : Nat := 2) := s!"{2 + (look.splitOn "let").length - 1}{look} let 6 obj fap g 2 5 3 let 7 obj fap Array.set! 4 _ {a} {k} 6 ret 7"
def row := "let 5 tobj fap Array.getInternalBorrowed 4 _ 1 2 _ inc 5 1 1 0"
def held (a : Nat) (look : String := "") (k : Nat := 2) := s!"{4 + (look.splitOn "let").length - 1} {row}{(write a look k).dropWhile (·.isDigit)}"
/-- That with the slot emptied: what's asked, how long the array is, whether the index lies in it, and what's done then. -/
def emptied (behind : String := write 8) (ask : String := "isshared 1") (size : String := "fap Array.size 2 _ 1") (less : String := "fap Nat.decLt 2 2 10")
    (zero : String := "num 0") (set : String := "fap Array.set! 4 _ 1 2 12") (out : String := "0 jmp 1 1 1") :=
  s!"4 {row} block 1 1 8 o obj {behind} let 9 u8 {ask} case 9 u8 2 alt Bool.false 0 0 0 0 2 let 10 tagged {size} let 11 u8 {less} \
    case 11 u8 2 alt Bool.false 0 0 0 0 {out} alt Bool.true 1 0 0 0 2 let 12 tagged {zero} let 13 obj {set} jmp 1 1 13 alt Bool.true 1 0 0 0 0 jmp 1 1 1"
/-- The place, and the states of its join point: `x_8` whole, and one reference to `x_3` and `x_5` each. -/
def told' (was now : String) (slot : String := "1 1 8 2 1 1") (flags : String := "6 8 9 10 11 12 13") (arrays : String := "1 Array.size 1 Nat.decLt 1 Array.set!") : String :=
  let state := "4 8 r0 2 r1 3 r2 5 r3 4 1 . 0 0 0 0 0 0 0 .o 0 0 0 0 0 0 1 . 0 0 0 0 0 0 1 . 0 0 0 0 0 0"
  match grid was, grid now with
  | some was, some now => verdict was now s!"0 1 {slot} 0 0 {flags} 0 0 {arrays} 0 1 1 {state}"
  | _, _ => "unreadable"
#guard told' (held 1) emptied == "yes"
-- the slot is read before it's written, or another one is written
#guard told' (held 1 " let 14 tobj fap Array.getInternalBorrowed 4 _ 1 2 _") (emptied (write 8 " let 14 tobj fap Array.getInternalBorrowed 4 _ 8 2 _")) != "yes"
#guard told' (held 1 (k := 3)) (emptied (write 8 (k := 3))) != "yes"
-- the array is written by its old name, asked for by another one, or never asked for
#guard told' (held 1) (emptied (write 1)) != "yes" && told' (held 1) (emptied (ask := "isshared 5")) != "yes" && told' (held 1) (emptied (ask := "num 0")) == "no"
-- another array's length, the comparison the other way round, another slot, another value, and the array gone where the index lies past it
#guard told' (held 1) (emptied (size := "fap Array.size 2 _ 5")) == "no" && told' (held 1) (emptied (less := "fap Nat.decLt 2 10 2")) == "no"
#guard told' (held 1) (emptied (set := "fap Array.set! 4 _ 1 10 12")) == "no" && told' (held 1) (emptied (zero := "num 1")) == "no" && told' (held 1) (emptied (out := "0 jmp 1 1 5")) != "yes"
-- a place that isn't told of, or told of with another name, another index, or nothing of the way to the write; and a function that isn't one of those
#guard told' (held 1) emptied "2 1 8 2 1 1" == "no" && told' (held 1) emptied "1 5 8 2 1 1" == "no" && told' (held 1) emptied "1 1 8 3 1 1" == "no" && told' (held 1) emptied "1 1 8 2 0" == "no"
#guard told' (held 1) emptied (arrays := "1 Array.size 1 Nat.decLt 0") == "no" && told' (held 1) emptied (flags := "5 8 9 10 11 12") == "no"

/-! What it says of `f (x_1 : obj) (x_2 : tobj)`, which puts `x_2` at the end of `x_1`, and gives that and how long `x_1` was to `g`. -/
def table (body : String) : Option IrOwnership.Fn :=
  let calls := "7 Array.push extern 3 1 o ◾ 2 o obj 3 o tobj obj lean_array_push Array.size extern 2 1 o ◾ 2 b obj tagged lean_array_get_size g code 2 1 o obj 2 o tobj obj 0 \
    h code 1 1 b obj u8 0 k code 2 1 o ◾ 2 o obj obj 0 Array.getInternalBorrowed extern 4 1 o ◾ 2 b obj 3 b tobj 4 o ◾ tobj lean_array_fget_borrowed \
    first code 2 1 o obj 2 b obj obj 0"
  match IrOwnership.pFn.run (s!"fn exe f 2 1 o obj 2 o tobj obj notes 0 0 0 0 0 0 0 whole calls {calls} body {body}".splitOn " ") with
  | .ok (f, []) => some f
  | _ => none
/-- So many instructions, one after the other, and the end. -/
def code (is : List String) (last : String := "ret 5") := s!"{is.length} {" ".intercalate is} {last}"
def count := "inc 1 1 1 0"
def push := "let 3 obj fap Array.push 3 _ 1 2"
def ask (n : Nat := 4) := s!"let {n} tagged fap Array.size 2 _ 1"
def free := "dec 1 1 1 0"
def both (n : Nat := 4) := s!"let 5 obj fap g 2 3 {n}"
/-- `early`: the variables that hold a length asked for early; then who tells one, and whom it's told for. -/
def asked (was now : List String) (early : String := "1 4") (lens : String := "1 Array.size 1 Array.push") (last : String := "ret 5") : String :=
  match table (code was last), table (code now last) with
  | some was, some now => verdict was now s!"0 0 {early} 0 0 0 0 0 0 0 {lens} 0"
  | _, _ => "unreadable"
#guard asked [count, push, ask, free, both] [ask, push, both] == "yes"
-- with something between, and asked twice
#guard asked [count, push, "let 6 u8 fap h 1 3", ask, ask 7, free, both] [ask, ask 7, push, "let 6 u8 fap h 1 3", both] "2 4 7" == "yes"
-- a length that isn't told of, or told of wrong; one that the new code doesn't ask for, or asks for behind the call; and one that the old code never asks for
#guard asked [count, push, ask, free, both] [ask, push, both] "0" == "no" && asked [count, push, ask, free, both] [ask, push, both] "1 3" == "no"
#guard asked [count, push, ask, free] [push] (last := "ret 3") == "no" && asked [count, push, ask, free, both] [push, ask, both] != "yes"
#guard asked [count, push, free] [ask, push] (last := "ret 3") == "yes" && asked [count, push, free, both] [ask, push, both] == "no"
-- the array is named again, or never let go of, or kept in the new code, too
#guard asked [count, push, ask, "let 6 u8 fap h 1 1", free, both] [ask, push, "let 6 u8 fap h 1 1", both] != "yes" && asked [count, push, ask, both] [ask, push, both] == "no"
#guard asked [count, push, ask, free, both] [ask, count, push, free, both] == "no"
-- somebody takes it who isn't said to take arrays: it may be a number there
#guard asked [count, "let 3 obj fap k 2 _ 1", ask, free, both] [ask, "let 3 obj fap k 2 _ 1", both] == "no" && asked [count, push, ask, free, both] [ask, push, both] (lens := "1 Array.size 0") == "no"
#guard asked [count, push, ask, free, both] [ask, push, both] (lens := "1 g 1 Array.push") == "no"
-- (Both by kernel-perf: the first check refuses them. What's taken for granted of a call in the old code is said only of those at which it has said yes to the new one, spec 048 DEC-5.)
-- a call is given the array and has it lent, too: `(first xs xs, xs.size)`, where `first xs ys` changes `xs` and then reads `ys`
def twice := "let 3 obj fap first 2 1 1"
#guard asked [count, twice, ask, free, both] [ask, twice, both] (lens := "1 Array.size 1 first") != "yes"
-- an element is read before the call and looked at behind it, when it may be gone with the array
def element := "let 6 tobj fap Array.getInternalBorrowed 4 _ 1 2 _"
#guard asked [element, "inc 2 1 1 0", "let 7 u8 fap h 1 6", count, push, ask, free, both] [element, "inc 2 1 1 0", "let 7 u8 fap h 1 6", ask, push, both] == "yes"
#guard asked [element, "inc 2 1 1 0", count, push, "let 7 u8 fap h 1 6", ask, free, both] [element, "inc 2 1 1 0", ask, push, "let 7 u8 fap h 1 6", both] != "yes"

end Taking
