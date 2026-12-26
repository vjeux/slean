-- by-definition: stock Lean's answer isn't asked
/-!
A `match` can give a type in one alternative and a value in another. A type is nothing in compiled code, and slean's compiler took the whole
`match` for nothing then: the value was lost, and what used it got 0, or a program ended with a crash.
-/

def T (b : Bool) : Type 1 := cond b Type (ULift.{1} Nat)

/-- The list keeps the function from being inlined. -/
def besides (b : Bool) (n : Nat) : T b × List Nat := (match b with
  | true => (Nat : Type)
  | false => (⟨n + 5⟩ : ULift.{1} Nat), [n, n+1, n*2, n*n, n+5, n+6, n+7, n+8, n*3, n*4, n*5, n*6, n*7, n*8, n*9, n+10, n+11, n+12, n+13])
def number (n : Nat) : Nat := (besides false n).1.down

/-- The type first or last, among three, and in a `match` within one. -/
inductive Way where
  | one | two | three
def U : Way → Type 1 | .one => ULift.{1} String | .two => Type | .three => ULift.{1} (Array Nat)
@[noinline] def held (w : Way) (c : Bool) (n : Nat) : U w × Nat :=
  let x : U w := match w with
    | .one => if c then ⟨toString n⟩ else ⟨"no"⟩
    | .two => match c with | true => Nat | false => String
    | .three => ⟨#[n, n + 1]⟩
  (x, n * 1000003 + if c then 1 else 2)
def text (c : Bool) (n : Nat) : String × Nat := let r := held .one c n; (r.1.down, r.2)
def array (c : Bool) (n : Nat) : Array Nat × Nat := let r := held .three c n; (r.1.down, r.2)
def nothing (c : Bool) (n : Nat) : Nat := (held .two c n).2

/-- A proposition is nothing as well. -/
def P (b : Bool) : Type := match b with | true => PLift (1 = 1) | false => Nat
@[noinline] def proved (b : Bool) (n : Nat) : P b × Nat :=
  let x : P b := match b with | true => ⟨rfl⟩ | false => n + 7
  (x, n)
def seven (n : Nat) : Nat := (proved false n).1

theorem number_eq : number 3 = 8 := by decide

def main : IO Unit := do
  IO.println s!"{number 3} {number 300} {seven 1} {(proved true 5).2}"
  IO.println s!"{text true 7} {text false 7} {array true 7} {array false 2} {nothing true 3} {nothing false 3}"
#eval main
