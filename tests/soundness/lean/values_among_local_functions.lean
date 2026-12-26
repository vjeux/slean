-- by-definition: stock Lean's answer isn't asked
/-!
Inlined code that gives a function becomes a local function, which runs when it's called. Where a `match` in that code has alternatives of
different types, slean's compiler made one without parameters of it: a value, computed where it's declared. That was before the `if` that
guards it, and for one that uses nothing from outside, when the program starts. So a program wrote outside of an array, read a number that
isn't there, or ran a recursion that ends only behind the test.
-/

inductive Op : Type → Type where
  | add (n : Nat) : Op (Nat → Nat)
  | const (n : Nat) : Op Nat
@[inline] def run {α : Type} (k : Unit → Op α) : α :=
  match k () with
  | .add n => fun x => x + n
  | .const n => n
def call (f : Nat → Nat) : Nat := f 0

/-- Writes to `xs`, which nobody else has, only if there's such a place. -/
def put (xs : Array Nat) (hn : xs.size = 2) (i v : Nat) : Nat :=
  let t := if v = 0 then 1 else 2
  if h : i < 2 then call (run fun _ => .add (xs.set i v (hn ▸ h)).size) else t
def demo (n i : Nat) : Nat × Array Nat :=
  let xs := Array.replicate 2 n
  let ys := Array.replicate 2 (n + 1)
  (put xs (by simp [xs]) i 777, ys)

/-- A number out of an array, in two branches. -/
def pick (xs : Array Nat) (i : Nat) (way : Nat) : Nat :=
  match way with
  | 0 => if h : i < xs.size then call (run fun _ => .add xs[i]) else 1
  | 1 => if h : i < xs.size then call (run fun _ => .add (xs[i] + 1)) else 2
  | _ => 3

/-- Nothing from outside: it was computed when the program started. -/
@[noinline] def five : Nat := 5000000
@[noinline] def numbers : Array Nat := #[1, 2]
@[noinline] def isThere : Bool := decide (five < numbers.size)
@[noinline] def fifth (h : isThere = true) : Nat := numbers[five]'(by simpa [isThere] using h)
@[noinline] def last (n : Nat) : Nat := if h : isThere = true then call (run fun _ => .add (fifth h)) + n else 7

/-- A recursion that ends only behind its test. -/
def down (n : Nat) : Nat := if h : n = 0 then 0 else call (run fun _ => .add (down (n - 1) + 1))

theorem demo_val : demo 0 5 = (2, #[1, 1]) := by decide

def main : IO Unit := do
  IO.println s!"{demo 0 5} {demo 0 1}"
  IO.println s!"{pick #[1, 2] 100000 0} {pick #[1, 2] 100000 1} {pick #[1, 2] 1 0} {pick #[1, 2] 1 1} {pick #[] 0 2}"
  IO.println s!"{last 1} {down 5}"
#eval main
