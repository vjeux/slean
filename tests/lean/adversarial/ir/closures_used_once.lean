import Lean

/-!
Adversarial IR test (spec 046 FR18): closures that a function makes and uses once on each way. Nobody makes these: in the place of the use stands a call of the closure's function, a release of
what the closure holds, or a call of a copy of the function that the closure is given to. What each of them gives has to be the same: where it's applied on one way and let go on another, given to
functions that hand it on, call each other, or keep it; where what it holds is used again, is held by nobody else, or is a small number; with as many arguments as a closure can have, and where
the function that it's given to has one of its name.
-/

open Lean

set_option compiler.extract_closed false

@[noinline] def add3 (a b c : Nat) : Nat := a * 100 + b * 10 + c
@[noinline] def put (xs : Array Nat) (k n : Nat) : Array Nat := (xs.push k).push n
@[noinline] def join (s t : String) (n : Nat) : String := s ++ t ++ toString n
@[noinline] def small (b : Bool) (c : UInt8) (n : Nat) : Nat := if b then c.toNat + n else n

/-- It's applied on two of four ways, and let go on the others. -/
@[noinline, nospecialize] def sometimes (f : Nat → Nat) (n : Nat) : Nat :=
  match n % 4 with
  | 0 => f n
  | 1 => n
  | 2 => f (n + 1) + 1
  | _ => 0

-- It's handed on, in the middle and at the end, and to a function that calls this one.
mutual
@[noinline, nospecialize] partial def round (n : Nat) (f : Nat → Nat) (acc : Nat) : Nat := if n = 0 then f acc else trip f (n - 1) (acc + n)
@[noinline, nospecialize] partial def trip (f : Nat → Nat) (n acc : Nat) : Nat := if n % 7 = 6 then acc + sometimes f acc else round n f (acc * 3 % 1000)
end
@[noinline, nospecialize] def through (f : Nat → Nat) (n : Nat) : Nat := sometimes f n * 2 + n

/-- It's applied as often as one likes, kept, or compared: these closures are made. -/
@[noinline, nospecialize] def often (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => f n + often f n
@[noinline, nospecialize] def keep (f : Nat → Nat) (n : Nat) : List (Nat → Nat) := [f, f, (· + n)]
@[noinline, nospecialize] def either (f g : Nat → Nat) (n : Nat) : Nat := if n % 2 = 0 then f n else g n
@[noinline, nospecialize] def nested (f : Nat → Nat → Nat) (n : Nat) : Nat := sometimes (f n) (n + 2)

/-- What the closure holds is the caller's again behind the call, or nobody else's. -/
@[noinline] def held (xs : Array Nat) (n : Nat) : Nat × Array Nat :=
  let r := sometimes (fun k => xs.size * 1000 + xs[k % xs.size]! + k) n
  (r, xs.push r)
@[noinline, nospecialize] def given (f : Nat → Array Nat) (n : Nat) : Array Nat := if n % 3 = 0 then #[] else f n
@[noinline] def grown (xs : Array Nat) (n : Nat) : Array Nat := given (put (xs.push 1) n) (n + 1)
@[noinline] def words (s : String) (n : Nat) : String := (if n % 2 = 0 then fun f : Nat → String => f n else fun _ => "nothing") (join s (s ++ "!"))

/-- Join points that are entered while it waits. -/
@[noinline] def joined (a b n : Nat) : Nat :=
  let f := add3 a b
  let m := if n % 5 = 0 then n + 1 else if n % 5 = 1 then a * n else b
  let m := if m % 2 = 0 then m / 2 else m + 3
  if m % 3 = 0 then m else f m

/-- More than one, in each other's way. -/
@[noinline] def two (a b n : Nat) : Nat := let f := add3 a b; let g := add3 b a; sometimes f n + sometimes g (n + 1) + either f g n
@[noinline] def inner (a n : Nat) : Nat := sometimes (fun k => sometimes (add3 a k) (k + n)) n

/-- Small numbers, and what's erased. -/
@[noinline] def numbers (b : Bool) (c : UInt8) (n : Nat) : Nat := sometimes (small b c) n
@[noinline] def erased (α : Type) (x : α) (p : α → Nat) (n : Nat) : Nat := sometimes (fun k => p x + k) n
structure Small where (a : Nat) (h : a < 100)
@[noinline] def proved (s : Small) (n : Nat) : Nat := sometimes (fun k => s.a + k) n

/-- As many arguments as a closure passes one by one, and one more. -/
@[noinline] def sixteen (a b c d e f g h i j k l m n o p : Nat) : Nat := a+2*b+3*c+4*d+5*e+6*f+7*g+8*h+9*i+10*j+11*k+12*l+13*m+14*n+15*o+16*p
@[noinline] def seventeen (a b c d e f g h i j k l m n o p q : Nat) : Nat := a+2*b+3*c+4*d+5*e+6*f+7*g+8*h+9*i+10*j+11*k+12*l+13*m+14*n+15*o+16*p+17*q
@[noinline] def many (n : Nat) : Nat := sometimes (sixteen n 1 2 3 4 5 6 7 8 9 10 11 12 13 14) n + sometimes (seventeen n 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15) n
@[noinline, nospecialize] def wide (f : Nat → Nat) (a b c d e n : Nat) : Nat := if n % 2 = 0 then f (a+b+c+d+e+n) else a*b+c*d+e

/-- A function of the name that a copy would have. -/
@[noinline] def sometimes._slean_spec_0_2.add3 (a b n : Nat) : Nat := a + b + n + 5
@[noinline] def own (a b n : Nat) : Nat := sometimes (add3 a b) n + sometimes._slean_spec_0_2.add3 a b n

/-- Calls in tail position stay jumps: loops of millions of turns that make a closure in each. In one the closure is given to a function that goes on with the loop, in one it's applied last. -/
@[noinline] def stepBy (k n acc : UInt64) : UInt64 := acc * 31 + n + k
mutual
@[noinline] partial def turn (n acc : UInt64) : UInt64 := if n == 0 then acc else give (stepBy acc) (n - 1) acc
@[noinline, nospecialize] partial def give (f : UInt64 → UInt64 → UInt64) (n acc : UInt64) : UInt64 := if n % 16 == 0 then turn n (f n acc) else turn n (acc + 1)
end
@[noinline, nospecialize] def pass (k : List Nat → List Nat) (xs : List Nat) : List Nat := k xs
@[noinline] partial def spin (acc : List Nat) : List Nat → List Nat
  | [] => acc
  | x :: xs => pass (spin (match acc with | a :: as => (a * 3 + x) % 1000 :: as | [] => [x])) xs

/-- In `IO`, with an error on the way, and a task. -/
@[noinline, nospecialize] def tries (act : Nat → IO Nat) (n : Nat) : IO Nat := do if n % 3 = 0 then return n else try act n catch e => do IO.println s!"caught {e}"; return 7
@[noinline] def acts (r : IO.Ref Nat) (a n : Nat) : IO Nat := tries (fun k => do r.modify (· + a); if k % 5 = 0 then throw (IO.userError s!"at {k}") else return (← r.get) + k) n
@[noinline] def spawned (xs : Array Nat) (n : Nat) : Nat := (Task.spawn fun _ => sometimes (fun k => xs.size + k) n).get

def loops (k turns : Nat) : IO Unit := IO.println s!"{turn (turns + k).toUInt64 1} {spin [k, 5] (List.range turns)}"

def results (k : Nat) : IO Unit := do
  let r ← IO.mkRef 0
  for n in [0:12] do
    let n := n + k
    let xs := (Array.range (n % 4 + 1)).map (· * 3)
    IO.println s!"{n}: {sometimes (add3 n k) n} {round n (add3 k n) 1} {through (add3 n n) n} {often (add3 n k) 3} {(keep (add3 n k) n).map (· 2)} {nested (add3 k) n}"
    IO.println s!"  {held xs n} {grown xs n} {words "w" n} {joined n (k + 2) n} {two n k n} {inner n k}"
    IO.println s!"  {numbers (n % 2 = 0) n.toUInt8 n} {erased String "abc" (·.length) n} {proved ⟨n % 100, Nat.mod_lt _ (by decide)⟩ n} {many n} {wide (add3 n k) 1 2 3 4 5 n} {own n k n}"
    IO.println s!"  {← acts r n n} {← r.get} {spawned xs n}"
  loops k 300

#eval results 0

/-- As a program it goes through the loops once more, a million turns with a stack of one MiB. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then
    results 0
    let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["loops"], env := #[("LEAN_STACK_SIZE_KB", some "1024")] }
    IO.print s!"{out.exitCode} {out.stdout}{out.stderr}"
  else
    loops args.length 1000000
