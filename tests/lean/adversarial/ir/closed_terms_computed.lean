/-!
Adversarial IR test (spec 015 FR48): a closed term, which Lean's compiler takes out of its function and computes once, is
computed where the code binds it, whether its value is used or not. Its computation can say something, panic, take for ever or
overflow the stack, and that has to happen as it does in the program that Lean's C makes: the same lines in the same order, and
the same exit code. An executable used to compute it where its value was used, so an unused one never.
-/

@[noinline] def say (what : String) (n : Nat) : Nat := dbgTrace what fun _ => n
@[noinline] def positive (n : Nat) : Nat := if n = 0 then panic! "not positive" else n
partial def forever (n : Nat) : Nat := if n = 0 then 0 else forever (n + 1)
@[noinline] def deep : Nat → Nat | 0 => 0 | n + 1 => deep n + 1
def line (s : String) : IO Unit := IO.eprintln s

/-! Values that nobody uses. -/
@[noinline] def dropped : IO Nat := pure (say "dropped" 1)
@[noinline] def panics : IO Nat := pure (positive 0)
@[noinline] def takesForEver : IO Nat := pure (forever 3)
@[noinline] def overflows : IO Nat := pure (deep 1000000000)
@[noinline] def counted : StateM Nat Nat := do modify (· + 1); return say "result of a state" 11
@[noinline] def maybe (b : Bool) : Option Nat := if b then some (say "in some" 12) else none
@[noinline] def orElse (b : Bool) : Except String Nat := if b then .ok (say "in ok" 13) else .error "no"
@[noinline] def pair (b : Bool) : Nat × Nat := if b then (say "first of a pair" 9, 1) else (say "first of another" 10, 2)

/-! Values of other types than objects. -/
@[noinline] def byte (n : Nat) : UInt8 := (say "byte" n).toUInt8
@[noinline] def real (n : Nat) : Float := (say "real" n).toFloat
@[noinline] def flag (n : Nat) : Bool := say "flag" n == 3
@[noinline] def scalars (k : Nat) : IO Nat := do
  let (a, b, c) := (byte 3, real 3, flag 3)
  if k == 1 then line s!"{a}"
  if k == 2 then line s!"{b}"
  if k == 3 then line s!"{c}"
  return k

/-! Values used on some paths, or after something else was said. -/
@[noinline] def onTwoPathsOfThree (n : Nat) : Nat :=
  let x := say "for two of three" 30
  match n with | 0 => x | 1 => x + 1 | _ => 7
@[noinline] def inOneBranch (n : Nat) : Nat := if n == 0 then say "in a branch" 31 else 8
@[noinline] def later (b : Bool) : IO Unit := do
  let x := say "bound first" 32
  line "before it's used"
  if b then line s!"{x}" else line "not used"
instance : Inhabited (Nat × Nat) := ⟨(say "a default" 33, 34)⟩
@[noinline] def second (a : Array (Nat × Nat)) (i : Nat) : Nat := (a[i]!).2
@[noinline] def withAPanic (a : Array Nat) (i : Nat) : Nat := @getElem! _ _ _ _ _ ⟨positive 0 + 1⟩ a i
@[noinline] def secondOr (a : Array (Nat × Nat)) (i : Nat) : Nat := (a.getD i (say "another default" 35, 36)).2

/-! Several in one function, one in another, and in a loop: each once, in the order of Lean's C. -/
@[noinline] def several (n : Nat) : List Nat := [say "a" 1, say "b" 2, say "c" 3, n]
@[noinline] def withText (n : Nat) : String := s!"{say "d" 4} {n} {say "e" 5} {say "f" (say "g" 6)}"
@[noinline] def inALoop (n : Nat) : Nat := Id.run do
  let mut t := 0
  for i in [0:n] do t := t + i * say "in a loop" 2
  return t
@[noinline] def inAFunction (xs : List Nat) : List Nat := xs.map fun x => if x > 1 then x + say "in a function" 3 else x

/-! Functions that are computed: one that's passed on, one that nobody calls, and one that is only a name. -/
@[noinline] def saying (what : String) (k : Nat) : Nat → Nat := dbgTrace what fun _ => fun n => n * k
@[noinline] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
@[noinline] def constantly (_ : Nat → Nat) (n : Nat) : Nat := n
@[noinline] def functions (n : Nat) : List Nat :=
  [twice (saying "a function" 3) n, constantly (saying "a function that nobody calls" 4) n, twice Nat.succ n]

def values : IO Unit := do
  let _ ← dropped
  let _ ← dropped
  let (_, s) := counted.run 5
  line s!"{s}"
  match maybe true with | some _ => line "some" | none => line "none"
  match orElse true with | .ok _ => line "ok" | .error e => line e
  line s!"{(pair true).2} {(pair false).2}"
  let _ ← scalars 0
  let _ ← scalars 2

def paths : IO Unit := do
  line s!"{onTwoPathsOfThree 5}"
  line s!"{onTwoPathsOfThree 1}"
  line s!"{inOneBranch 1}"
  line s!"{inOneBranch 0}"
  later false
  later true
  line s!"{second #[(1, 2)] 0} {secondOr #[(1, 2)] 0}"
  line s!"{second #[(1, 2)] 5} {secondOr #[(1, 2)] 5}"

def order : IO Unit := do
  line s!"{several 4}"
  line (withText 7)
  line s!"{inALoop 3} {inAFunction [1, 2, 3]}"
  line s!"{functions 5}"

/-- This program with these arguments in a process of its own: how it ends and what it says. One that is still there after
half a second is stopped. (On a thread of its own the stack has the same size wherever this runs.) -/
def inChild (before : Array String) (arg : String) (env : Array (String × Option String) := #[]) : IO Unit := do
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString, args := before.push arg, env := env.push ("LEAN_BACKTRACE", "0")
    stderr := .piped, stdin := .null }
  if arg == "for ever" then
    IO.sleep 500
    match ← child.tryWait with
    | some code => IO.println s!"{arg}: exit code {code}"
    | none =>
      child.kill
      let _ ← child.wait
      IO.println s!"{arg}: still at it"
    return
  let said ← child.stderr.readToEnd
  IO.println s!"{arg} {env.map (·.1)}: exit code {← child.wait}\n{said}"

def children (before : Array String) : IO Unit := do
  for a in ["values", "paths", "order", "panic", "default", "for ever"] do inChild before a
  for a in ["panic", "default"] do inChild before a #[("LEAN_ABORT_ON_PANIC", "1")]
  -- (the interpreter writes down each of its frames as it ends)
  if before.isEmpty then inChild before "overflow"

def main (args : List String) : IO Unit := do
  match args with
  | ["values"] => values
  | ["paths"] => paths
  | ["order"] => order
  | ["panic"] => let _ ← panics
  | ["default"] => line s!"{withAPanic #[1, 2] 1}"
  | ["for ever"] => let _ ← takesForEver
  | ["overflow"] => let _ ← IO.wait (← IO.asTask overflows .dedicated)
  | _ => return ← children #[]
  line "the end"

#eval show IO Unit from do
  unless (← IO.getEnv "LEAN_BACKTRACE") == some "0" do
    children #["--run", "closed_terms_computed.lean"]
