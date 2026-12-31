/-!
spec 010 FR70: a marked value that's copied since something else holds it ends the program under `LEAN_ABORT_ON_NONLINEAR`,
in functions that are compiled just in time, too. Each case is one run of `lean --run`: every function runs 4,000 times,
so that it's compiled, and then once on a marked value.

slean asked for a length before it gave the array away (spec 015 FR127), and took a row out of the array that it was put back
into (FR126). So nothing was copied and the program went on; official Lean's own tests of this said so (`array_mark_linear_panic`)
with every function compiled at its first run. And an array that one thread had made and another one changed grew in place (spec
010 FR53), marked or not.
-/

def prog : String := r#"
def array (xs : Array Nat) : Nat :=
  let ys := xs.set! 0 1
  ys.size + xs.size
def push (xs : Array Nat) (v : Nat) : Array Nat × Nat := (xs.push v, xs.size)
def bytes (xs : ByteArray) : Nat :=
  let ys := xs.set! 0 1
  ys.size + xs.size
def floats (xs : FloatArray) : Nat :=
  let ys := xs.push 1.5
  ys.size + xs.size
def string (s : String) : Nat :=
  let t := s.push 'b'
  t.length + s.length
def append (s t : String) : Nat :=
  let u := s ++ t
  u.length + s.length
def row (g : Array (Array Nat)) (i v : Nat) : Array (Array Nat) := g.set! i (g[i]!.push v)
def cell (g : Array (Array (Array Nat))) (i j v : Nat) : Array (Array (Array Nat)) :=
  g.set! i (g[i]!.set! j (g[i]![j]!.push v))
def kept (xs : Array Nat) (v : Nat) : Nat :=
  let ys := (xs.set! 0 v).push v
  ys.size + ys[0]!
def times (n : Nat) (f : Nat → Nat) : Nat := (List.range n).foldl (fun s i => s + f i) 0

def main (args : List String) : IO Unit := do
  let how := args.getD 0 ""
  let mark := args.getD 1 "" == "marked"
  let xs (n i : Nat) : Array Nat := if mark && i == 0 then (Array.replicate n i).markLinear else Array.replicate n i
  let bs (i : Nat) : ByteArray := let b := ⟨#[1, 2, i.toUInt8]⟩; if mark && i == 0 then b.markLinear else b
  let fs (i : Nat) : FloatArray := let b := ⟨#[1, i.toFloat]⟩; if mark && i == 0 then b.markLinear else b
  let s (i : Nat) : String := let s := s!"é{i}"; if mark && i == 0 then s.markLinear else s
  -- (the marked one is the last)
  let run (f : Nat → Nat) : IO Unit := do
    let n := times 4000 fun i => f (i + 1)
    IO.println s!"{n}"
    IO.println s!"{f 0}"
  match how with
  | "array" => run fun i => array (xs 5 i)
  | "push" => run fun i => let (ys, n) := push (xs 5 i) i; ys.size + n
  | "bytes" => run fun i => bytes (bs i)
  | "floats" => run fun i => floats (fs i)
  | "string" => run fun i => string (s i)
  | "append" => run fun i => append (s i) "xy"
  | "row" => run fun i => (row #[#[1], xs 3 i] 1 i)[1]!.size
  | "cell" => run fun i => (cell #[#[#[1], xs 3 i]] 0 1 i)[0]![1]!.size
  | "kept" => run fun i => kept (xs 3 i) i
  | "thread" =>
    let ref ← IO.mkRef (xs 3 0)
    let t ← IO.asTask (ref.modify (·.push 7))
    let _ ← IO.ofExcept t.get
    IO.println s!"{(← ref.get).size}"
  | _ => throw <| .userError how
"#

#eval show IO Unit from do
  IO.FS.writeFile "linear_mark_just_in_time_prog.lean" prog
  let lean ← IO.appPath
  let run (how mark : String) (set : Option String) : IO String := do
    let r ← IO.Process.output {
      cmd := lean.toString
      args := #["--run", "linear_mark_just_in_time_prog.lean", how, mark]
      env := #[("LEAN_ABORT_ON_NONLINEAR", set), ("LEAN_BACKTRACE", some "0")]
    }
    let said := r.stdout.trimAscii.toString.replace "\n" " "
    let set := if set.isSome then "asked for" else "not asked for"
    return s!"{how}, {mark}, {set}: {r.exitCode} {said} {r.stderr.trimAscii}"
  let mut runs := #[]
  for how in ["array", "push", "bytes", "floats", "string", "append", "row", "cell", "kept", "thread"] do
    for (mark, set) in [("marked", some "1"), ("marked", none), ("plain", some "1")] do
      runs := runs.push (← IO.asTask (run how mark set))
  for r in runs do
    IO.println (← IO.ofExcept r.get)
