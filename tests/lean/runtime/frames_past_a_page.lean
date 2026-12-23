/-!
Test (spec 015 FR95, #44): a recursion without an end whose function has a stack frame larger than the
page below a thread's stack that nobody may touch. Each file runs in a process of its own, which has to end with the
report of it, by the code that `abort` gives. A function that takes such a frame without touching each of its pages
goes past that page: it writes into the memory below the stack, or ends without a report. (Programs:
`adversarial/modules_lake/stack_used_up.scenario`.)

The frames: `down1` to `down256` hold as many calls with 34 arguments, never made, each with its own place for them.
-/

def text : String := r##"
@[noinline] def h (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 : Nat) : Nat :=
  a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 + a20 + a21 + a22 + a23 + a24 + a25 + a26 + a27 + a28 + a29 + a30 + a31 + a32 + a33
@[inline] def k0 (x : Nat) : Nat := h x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x x
@[inline] def k1 (x : Nat) : Nat := k0 (k0 x)
@[inline] def k2 (x : Nat) : Nat := k1 (k1 x)
@[inline] def k3 (x : Nat) : Nat := k2 (k2 x)
@[inline] def k4 (x : Nat) : Nat := k3 (k3 x)
@[inline] def k5 (x : Nat) : Nat := k4 (k4 x)
@[inline] def k6 (x : Nat) : Nat := k5 (k5 x)
@[inline] def k7 (x : Nat) : Nat := k6 (k6 x)
@[inline] def k8 (x : Nat) : Nat := k7 (k7 x)
@[noinline] partial def down1 (n k : Nat) : Nat := if k == 77777 then k0 k else down1 (n + 1) k + 1
@[noinline] partial def down8 (n k : Nat) : Nat := if k == 77777 then k3 k else down8 (n + 1) k + 1
@[noinline] partial def down32 (n k : Nat) : Nat := if k == 77777 then k5 k else down32 (n + 1) k + 1
@[noinline] partial def down64 (n k : Nat) : Nat := if k == 77777 then k6 k else down64 (n + 1) k + 1
@[noinline] partial def down256 (n k : Nat) : Nat := if k == 77777 then k8 k else down256 (n + 1) k + 1
def inThread (f : Nat → Nat) : Nat := (Task.spawn (prio := .dedicated) fun _ => f 5).get
"##

/-- What a new process says and how it ends when it runs the command `eval` after `text`. -/
def ends (eval : String) : IO String := IO.FS.withTempDir fun dir => do
  let file := dir / "Down.lean"
  IO.FS.writeFile file (text ++ eval ++ "\n")
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString, args := #[file.toString], env := #[("LEAN_STACK_SIZE_KB", some "65536")] }
  let said (what : String) : Bool := (out.stderr.splitOn what).length > 1
  -- (the interpreter's report, or that of compiled code)
  let reported := said "deep recursion was detected" || said "Stack overflow detected"
  return s!"{eval}: {out.exitCode}, {if reported then "reported" else "not reported"}, {out.stdout.length} letters"

#eval do
  for n in [1, 8, 32, 64, 256] do
    IO.println (← ends s!"#eval down{n} 0 5")
    IO.println (← ends s!"#eval inThread (down{n} 0)")
