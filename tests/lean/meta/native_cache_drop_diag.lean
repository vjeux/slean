/-!
spec 027 FR43: under `diagnostics`, a native question follows Meta's `whnf` cache. The engine's
own caches can be dropped between two questions of one declaration (its store thawed by a kernel
check on another thread, `Elab.async`); Meta's cannot. A file elaborated in a child process with
`SLEAN_DEBUG=drop-native-caches`, which starts every question on a fresh overlay, reports the
unfoldings Lean's does: the second question of `rfl`'s elaboration finds `fib 20`'s reduction in
Meta's cache, where the first filed it, instead of reducing it again and counting its unfoldings
twice (tests/elab/structuralNamedF.lean doubled about one run in forty under load). Only the
`[reduction]` counters are printed: the kernel's are its own (DIFFERENCES.md).
-/

def dir : System.FilePath := "native_cache_drop_diag_dir"

def src : String := "
def fib (n : Nat) :=
  match n with
  | 0 | 1 => 1
  | x+2 => fib x + fib (x+1)
termination_by structural n

set_option diagnostics true in
set_option diagnostics.threshold 10 in
theorem fib_20 : fib 20 = 10946 := rfl

def fib' : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => fib' n + fib' (n + 1)

set_option diagnostics true in
set_option diagnostics.threshold 10 in
example : fib' 15 = 987 ∧ fib' 15 = 987 := ⟨rfl, rfl⟩
"

/-- The child's standard output without the kernel's counters: each `[kernel]` heading and the
lines under it, up to the next heading or the threshold hint. -/
def withoutKernel (out : String) : String := Id.run do
  let mut kept := #[]
  let mut skipping := false
  for l in out.splitOn "\n" do
    if (l.splitOn "[kernel] unfolded").length > 1 then
      skipping := true
    else if skipping && ((l.splitOn "[kernel]").length > 1) then
      pure ()
    else
      skipping := false
      kept := kept.push l
  return "\n".intercalate kept.toList

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Fib.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "drop-native-caches")]
  }
  IO.print s!"exit {out.exitCode}\n{withoutKernel out.stdout}"
