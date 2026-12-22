/-!
spec 027 FR27: the `split` tactic's trace classes (`split.debug`, `split.failure`) are traced by
its own code, which runs as Lean's (a closure's, where simp calls it), never by a step of simp's;
a simp call under them is answered by the native engine. In a child process with
`SLEAN_DEBUG=simp-native-stats`, every call is answered natively. (The reference prints no
stats.)
-/

def g (x : Nat) : Nat :=
  match x with
  | 0 => 1
  | _ + 1 => 2

set_option trace.split.failure true in
set_option trace.split.debug true in
example (x : Nat) : g x > 0 := by
  unfold g
  split <;> simp

def dir : System.FilePath := "simp_promote_split_trace_dir"

def src : String := "
def g (x : Nat) : Nat :=
  match x with
  | 0 => 1
  | _ + 1 => 2

set_option trace.split.failure true in
set_option trace.split.debug true in
example (x : Nat) : g x > 0 := by
  unfold g
  split <;> simp
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "SplitTrace.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.println s!"exit {out.exitCode}"
  match notNative out.stderr with
  | [] => IO.println "every simp call native"
  | ls => IO.println s!"left to Meta:\n{String.intercalate "\n" ls}"
