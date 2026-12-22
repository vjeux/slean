/-!
spec 027 FR27: the steps of Lean's simp a tactic's code takes itself are answered by the native
engine: `Simp.tryTheorem?` (here `unfold`'s, from its methods), `Simp.simpMatchCore` (`split`'s),
and likewise `Simp.simpMatchDiscrs?` and `Simp.dischargeRfl`. In a child process with
`SLEAN_DEBUG=simp-native-stats`, those steps are answered natively ("promoted (a step: …)") and
no call is left to the port of Lean's simp. (The reference prints no stats.)
-/

def f : Nat → Nat
  | 0 => 1
  | n + 1 => f n + 1

example (n : Nat) : f (n + 1) = f n + 1 := by
  conv => lhs; unfold f

def g (x : Nat) : Nat :=
  match x with
  | 0 => 1
  | _ + 1 => 2

example (x : Nat) : g x > 0 := by
  unfold g
  split
  trace_state
  all_goals decide

def dir : System.FilePath := "simp_promote_steps_dir"

def src : String := "
def f : Nat → Nat
  | 0 => 1
  | n + 1 => f n + 1

example (n : Nat) : f (n + 1) = f n + 1 := by
  conv => lhs; unfold f

def g (x : Nat) : Nat :=
  match x with
  | 0 => 1
  | _ + 1 => 2

example (x : Nat) : g x > 0 := by
  unfold g
  split
  all_goals decide
"

/-- The native simp's stats on standard error (none from the reference): the lines of the calls
it did not answer, and whether it answered `tryTheorem?` and `simpMatchCore` steps. -/
def stats (err : String) : List String × Bool :=
  let ls := (err.splitOn "\n").filter fun l => (l.splitOn "simp-shadow declined").length > 1
  let has (s : String) := ls.any fun l => (l.splitOn s).length > 1
  (ls.filter fun l => (l.splitOn ": promoted").length == 1,
   ls.isEmpty || (has "promoted (a step: tryTheorem?)" && has "promoted (a step: simpMatchCore)"))

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Steps.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.println s!"exit {out.exitCode}"
  match stats out.stderr with
  | ([], true) => IO.println "every simp call and step native"
  | (ls, steps) =>
    IO.println s!"steps native: {steps}; left to Meta:\n{String.intercalate "\n" ls}"
