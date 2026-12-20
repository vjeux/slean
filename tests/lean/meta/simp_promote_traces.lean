/-!
spec 027 FR27: a `simp` call under simp's own trace classes (`trace.Meta.Tactic.simp.rewrite`,
`unify`, `discharge`, `heads`, ...) is answered by the native engine, which records Lean's
messages: a rewrite, a failed unification (the theorem's metavariables named by its binders), a
discharger's trace node with the rewrites made under it, a local hypothesis's theorem of
`simp +contextual`, the variables of binders the engine is under. Each message is traced in its
own context. In a child process with `SLEAN_DEBUG=simp-native-stats`, every call is answered
natively. (The reference prints no stats.)
-/

theorem f_pos (f : Nat → Nat) (h : ∀ x, x > 0 → f x = 0) (n : Nat) : f (n + 1) = 0 := by
  set_option trace.Meta.Tactic.simp.rewrite true in
  set_option trace.Meta.Tactic.simp.discharge true in
  simp [h]

example (p q : Prop) (hp : p) : (p ∧ q) = q := by
  set_option trace.Meta.Tactic.simp.unify true in
  simp [hp]

example : (fun x : Nat => x + 0) = fun x => x := by
  set_option trace.Meta.Tactic.simp.rewrite true in
  simp

example (a b : Nat) : a = b → b + 0 = a := by
  set_option trace.Meta.Tactic.simp.rewrite true in
  simp +contextual

example : 2 + 0 = 2 := by
  set_option trace.Meta.Tactic.simp.heads true in
  simp

def dir : System.FilePath := "simp_promote_traces_dir"

def src : String := "
theorem f_pos (f : Nat → Nat) (h : ∀ x, x > 0 → f x = 0) (n : Nat) : f (n + 1) = 0 := by
  set_option trace.Meta.Tactic.simp.rewrite true in
  set_option trace.Meta.Tactic.simp.discharge true in
  simp [h]

example (a b : Nat) : a = b → b + 0 = a := by
  set_option trace.Meta.Tactic.simp true in
  simp +contextual
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Traces.lean"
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
