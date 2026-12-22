/-!
spec 027 FR27: `simp (config := { ground := true })` is answered natively as Lean's
`simpGround` does: a ground constant application is evaluated by `seval` (a `simp` run with the
`seval` methods, theorems and simprocs, its `sevalGround` rewriting by the constant's equation
theorems, `getEqnsFor?`, realized where Lean realizes them), the `Meta.Tactic.simp.ground` trace
printed as stock's. In a child process with `SLEAN_DEBUG=simp-native-stats`, every call is
answered natively. (The reference prints no stats.)
-/

def f (x : Nat) : Nat := x + 1

def g : Nat → Nat
  | 0 => 0
  | n + 1 => g n + 2

structure P where
  a : Nat
  b : Nat

def p : P := ⟨2, 3⟩

instance : OfNat P 0 := ⟨⟨0, 0⟩⟩

set_option trace.Meta.Tactic.simp.ground true in
example : f (g 2) = 5 := by simp (config := { ground := true })

set_option trace.Meta.Tactic.simp.ground true in
example : f 1 + p.a = 4 ∧ (0 : P).b = 0 := by simp (config := { ground := true })

def dir : System.FilePath := "simp_promote_ground_dir"

def src : String := "
def f (x : Nat) : Nat := x + 1

def g : Nat → Nat
  | 0 => 0
  | n + 1 => g n + 2

structure P where
  a : Nat
  b : Nat

def p : P := ⟨2, 3⟩

instance : OfNat P 0 := ⟨⟨0, 0⟩⟩

example : f (g 2) = 5 := by simp (config := { ground := true })

set_option trace.Meta.Tactic.simp.ground true in
example : f 1 + p.a = 4 ∧ (0 : P).b = 0 := by simp (config := { ground := true })
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Ground.lean"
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
