/-!
spec 027 FR27: a `simp` call with `index := false` (`rewriteNoIndex?`) is answered by the native
engine: every theorem under the term's root key (`getMatchLiberal`), by priority, tried with the
term's arguments past the theorem's left-hand side as extra arguments. Under
`set_option diagnostics true`, a theorem that rewrites but that the index would not have found is
reported (`diagnoseWhenNoIndex`, "theorems with bad keys"). In a child process with
`SLEAN_DEBUG=simp-native-stats`, every call is answered natively. (The reference prints no
stats.)
-/

opaque f : Nat → Nat → Nat

theorem foo : f x (x, y).2 = y := by sorry

example : f a b ≤ b := by
  set_option diagnostics true in
  simp (config := { index := false }) [foo]

theorem g_ext (g : Nat → Nat) (h : ∀ x, g x = x) (n : Nat) : g (g n) = n := by
  simp (config := { index := false }) [h]

def dir : System.FilePath := "simp_promote_no_index_dir"

def src : String := "
opaque f : Nat → Nat → Nat

theorem foo : f x (x, y).2 = y := by sorry

example : f a b ≤ b := by
  set_option diagnostics true in
  simp (config := { index := false }) [foo]

theorem g_ext (g : Nat → Nat) (h : ∀ x, g x = x) (n : Nat) : g (g n) = n := by
  simp (config := { index := false }) [h]
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "NoIndex.lean"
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
