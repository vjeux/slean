/-!
spec 027 FR27: a `@[congr]` theorem whose hypotheses carry a `binderNameHint` is used by the
native engine as Lean does (`trySimpCongrTheorem?`: each hypothesis's type resolved,
`resolveBinderNameHint`, before it is processed): the bound variable keeps the name the term
gave it (`y`), where a congruence theorem without the hint renames it (`a`). In a child process
with `SLEAN_DEBUG=simp-native-stats`, every call is answered natively. (The reference prints no
stats.)
-/

theorem List.map_congr_left'' {f g : α → β}
    (h : ∀ (a : α), a ∈ l → binderNameHint a f (f a) = g a) :
    List.map f l = List.map g l := List.map_congr_left h

attribute [local congr] List.map_congr_left''

/--
error: Failed: `fail` tactic was invoked
xs : List Nat
⊢ xs = List.map (fun y => 1 + y) xs
-/
#guard_msgs in
example : xs = List.map (fun y => 1 + (y + 1 - 1)) xs := by
  simp
  fail

def dir : System.FilePath := "simp_promote_congr_binder_hint_dir"

def src : String := "
theorem List.map_congr_left'' {f g : α → β}
    (h : ∀ (a : α), a ∈ l → binderNameHint a f (f a) = g a) :
    List.map f l = List.map g l := List.map_congr_left h

attribute [local congr] List.map_congr_left''

example : xs = List.map (fun y => 1 + (y + 1 - 1)) xs := by
  simp
  sorry
"

/-- The native simp's stats on standard error for the calls it did not answer. -/
def notNative (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "CongrBinderHint.lean"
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
