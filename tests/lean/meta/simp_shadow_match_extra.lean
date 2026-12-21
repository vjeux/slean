/-!
spec 027 FR27: the native `simp` (Step 4a) gives Meta's result where `simpMatchCore` tries a
matcher's equation theorems on an application with more arguments than their left-hand side
(`tryTheorem?`: without extra arguments, then with them), here a matcher returning a function, its
equation theorem applying only under `backward.isDefEq.respectTransparency false` (as in Mathlib's
Control.Functor.Multivariate). A file elaborated in a child process with `SLEAN_DEBUG=simp-native-stats`
answers every call natively, none declined,
and none the engine declines (the first call's run declines for the matcher's equation theorems,
which Lean then realizes, and runs again): the retry's `mkCongrFun` takes the universe of the
matcher's type (`getLevel`: `inferType` and `whnfD` at default transparency, under
`simpMatchCore`'s `withReducible` too). (The reference prints no stats.)
-/

def dir : System.FilePath := "simp_shadow_match_extra_dir"

def src : String := "
inductive Fin2 : Nat → Type
  | fz {n} : Fin2 (n + 1)
  | fs {n} : Fin2 n → Fin2 (n + 1)

def TV (n : Nat) := Fin2 n → Type

def append1 {n} (α : TV n) (β : Type) : TV (n + 1)
  | Fin2.fs i => α i
  | Fin2.fz => β

def PredLast {n} (α : TV n) {β : Type} (p : β → Prop) : ∀ ⦃i⦄, append1 α β i → Prop
  | Fin2.fs _ => fun _ => True
  | Fin2.fz => p

set_option backward.isDefEq.respectTransparency false in
example {n} (α : TV n) {β : Type} (pp : β → Prop) (i : Fin2 n) (x : append1 α β (Fin2.fs i)) :
    @PredLast n α β pp (Fin2.fs i) x = True := by
  simp only [PredLast]

example {n} (α : TV n) {β : Type} (pp : β → Prop) (i : Fin2 n) (x : append1 α β (Fin2.fs i)) :
    @PredLast n α β pp (Fin2.fs i) x = True := by
  simp only [PredLast]
"

/-- The native simp's stats on standard error (none from the reference): the calls it
declined. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": promoted").length == 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "MatchExtra.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no declined simp"
  | ls => IO.println s!"declined simp:\n{String.intercalate "\n" ls}"
