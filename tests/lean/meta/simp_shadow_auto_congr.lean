/-!
spec 027 FR27: the native `simp` (Step 4a) builds the congruence theorem `mkCongrSimpCore?` makes
for a function with no `congr_simp` constant to use: a free variable's (a proof argument cast along
its argument's equation, `Eq.ndrec`; one without that dependency kept; a `Decidable` instance
through `Subsingleton.elim`), and a constant's under `congrConsts := false`. An equation's name
is its argument's with `e_` before the base (`Name.appendBefore`: an arrow's hygienic `a✝` keeps
its macro scopes after the new base). A file elaborated in
a child process with `SLEAN_DEBUG=simp-shadow` reports no `Simp.main` call whose native result
(the expression and the proof) differs from Meta's, and none the engine declines. (The reference
prints no shadow count.)
-/

def dir : System.FilePath := "simp_shadow_auto_congr_dir"

def src : String := "
example (n : Nat) (f : (i : Nat) → i < n → Nat → Nat) (i : Nat) (h : i < n) (x : Nat) :
    f (i + 0) (by simpa using h) (x + 0) = f i h x := by
  simp

example (n : Nat) (f : (i : Nat) → i < n + 1 → Nat → Nat → Nat) (i : Nat) (h : i < n + 1)
    (x y : Nat) : f (0 + i) (by simpa using h) (x * 1) (y + 0) = f i h x y := by
  simp

example (f : (n : Nat) → n < 5 → Nat) (a b : Nat) (h : a = b) (ha : a < 5) (hb : b < 5) :
    f a ha = f b hb := by
  simp [h]

example (f : (n : Nat) → 0 < 5 → Nat) (a b : Nat) (h : a = b) (p : 0 < 5) :
    f a p = f b p := by
  simp [h]

example (f : (n : Nat) → n < 5 → n < 6 → Nat) (a b : Nat) (h : a = b) (ha : a < 5) (ha' : a < 6)
    (hb : b < 5) (hb' : b < 6) : f a ha ha' = f b hb hb' := by
  simp [h]

example (f : (p : Prop) → [Decidable p] → Nat) (a b : Nat) (h : a = b) :
    f (a = 1) = f (b = 1) := by
  simp [h]

example (g : (α : Type) → (x : α) → x = x → Nat) (a b : Nat) (h : a = b) (p : a = a) (q : b = b) :
    g Nat a p = g Nat b q := by
  simp [h]

example (n : Nat) (a b : Nat) (h : a = b) (ha : a < n) (hb : b < n) :
    (⟨a, ha⟩ : Fin n) = ⟨b, hb⟩ := by
  simp (config := { congrConsts := false }) [h]
"

/-- The simp shadow's count on standard error, when it reports a differing or declined call. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow: ").length > 1 &&
      !((l.splitOn "differ 0,").length > 1 && (l.splitOn "declined 0,").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "AutoCongr.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-shadow")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no differing simp"
  | ls => IO.println s!"differing simp:\n{String.intercalate "\n" ls}"
