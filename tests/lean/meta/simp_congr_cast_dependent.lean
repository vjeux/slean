/-!
spec 027 FR27: an automatically generated congruence theorem's cast whose goal depends on the
equation (`mkCast`'s `substCore` with `depElim`): for a local function `G n h k` with `h : 0 < n`
and `k : P n h`, both proofs cast along `e_n`, `k`'s goal `P rhs (e_n ▸ h)` names `e_n`, so the
cast is `Eq.rec` with the motive over `rhs` and `e_n`. The native simp builds it (stock's proof,
printed) and answers the call: in a child process with `SLEAN_DEBUG=simp-native-stats`, no call
reports a decline. (The reference prints no stats.)
-/

def P (n : Nat) (_h : 0 < n) : Prop := True
theorem add_zero' (a : Nat) : a + 0 = a := Nat.add_zero a

theorem t (G : (n : Nat) → (h : 0 < n) → P n h → Nat) (a : Nat) (h : 0 < a + 0) (k : P (a + 0) h)
    (hG : ∀ n h k, G n h k = n) : G (a + 0) h k = a := by
  simp only [add_zero']
  exact hG _ _ _
#print t

def dir : System.FilePath := "simp_congr_cast_dependent_dir"

def src : String := "
def P (n : Nat) (_h : 0 < n) : Prop := True
theorem add_zero' (a : Nat) : a + 0 = a := Nat.add_zero a

theorem t (G : (n : Nat) → (h : 0 < n) → P n h → Nat) (a : Nat) (h : 0 < a + 0) (k : P (a + 0) h)
    (hG : ∀ n h k, G n h k = n) : G (a + 0) h k = a := by
  simp only [add_zero']
  exact hG _ _ _
"

/-- The native simp's stats on standard error, when a call declined. -/
def declined (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": declined: ").length > 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "CongrCastDependent.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match declined out.stderr with
  | [] => IO.println "no declined simp"
  | ls => IO.println s!"declined simp:\n{String.intercalate "\n" ls}"
