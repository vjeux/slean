/-!
spec 027 FR27: an automatically generated congruence theorem's cast through an instance
(`mkCast`'s `decSubsingleton`) after a substitution that reverts more than the equation: for a
local function `G p [Decidable p] h` with `h : Q p inferInstance`, `h`'s cast first eliminates
`p`'s right-hand side, which reverts the instance argument's right-hand side (its type names it)
and introduces it back, then gets `inst = inst'` from `Subsingleton.elim` to eliminate the
instance. The native simp builds stock's proof (printed) and answers the call: in a child
process with `SLEAN_DEBUG=simp-native-stats`, no call reports a decline. (The reference prints
no stats.)
-/

def Q (p : Prop) (_d : Decidable p) : Prop := True

theorem t (G : (p : Prop) → [Decidable p] → (h : Q p inferInstance) → Nat) (a : Nat)
    (h : Q (a + 0 = a) inferInstance) (hG : ∀ p [Decidable p] h, G p h = 0) :
    G (a + 0 = a) h = 0 := by
  simp only [Nat.add_zero]
  exact hG _ _
#print t

def dir : System.FilePath := "simp_congr_cast_instance_dir"

def src : String := "
def Q (p : Prop) (_d : Decidable p) : Prop := True

theorem t (G : (p : Prop) → [Decidable p] → (h : Q p inferInstance) → Nat) (a : Nat)
    (h : Q (a + 0 = a) inferInstance) (hG : ∀ p [Decidable p] h, G p h = 0) :
    G (a + 0 = a) h = 0 := by
  simp only [Nat.add_zero]
  exact hG _ _
"

/-- The native simp's stats on standard error, when a call declined. -/
def declined (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": declined: ").length > 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "CongrCastInstance.lean"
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
