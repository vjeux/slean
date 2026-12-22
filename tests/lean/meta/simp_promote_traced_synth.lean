/-!
spec 027 FR27: a `simp` call under any trace option is answered by the native engine. Under a
trace option, the instances its theorems need are Lean's type class search's, as outside simp
(spec 023 FR83), which traces as Lean's (`trace.Meta.synthInstance`). In a child process with
`SLEAN_DEBUG=simp-native-stats`, the call is answered natively. (The reference prints no stats.)
-/

class Pointed (α : Type) where
  pt : α

instance : Pointed Nat := ⟨0⟩

def f (x : Nat) : Nat := x

theorem f_pt {α : Type} [Pointed α] (g : α → Nat) (x : α) : f (g x) = g x := rfl

/--
trace: [Meta.synthInstance] ✅️ Pointed Nat
  [Meta.synthInstance] ✅️ new goal Pointed Nat
    [Meta.synthInstance.instances] #[instPointedNat]
  [Meta.synthInstance.apply] ✅️ apply instPointedNat to Pointed Nat
    [Meta.synthInstance.tryResolve] ✅️ Pointed Nat ≟ Pointed Nat
    [Meta.synthInstance.answer] ✅️ Pointed Nat
  [Meta.synthInstance] result instPointedNat
-/
#guard_msgs in
set_option trace.Meta.synthInstance true in
example (g : Nat → Nat) (x : Nat) : f (g x) = g x := by
  simp only [f_pt]

def dir : System.FilePath := "simp_promote_traced_synth_dir"

def src : String := "
class Pointed (α : Type) where
  pt : α

instance : Pointed Nat := ⟨0⟩

def f (x : Nat) : Nat := x

theorem f_pt {α : Type} [Pointed α] (g : α → Nat) (x : α) : f (g x) = g x := rfl

set_option trace.Meta.synthInstance true in
example (g : Nat → Nat) (x : Nat) : f (g x) = g x := by
  simp only [f_pt]
"

/-- The native simp's stats on standard error (none from the reference): the lines of the calls
it did not answer, and whether it answered any. -/
def stats (err : String) : List String × Bool :=
  let ls := (err.splitOn "\n").filter fun l => (l.splitOn "simp-shadow declined").length > 1
  (ls.filter fun l => (l.splitOn ": promoted").length == 1,
   ls.isEmpty || ls.any fun l => (l.splitOn ": promoted").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "TracedSynth.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "simp-native-stats")]
  }
  IO.println s!"exit {out.exitCode}"
  match stats out.stderr with
  | ([], true) => IO.println "the traced call native"
  | (ls, native) =>
    IO.println s!"native: {native}; left to Meta:\n{String.intercalate "\n" ls}"
