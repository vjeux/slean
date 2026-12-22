/-!
spec 023 FR83: the native type class resolution answers as Lean's search. A file elaborated in a
child process with `SLEAN_DEBUG=synth-shadow` (Lean's search answers, the native answer is compared
with it) reports no differing resolution: instances found through other instances and out-params,
local instances, a nested resolution whose goal has a metavariable of the enclosing one (its answer
kept for that question only) next to closed ones (kept across questions), coercions, and goals
asked again after a scoped `reducible` attribute changes their discrimination tree keys. (The
reference prints no shadow counts.)
-/

def dir : System.FilePath := "native_shadow_agree_dir"

def src : String := "
class Inhabit (α : Type) where
  x : α

instance : Inhabit Nat := ⟨0⟩
instance [Inhabit α] [Inhabit β] : Inhabit (α × β) := ⟨(Inhabit.x, Inhabit.x)⟩
instance [Inhabit α] : Inhabit (List α) := ⟨[Inhabit.x]⟩

example : Inhabit (Nat × List (Nat × Nat)) := inferInstance
example (α : Type) [Inhabit α] : Inhabit (List α × Nat) := inferInstance

example (a b : Nat) : a + b * 2 = b * 2 + a := Nat.add_comm _ _
example (n : Nat) (i : Int) : Int := n + i
example (xs : List Nat) : xs ++ [] = xs := List.append_nil xs

def W := Nat

class Small (α : Type) where

instance : Small Nat := ⟨⟩
instance [Small α] : Small (List α) := ⟨⟩

section
set_option allowUnsafeReducibility true
attribute [local reducible] W
example : Small (List W) := inferInstance
end

example : Small (List Nat) := inferInstance

def sumSq [Add α] [Mul α] (x y : α) : α := x * x + y * y
example : sumSq (3 : Int) 4 = 25 := by decide
"

/-- Any native-stats line reporting a declined or skipped resolution. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "synth-native: ").length > 1
      && !((l.splitOn "declined 0, skipped 0").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Agree.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "synth-native-stats")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no differing resolution"
  | ls => IO.println s!"differing resolutions:\n{String.intercalate "\n" ls}"
