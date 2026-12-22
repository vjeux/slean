import Lean
/-!
spec 027 FR53: `exact?`, `apply?` and `rw?` answer from what their process imported, whatever another
process imported before. One thing is changed between two child processes at a time: a lemma added,
restated and removed, an instance, a definition's reducibility, an importer's attribute, the module of
the same name in another project. Last, a process that has loaded a module waits while the module is
compiled again, and searches then; the processes after it load the new one.
-/

def dir : System.FilePath := "library_search_after_change_dir"

def lean (project : String) (args : Array String) : IO IO.Process.SpawnArgs := do
  return {
    cmd := (← IO.appPath).toString
    args
    env := #[("LEAN_PATH", some s!"{dir / project}:{(← IO.getEnv "LEAN_PATH").getD ""}")]
  }

def compile (project mod src : String) : IO Unit := do
  let d := dir / project
  IO.FS.createDirAll d
  let f := d / s!"{mod}.lean"
  IO.FS.writeFile f src
  let out ← IO.Process.output (← lean project #["-R", d.toString, "-o", (d / s!"{mod}.olean").toString, f.toString])
  unless out.exitCode == 0 do throw <| IO.userError s!"compiling {mod}: {out.stdout}{out.stderr}"

/-- The answers in `project` under `header`. -/
def ask (project what header : String) : IO Unit := do
  let f := dir / project / "Q.lean"
  IO.FS.writeFile f <| header ++ "
example : P 1 := by exact?
example : P 2 := by exact?
example (_ : P 9) : P 3 := by apply?
example : Small 5 := by exact?
example (c : Color) : h c = h (h c) := by rw?
"
  let out ← IO.Process.output (← lean project #[f.toString])
  IO.println s!"== {what}\n{out.stdout.replace f.toString "Q.lean"}{out.stderr}"

def base : String := "
structure P (n : Nat) : Prop where t : True
@[reducible] def Small (n : Nat) : Prop := n < n + 1
class Good (n : Nat) : Prop where good : P n
theorem small5 : 5 < 5 + 1 := by decide
inductive Color | red | blue
def h (_ : Color) : Color := .red
"

#eval show IO Unit from do
  try IO.FS.removeDirAll dir catch _ => pure ()
  let a (body : String) := compile "one" "A" (base ++ body)
  let asks (what : String) := ask "one" what "import A"
  a "theorem p1 : P 1 := ⟨trivial⟩"
  asks "one lemma"
  a "theorem p1 : P 1 := ⟨trivial⟩\ntheorem p2 : P 2 := ⟨trivial⟩\ntheorem h_red (c : Color) : h c = .red := rfl"
  asks "two added"
  a "theorem p1 : P 3 := ⟨trivial⟩\ntheorem p2 : P 2 := ⟨trivial⟩\ntheorem h_red (c : Color) : h (h c) = .red := rfl"
  asks "two restated"
  a "theorem p2 : P 1 := ⟨trivial⟩"
  asks "removed"
  a "instance good3 : Good 3 := ⟨⟨trivial⟩⟩\ntheorem of_good (n : Nat) [Good n] : P n := Good.good"
  asks "an instance"
  a "theorem of_good (n : Nat) [Good n] : P n := Good.good"
  asks "without it"
  compile "one" "A" (base.replace "@[reducible] def" "def" ++ "theorem small (n : Nat) : Small n := Nat.lt_succ_self n")
  asks "a definition no longer reducible"
  a "theorem small (n : Nat) : Small n := Nat.lt_succ_self n"
  asks "and reducible again"
  compile "one" "Hide" "import A\nset_option allowUnsafeReducibility true\nattribute [irreducible] Small"
  ask "one" "an importer makes it irreducible" "import A\nimport Hide"
  ask "one" "the file itself does" "import A\nset_option allowUnsafeReducibility true\nattribute [local irreducible] Small"
  compile "two" "A" (base ++ "theorem other : P 2 := ⟨trivial⟩")
  ask "two" "another project's A" "import A"
  asks "and the first project's"
  -- A process has loaded `A` and waits, `A` is compiled again, and the process searches.
  a "theorem p1 : P 1 := ⟨trivial⟩\ntheorem old_lemma : P 2 := ⟨trivial⟩"
  let hold := dir / "one" / "Hold.lean"
  let (ready, go) := (dir / "ready", dir / "go")
  IO.FS.writeFile hold s!"import Lean
import A
run_cmd do
  IO.FS.writeFile {repr ready.toString} \"\"
  while !(← System.FilePath.pathExists {repr go.toString}) do IO.sleep 10
example : P 2 := by exact?
"
  let args ← lean "one" #[hold.toString]
  let child ← IO.Process.spawn { args with stdin := .null, stdout := .piped, stderr := .piped }
  while !(← ready.pathExists) do IO.sleep 10
  a "theorem p1 : P 1 := ⟨trivial⟩\ntheorem p5 : P 5 := ⟨trivial⟩\ntheorem new_lemma : P 2 := ⟨trivial⟩"
  IO.FS.writeFile go ""
  let text : String ← child.stdout.readToEnd
  discard child.wait
  IO.println s!"== the process that had loaded the old module\n{text.replace hold.toString "Hold.lean"}"
  ask "one" "a process that loads the new one" "import Lean\nimport A"
  ask "one" "and another" "import Lean\nimport A"
  try IO.FS.removeDirAll dir catch _ => pure ()
