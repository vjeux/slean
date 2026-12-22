import Lean
/-!
spec 027 FR9: library-search slices per module. The same `exact?` and `rw?` queries run in child
processes: with slices off, then on, first under `import Lean` (which saves the slices of its
modules) and then under `import Lake` (which maps Lean's modules' slices and computes Lake's),
and last for modules compiled here, where an importer makes a definition of another module
irreducible, so a slice computed without that importer must not be used with it. Every run
gives the reference's answers in the reference's order. (The reference ignores the variables.)
-/

def dir : System.FilePath := "exact_slices_dir"
def idx : System.FilePath := dir / "idx"

def run (env : Array (String × Option String)) (args : Array String) : IO Unit := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := args
    env := #[("SLEAN_TUNE", some "exact-index-min-build-ms=999999999")] ++ env
  }
  IO.println s!"exit {out.exitCode}"
  IO.print out.stdout

-- `SLEAN_TUNE` replaces `run`'s, so it keeps the build-time bound.
def on : Array (String × Option String) :=
  #[("SLEAN_TUNE", some s!"exact-index-min-build-ms=999999999,exact-index-dir={idx}")]
def off : Array (String × Option String) := #[("SLEAN_OFF", some "exact-index")]

def leanPath : IO (String × Option String) :=
  return ("LEAN_PATH", some s!"{dir}:{(← IO.getEnv "LEAN_PATH").getD ""}")

def compile (mod : String) (src : String) : IO Unit := do
  IO.FS.writeFile (dir / s!"{mod}.lean") src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-R", dir.toString, "-o", (dir / s!"{mod}.olean").toString, (dir / s!"{mod}.lean").toString]
    env := #[← leanPath]
  }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"compiling {mod}: {out.stdout}{out.stderr}"

def queries : String :=
  "example (a b : Nat) : a + b = b + a := by\n  exact?\n\
   example (l : List Nat) : (l ++ []).length = l.length := by\n  rw?\n"

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let lean := dir / "UseLean.lean"
  let lake := dir / "UseLake.lean"
  IO.FS.writeFile lean ("import Lean\n" ++ queries)
  IO.FS.writeFile lake ("import Lake\n" ++ queries)
  run off #[lean.toString]
  run on #[lean.toString]
  run on #[lake.toString]
  run off #[lake.toString]
  -- `Base.Small` is reducible where it is defined; `Hide` makes it irreducible for its importers:
  -- `Thm.small`'s root key is `LT.lt` under the first and `Base.Small` under the second.
  compile "Base" "@[reducible] def Base.Small (n : Nat) : Prop := n < n + 1\n"
  compile "Thm" "import Base\ntheorem Thm.small (n : Nat) : Base.Small n := Nat.lt_succ_self n\n"
  compile "Hide" "import Base\nset_option allowUnsafeReducibility true\nattribute [irreducible] Base.Small\n"
  let q := "example (n : Nat) : Base.Small n := by\n  exact?\n"
  IO.FS.writeFile (dir / "Seen.lean") ("import Thm\n" ++ q)
  IO.FS.writeFile (dir / "Hidden.lean") ("import Thm\nimport Hide\n" ++ q)
  let path := #["-R", dir.toString]
  let lp ← leanPath
  run (on.push lp) (path.push (dir / "Seen.lean").toString)
  run (on.push lp) (path.push (dir / "Hidden.lean").toString)
  run (off.push lp) (path.push (dir / "Hidden.lean").toString)
  try IO.FS.removeDirAll dir catch _ => pure ()
