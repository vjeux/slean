/-!
spec 027 FR20: the note of a type mismatch that names the definitions not unfolded because their
bodies are not exposed counts each attempt as Lean does (`recordUnfoldAxiom`): one for every
`whnfCore` of an application headed by one, and one for every try to unfold one alone, none for an
application `unfoldDefinition?` leaves (`getUnfoldableConst?`). The native engine counted the last
and not the first.
-/

def dir : System.FilePath := "unexposed_unfold_count_dir"

def low : String := "module
public section
def Low.shown (n : Nat) : Nat := n + 1
def Low.alone : Nat := 3
def Low.pair (a b : Nat) : Nat × Nat := (a, b)
"

def high : String := "module
public import Low
example : Low.shown 1 = 2 := rfl
example : Low.alone = 3 := rfl
example : Low.shown (Low.shown 1) = Low.alone := rfl
example : (Low.pair 1 2).1 = 1 := rfl
example (h : Low.shown 1 = 2) : Low.shown (0 + 1) = 2 := h
example : Low.shown 1 = Low.shown 2 := rfl
"

def lean (args : Array String) : IO Unit := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args
    env := #[("LEAN_PATH", some dir.toString)]
  }
  IO.println s!"exit {out.exitCode}\n{out.stdout}{out.stderr}"

#eval show IO Unit from do
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "Low.lean") low
  IO.FS.writeFile (dir / "High.lean") high
  lean #["-o", (dir / "Low.olean").toString, (dir / "Low.lean").toString]
  lean #[(dir / "High.lean").toString]
