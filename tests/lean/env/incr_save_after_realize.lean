import Lean
/-!
spec 003 FR15: an incremental snapshot (`--incr-save`) saved after `realizeValue` realized
values for imported constants (`simp`'s function information), and loaded back (`--incr-load`)
to the same messages. slean keeps those values in Rust parts inside the imported constants'
realization context, an external object, which the compactor writes as Lean's map of the same
keys and tasks; without that, the save failed with "external objects cannot be compacted".
-/

def src : System.FilePath := "incr_save_after_realize_src.lean"
def snap : System.FilePath := "incr_save_after_realize.snap"

def run (args : Array String) : IO Unit := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-DprintMessageEndPos=true", "-Dlinter.all=false"] ++ args ++ #[src.toString]
  }
  IO.println s!"exit {out.exitCode}"
  IO.print out.stdout
  unless out.stderr.isEmpty do
    IO.println s!"stderr: {out.stderr}"

#eval show IO Unit from do
  IO.FS.writeFile src
    "example (a b : Nat) : a + b + 0 = b + a := by simp [Nat.add_comm]\n\
     example (l : List Nat) : (l ++ []).length = l.length := by simp\n\
     #eval (List.range 4).map (· * 2)\n"
  run #[s!"--incr-save={snap}"]
  run #[s!"--incr-load={snap}"]
  for f in [src, snap, snap.addExtension "deps"] do
    try IO.FS.removeFile f catch _ => pure ()
