import Lean
/-!
spec 027 FR6: `rw?`'s imported tree goes through the library-search index as `exact?`'s does
(the search named by its role, `rwFindDecls`): a second process maps the index the first one
saved for this import and gives the same suggestions, in the same order where lemmas tie on
the rewrite score (the third goal: rw? keeps tied candidates in the order the tree returns them).
(The reference ignores the variables: both runs build the tree.)
-/

def src : System.FilePath := "rw_index_src.lean"
def dir : System.FilePath := "rw_index_idx"

def run : IO Unit := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[src.toString]
    env := #[("SLEAN_EXACT_INDEX", some dir.toString), ("SLEAN_EXACT_INDEX_MIN_BUILD_MS", some "0")]
  }
  IO.println s!"exit {out.exitCode}"
  IO.print out.stdout

#eval show IO Unit from do
  IO.FS.writeFile src
    "import Lean\n\
     example (a b : Nat) (h : a = b) : a + 0 = b := by\n  rw?\n\
     example (l : List Nat) : (l ++ []).length = l.length := by\n  rw?\n\
     example (a b c : Nat) : a * b * c = c * (b * a) := by\n  rw?\n"
  run
  run
  try IO.FS.removeFile src catch _ => pure ()
  try IO.FS.removeDirAll dir catch _ => pure ()
