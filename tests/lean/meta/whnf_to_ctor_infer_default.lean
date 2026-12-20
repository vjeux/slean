/-!
spec 027 FR20: `whnf`'s recursor reduction infers the major premise's type as Meta's `inferType`
does, at least at `default` transparency (`toCtorWhenStructure`, `toCtorWhenK`), whatever the
transparency it reduces at: under `reducible` (a discrimination tree's `reduceDT`, which the
native simp's candidate lookup runs) the type of `ST.bind a f w` unfolds `ST σ β` to apply it to
`w`, and the native simp answers the call: in a child process with
`SLEAN_DEBUG=simp-native-stats`, no call reports a decline. (The reference prints no stats.)
-/

def dir : System.FilePath := "whnf_to_ctor_infer_default_dir"

def src : String := "
example (a : ST σ α) (f : α → ST σ β) (w : Void σ) (P : ST.Out σ β → Prop)
    (h : P (ST.bind a f w)) : P (ST.bind a f w) := by
  simp only [ST.bind]
  exact h
"

/-- The native simp's stats on standard error, when a call declined. -/
def declined (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "simp-shadow declined").length > 1 && (l.splitOn ": declined: ").length > 1

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "ToCtorInferDefault.lean"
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
