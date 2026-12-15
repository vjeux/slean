/-!
spec 015 FR20: the interpreter runs under the profiler's "interpretation" category (C++'s
`time_task t("interpretation", opts, fn)` in `with_interpreter`), so its time is not counted in
the enclosing category. A child process evaluates an interpreted definition with
`-Dprofiler=true`; its cumulative profiling times include "interpretation" (the name only: the
times vary).
-/

def dir : System.FilePath := "interpretation_profiler_category_dir"

def child : String :=
  "def fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib n + fib (n + 1)\n\n#eval fib 20\n"

/-- A category line of the cumulative block is `\t<category> <time>`. -/
def category? (l : String) : Option String :=
  if l.startsWith "\t" then
    match ((l.splitOn "\t").getD 1 "").splitOn " " |>.reverse with
    | _ :: rest@(_ :: _) => some (" ".intercalate rest.reverse)
    | _ => none
  else none

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let src := dir / "Child.lean"
  IO.FS.writeFile src child
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-Dprofiler=true", src.toString]
  }
  IO.println s!"exit {out.exitCode}"
  let lines := (out.stdout ++ "\n" ++ out.stderr).splitOn "\n"
  let block := lines.dropWhile (· != "cumulative profiling times:")
  for c in block.filterMap category? do
    if c == "interpretation" then
      IO.println c
