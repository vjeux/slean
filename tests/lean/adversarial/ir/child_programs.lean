-- on: linux macos (it starts `/bin/sh` and `/usr/bin/env`)
/-!
Adversarial IR test (spec 006 FR16, spec 010 FR73): which program `IO.Process.spawn`, `output` and `run` start, and
with which variables. A command without a slash is looked up in the `PATH` the child gets, not in this process's:
set, unset, empty, with empty and relative entries, with entries whose file is no program, inherited or not, with
the child's directory set. Programs named `basename` in several directories tell which one ran, the system's own
`basename` in this process's `PATH` among them. Then variables: names
that are none (empty, holding `=` or NUL), set twice, unset and set again, and the order the child gets them in.
-/

def outcome (a : IO.Process.SpawnArgs) : IO String := do
  let r ← (IO.Process.output a).toBaseIO
  match r with
  | .ok o => return s!"{o.exitCode} {o.stdout.quote} {o.stderr.quote}"
  | .error e => return s!"error {(toString e).quote}"

/-- The same request through the four ways to start a program. -/
def start (what : String) (a : IO.Process.SpawnArgs) : IO Unit := do
  (← IO.getStdout).flush
  IO.println s!"{what}: {← outcome a}"
  (← IO.getStdout).flush
  try
    let c ← IO.Process.spawn { a with stdin := .piped, stdout := .piped, stderr := .piped }
    let (stdin, c) ← c.takeStdin
    stdin.putStr "input\n"
    let _ := stdin
    let out ← c.stdout.readToEnd
    let err ← c.stderr.readToEnd
    IO.println s!"  spawned: {← c.wait} {out.quote} {err.quote}"
  catch e => IO.println s!"  spawned: error {(toString e).quote}"
  (← IO.getStdout).flush
  try
    let c ← IO.Process.spawn { a with stdin := .null, stdout := .inherit, stderr := .null }
    let code ← c.wait
    IO.println s!"  inheriting: {code}"
  catch e => IO.println s!"  inheriting: error {(toString e).quote}"
  (← IO.getStdout).flush
  match ← (IO.Process.run a).toBaseIO with
  | .ok o => IO.println s!"  run: {o.quote}"
  | .error e => IO.println s!"  run: error {(toString e).quote}"

def main : IO Unit := do
  let top := s!"{← IO.currentDir}/child_programs_dir"
  if ← (top : System.FilePath).pathExists then IO.FS.removeDirAll top
  let path := (← IO.getEnv "PATH").getD ""
  let sh (script : String) : IO Unit := discard <| IO.Process.run { cmd := "/bin/sh", args := #["-c", script], cwd := some top }
  IO.FS.createDirAll top
  sh "for d in a b c rel/bin rel/empty; do mkdir -p $d; done
for d in a b rel/bin rel; do printf '#!/bin/sh\\necho \"tool of '$d' $*\"\\n' > $d/basename; chmod 755 $d/basename; done
printf '#!/bin/sh\\necho not to run\\n' > c/basename; chmod 644 c/basename
mkdir -p dir/basename; mkdir noshebang; echo 'echo \"no first line $*\"' > noshebang/basename; chmod 755 noshebang/basename
mkdir nointerpreter; printf '#!/no/such/interpreter\\n' > nointerpreter/basename; chmod 755 nointerpreter/basename
mkdir link dangling; ln -s ../b/basename link/basename; ln -s nowhere dangling/basename
mkdir garbage; printf '\\177ELFgarbage' > garbage/basename; chmod 755 garbage/basename; echo afile > afile"
  let p (dirs : List String) : String := ":".intercalate (dirs.map fun d => if d == "" || d.startsWith "." || d.startsWith "rel" then d else s!"{top}/{d}")
  let paths : List (String × Option String) := [
    ("b then the rest", some s!"{top}/b:{path}"), ("b", some (p ["b"])), ("a, b", some (p ["a", "b"])), ("b, a", some (p ["b", "a"])),
    ("none", none), ("empty", some ""), ("missing dir, b", some s!"/no/such/dir:{top}/b"), ("a file, b", some (p ["afile", "b"])),
    ("no program, b", some (p ["c", "b"])), ("no program", some (p ["c"])), ("a directory, b", some (p ["dir", "b"])), ("a directory", some (p ["dir"])),
    ("no first line, b", some (p ["noshebang", "b"])), ("no interpreter, b", some (p ["nointerpreter", "b"])), ("no interpreter", some (p ["nointerpreter"])),
    ("link", some (p ["link", "a"])), ("dangling, a", some (p ["dangling", "a"])), ("garbage, a", some (p ["garbage", "a"])),
    ("empty entry first", some (p ["", "a"])), ("empty entry last", some (p ["a", ""])), ("empty entry between", some (p ["c", "", "b"])),
    ("only an empty entry", some ":"), ("relative", some (p ["rel/bin", "a"])), ("dot", some (p [".", "a"])), ("nothing there", some (p ["rel/empty"])),
    ("slash at the end", some s!"{top}/b/"), ("too long, b", some s!"/{"".pushn 'x' 5000}:{top}/b"), ("too long", some s!"/{"".pushn 'x' 5000}"), ("NUL", some s!"{top}/b\x00:{top}/a")]
  for (what, value) in paths do
    for (where', cwd) in [("", none), (" in rel", some s!"{top}/rel"), (" in top", some top)] do
      start s!"PATH {what}{where'}" { cmd := "basename", args := #["1", "2 3"], env := #[("PATH", value)], cwd := cwd.map (·) }
    start s!"PATH {what}, not inherited" { cmd := "basename", env := #[("PATH", value)], inheritEnv := false }
  start "not inherited" { cmd := "basename", inheritEnv := false }
  start "not inherited, sh" { cmd := "sh", args := #["-c", "echo \"[$PATH]\""], inheritEnv := false }
  start "inherited" { cmd := "sh", args := #["-c", "echo ran"] }
  start "PATH twice" { cmd := "basename", env := #[("PATH", some (p ["a"])), ("PATH", some (p ["b"]))] }
  start "PATH unset, then set" { cmd := "basename", env := #[("PATH", none), ("PATH", some (p ["b"]))] }
  start "PATH set, then unset" { cmd := "basename", env := #[("PATH", some (p ["b"])), ("PATH", none)] }
  for (cmd, cwd) in [("./basename", some "rel"), ("bin/basename", some "rel"), ("./basename", none), ("rel/basename", none), ("", none), ("/", none), (".", none),
      ("..", some "rel"), ("basename/", some "rel"), ("no such", none), ("base\x00name", none), ("basename\x00", none), ("sh\x00x", none), ("".pushn 'x' 300, none), ("./nothing", some "rel"),
      ("./basename", some "no such directory"), ("basename", some ""), ("noshebang/basename", some "."), ("c/basename", some "."), ("dir/basename", some "."), ("garbage/basename", some ".")] do
    let cwd := cwd.map fun d => if d == "" then "" else s!"{top}/{d}"
    start s!"command {cmd.quote} in {repr (cwd.map (·.replace top "TOP"))}" { cmd, cwd := cwd.map (·), env := #[("PATH", some (p ["b"]))] }
    start s!"command {cmd.quote}, PATH as it is" { cmd, cwd := cwd.map (·) }
  -- variables
  let env' (what : String) (env : Array (String × Option String)) : IO Unit := start s!"variables {what}" { cmd := "/usr/bin/env", env, inheritEnv := false }
  env' "none" #[]
  env' "of no name" #[("A=B", some "c"), ("", some "x"), ("=", some "q"), ("Z", some "z"), ("=C", some "d")]
  env' "with NUL" #[("N\x00M", some "v\x00w"), ("\x00N", some "v"), ("E", some "\x00")]
  env' "in order" #[("A", some "1"), ("B", some "2"), ("C", some "3"), ("A", some "4"), ("B", none), ("D", some "5"), ("C", some "6"), ("B", some "7")]
  env' "odd" #[("a b", some " c "), ("é", some "ü"), ("X", some "a=b=c"), ("Y", some "one\ntwo"), ("x", some ""), ("NOTHING", none)]
  start "variables over the inherited" { cmd := "/bin/sh", args := #["-c", "echo \"$HOME|${A-unset}|${B-unset}\""], env := #[("HOME", some "/x"), ("A=B", some "c"), ("B", none)] }
  IO.FS.removeDirAll top

#eval main
