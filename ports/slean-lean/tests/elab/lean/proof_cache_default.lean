/-!
spec 017 FR48, DEC-8: the proof-term cache is off by default: a run stores nothing, and is served
nothing an earlier run stored; `SLEAN_PROOF_CACHE=1` turns it on in `$XDG_CACHE_HOME/slean/proofs`,
`SLEAN_PROOF_CACHE=<dir>` there; `0`, `off`, `false` and `--no-proof-cache` leave it off; an
unwritable directory turns it off without failing;
`SLEAN_LOG=proof-cache=<absolute path>` appends each theorem's outcome to that file (a cached run
logs a hit for each of the four theorems); `SLEAN_TUNE=proof-cache-max-gb` bounds the directory; a body
elaborated in less than `SLEAN_TUNE=proof-cache-min-ms` is not stored (the other runs set it to 0);
an edit before a theorem in its file, which its proof may have read, keeps it from being served;
entries stored with `internal.cmdlineSnapshots` off (as the daemon runs) serve a command-line run,
where it is on. Every run prints what the run with the cache off prints. A slean-only selftest (`lean --run`):
child `lean` processes elaborate a small file under each setting, each with its own cache home.
-/

def child : String := "\n".intercalate [
  "theorem a1 (n : Nat) : n + 0 = n := by simp",
  "theorem a2 (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩",
  "theorem a3 (xs : List Nat) : (xs ++ []).length = xs.length := by simp",
  "theorem a4 (n : Nat) (h : n > 0) : n ≠ 0 := by omega"
] ++ "\n"

/-- Two theorems the cache must get right: one under a section variable whose universe is
auto-bound (`u_1`: not among the header's universe names; the theorem gets it when added), which
a cached run serves, and one naming a deprecated lemma without a warning (`linter.deprecated`
off), which is not stored: its hit would be refused, and every build would elaborate and write it
again. -/
def child2 : String := "\n".intercalate [
  "section",
  "variable {cmp : α → α → Ordering}",
  "theorem autoUniv (x y : α) (h : cmp x y = .lt) : cmp x y ≠ .gt := by simp [h]",
  "end",
  "@[deprecated \"use trivial\" (since := \"2026-12-14\")] theorem oldLemma : True := trivial",
  "set_option linter.deprecated false in",
  "theorem usesOld : True := oldLemma"
] ++ "\n"

/-- A theorem after a definition whose body is edited between two runs: the statement is the same,
and the run after the edit is not served, as the theorem's proof may read the definition. -/
def child3 (k : Nat) : String := "\n".intercalate [
  s!"def k3 (n : Nat) : Nat := n + {k}",
  "theorem sharedTwo : (2 : Nat) = 2 ∧ True := ⟨rfl, trivial⟩"
] ++ "\n"

/-- What a child `lean` prints (and its exit code) for `file`, with `args` before the file and
`env` set (a `none` value unsets a variable). -/
def run (file : System.FilePath) (args : Array String) (env : Array (String × Option String)) :
    IO String := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := args.push file.toString
    env := env
  }
  return s!"{out.stdout}{out.stderr}exit code {out.exitCode}"

/-- A language server started with `args`, which has `file` open until it has said all that it has to say of it. -/
def serve (file : System.FilePath) (args : Array String) (env : Array (String × Option String)) : IO Unit := do
  let server ← IO.Process.spawn {
    cmd := (← IO.appPath).toString
    args := args.push "--server"
    env, stdin := .piped, stdout := .piped, stderr := .null }
  let send (message : String) : IO Unit := do
    let json := "{\"jsonrpc\": \"2.0\", " ++ message ++ "}"
    server.stdin.putStr s!"Content-Length: {json.utf8ByteSize}\r\n\r\n{json}"
    server.stdin.flush
  -- (reads up to the answer to the request `id`)
  let answered (id : Nat) : IO Unit := do
    repeat
      let header ← server.stdout.getLine
      if header.isEmpty then throw <| IO.userError s!"the server ended before its answer {id}"
      let some length := (header.dropPrefix "Content-Length: ").trimAscii.toNat? | continue
      let _ ← server.stdout.getLine
      let json := String.fromUTF8! (← server.stdout.read length.toUSize)
      if json.startsWith ("{\"id\":" ++ s!"{id},\"jsonrpc\":\"2.0\",\"result\"") then return
  let quoted (text : String) : String := (text.replace "\\" "\\\\" |>.replace "\"" "\\\"").replace "\n" "\\n"
  let uri := s!"\"uri\": \"file://{file}\""
  send "\"id\": 1, \"method\": \"initialize\", \"params\": {\"capabilities\": {}}"
  answered 1
  send "\"method\": \"initialized\", \"params\": {}"
  send <| "\"method\": \"textDocument/didOpen\", \"params\": {\"textDocument\": {" ++ uri ++
    s!", \"languageId\": \"lean4\", \"version\": 1, \"text\": \"{quoted (← IO.FS.readFile file)}\"" ++ "}}"
  send <| "\"id\": 2, \"method\": \"textDocument/waitForDiagnostics\", \"params\": {" ++ uri ++ ", \"version\": 1}"
  answered 2
  send "\"id\": 3, \"method\": \"shutdown\", \"params\": null"
  answered 3
  send "\"method\": \"exit\", \"params\": null"
  let _ ← server.wait

/-- The entries under `d` (dot files, such as an interrupted write, left out). -/
def entries (d : System.FilePath) : IO Nat := do
  if !(← d.pathExists) then
    return 0
  let all ← d.walkDir
  let files ← all.filterM fun p => do
    return !(← p.isDir) && !(p.fileName.getD ".").startsWith "."
  return files.size

/-- The bytes the entries under `d` take (dot files left out). -/
def entryBytes (d : System.FilePath) : IO Nat := do
  if !(← d.pathExists) then
    return 0
  let mut total := 0
  for p in ← d.walkDir do
    if !(← p.isDir) && !(p.fileName.getD ".").startsWith "." then
      total := total + (← p.metadata).byteSize.toNat
  return total

/-- `bytes` in gibibytes, as a decimal with twelve places (`SLEAN_TUNE=proof-cache-max-gb`). -/
def gibString (bytes : Nat) : String :=
  let q := toString (bytes * 1000000000000 / 1073741824)
  "0." ++ "".pushn '0' (12 - q.length) ++ q

def check (what : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"proof cache selftest: {what}")

def main : IO Unit := do
  let tmp : System.FilePath :=
    ((← IO.getEnv "TMPDIR").getD "/tmp") / s!"slean-proof-cache-selftest-{← IO.Process.getPID}"
  if ← tmp.pathExists then
    IO.FS.removeDirAll tmp
  IO.FS.createDirAll tmp
  let file := tmp / "child.lean"
  IO.FS.writeFile file child
  let home (n : String) : System.FilePath := tmp / n
  let proofs (n : String) : System.FilePath := home n / "slean" / "proofs"
  let env (h : String) (v : Option String) : Array (String × Option String) :=
    #[("XDG_CACHE_HOME", some (home h).toString), ("SLEAN_PROOF_CACHE", v),
      ("SLEAN_LOG", none), ("SLEAN_TUNE", some "proof-cache-min-ms=0")]
  -- Off: the reference output; nothing written.
  let off ← run file #[] (env "off" (some "0"))
  check "SLEAN_PROOF_CACHE=0 wrote entries" ((← entries (proofs "off")) == 0)
  for v in ["off", "false"] do
    let o ← run file #[] (env v (some v))
    check s!"SLEAN_PROOF_CACHE={v} prints differently" (o == off)
    check s!"SLEAN_PROOF_CACHE={v} wrote entries" ((← entries (proofs v)) == 0)
  -- Off by default: nothing written, and nothing served that a run asking for the cache stored.
  let unset ← run file #[] (env "default" none)
  check "the default run prints differently" (unset == off)
  check "the default run wrote entries" ((← entries (proofs "default")) == 0)
  -- `SLEAN_PROOF_CACHE=1`: entries in the cache home, then served from them.
  let first ← run file #[] (env "default" (some "1"))
  check "SLEAN_PROOF_CACHE=1 prints differently" (first == off)
  check "SLEAN_PROOF_CACHE=1 wrote no entry" ((← entries (proofs "default")) > 0)
  let second ← run file #[] (env "default" (some "1"))
  check "the cached run prints differently" (second == off)
  let offLog := tmp / "off.log"
  let again ← run file #[] #[("XDG_CACHE_HOME", some (home "default").toString),
    ("SLEAN_PROOF_CACHE", none), ("SLEAN_LOG", some s!"proof-cache={offLog}"),
    ("SLEAN_TUNE", some "proof-cache-min-ms=0")]
  check "the default run beside a full cache prints differently" (again == off)
  let served ← if ← offLog.pathExists then IO.FS.readFile offLog else pure ""
  check "the default run was served from the cache" ((served.splitOn "proof-cache hit ").length == 1)
  -- `SLEAN_LOG=proof-cache=<file>`: one line per theorem appended to that file, what
  -- the run prints unchanged.
  let logFile := tmp / "proof-cache.log"
  let logged ← run file #[] #[("XDG_CACHE_HOME", some (home "default").toString),
    ("SLEAN_PROOF_CACHE", some "1"), ("SLEAN_LOG", some s!"proof-cache={logFile}"),
    ("SLEAN_TUNE", some "proof-cache-min-ms=0")]
  check "the logged cached run prints differently" (logged == off)
  let hits := ((← IO.FS.readFile logFile).splitOn "proof-cache hit ").length - 1
  check s!"the log file records {hits} hits, not 4" (hits == 4)
  -- `SLEAN_TUNE=proof-cache-max-gb`: under a bound of half what the four entries take, the run that
  -- stores them keeps the directory within it (it collects whenever it wrote a tenth of the
  -- bound, least recently used entries first) and prints what the run with the cache off prints.
  let full ← entryBytes (proofs "default")
  let bound := full / 2
  let bounded ← run file #[] #[("XDG_CACHE_HOME", some (home "bounded").toString),
    ("SLEAN_PROOF_CACHE", some "1"), ("SLEAN_LOG", none),
    ("SLEAN_TUNE", some s!"proof-cache-min-ms=0,proof-cache-max-gb={gibString bound}")]
  check "the bounded run prints differently" (bounded == off)
  let kept ← entryBytes (proofs "bounded")
  check s!"the bounded directory holds {kept} bytes, over its bound {bound} of {full}"
    (kept ≤ bound + bound / 10 && kept < full)
  -- `SLEAN_TUNE=proof-cache-min-ms`: a body elaborated in less than that is not stored (logged
  -- `skip-cheap`). The other runs set it to 0: these four theorems elaborate in a few
  -- milliseconds, under the default.
  let cheapLog := tmp / "cheap.log"
  let cheap ← run file #[] #[("XDG_CACHE_HOME", some (home "cheap").toString),
    ("SLEAN_PROOF_CACHE", some "1"), ("SLEAN_LOG", some s!"proof-cache={cheapLog}"),
    ("SLEAN_TUNE", some "proof-cache-min-ms=100000")]
  check "the run with a high threshold prints differently" (cheap == off)
  check "a high threshold wrote entries" ((← entries (proofs "cheap")) == 0)
  let skips := ((← IO.FS.readFile cheapLog).splitOn "proof-cache skip-cheap ").length - 1
  check s!"the log file records {skips} cheap skips, not 4" (skips == 4)
  -- A section variable's auto-bound universe, and a proof naming a deprecated lemma (`child2`).
  let file2 := tmp / "child2.lean"
  IO.FS.writeFile file2 child2
  let log2 := tmp / "child2.log"
  let env2 := #[("XDG_CACHE_HOME", some (home "child2").toString), ("SLEAN_PROOF_CACHE", some "1"),
    ("SLEAN_LOG", some s!"proof-cache={log2}"), ("SLEAN_TUNE", some "proof-cache-min-ms=0")]
  let off2 ← run file2 #[] (env "off2" (some "0"))
  let stored2 ← run file2 #[] env2
  let served2 ← run file2 #[] env2
  check "child2 prints differently" (stored2 == off2 && served2 == off2)
  let lines2 := (← IO.FS.readFile log2).splitOn "\n"
  let logged (event decl : String) := lines2.any (·.startsWith s!"proof-cache {event} {decl} ")
  check "autoUniv was not served" (logged "hit" "autoUniv")
  check "usesOld was stored" (logged "skip-deprecated" "usesOld" && !logged "stored" "usesOld")
  -- An edit before the theorem (`child3`).
  let file3 := tmp / "child3.lean"
  let log3 := tmp / "child3.log"
  let env3 := #[("XDG_CACHE_HOME", some (home "child3").toString), ("SLEAN_PROOF_CACHE", some "1"),
    ("SLEAN_LOG", some s!"proof-cache={log3}"), ("SLEAN_TUNE", some "proof-cache-min-ms=0")]
  IO.FS.writeFile file3 (child3 1)
  let _ ← run file3 #[] env3
  IO.FS.writeFile file3 (child3 2)
  let off3 ← run file3 #[] (env "off3" (some "0"))
  let served3 ← run file3 #[] env3
  check "child3 prints differently" (served3 == off3)
  let lines3 := (← IO.FS.readFile log3).splitOn "\n"
  check "sharedTwo was served across an edit before it"
    (!lines3.any (·.startsWith "proof-cache hit sharedTwo "))
  -- `internal.cmdlineSnapshots`, on in a command-line run and off in the daemon's, is not in the
  -- key: entries stored with it off serve a run with it on.
  let log4 := tmp / "snapshots.log"
  let env4 := #[("XDG_CACHE_HOME", some (home "snapshots").toString), ("SLEAN_PROOF_CACHE", some "1"),
    ("SLEAN_LOG", some s!"proof-cache={log4}"), ("SLEAN_TUNE", some "proof-cache-min-ms=0")]
  let _ ← run file #["-Dinternal.cmdlineSnapshots=false"] env4
  let snap ← run file #[] env4
  check "the run after one without command-line snapshots prints differently" (snap == off)
  let hits4 := ((← IO.FS.readFile log4).splitOn "proof-cache hit ").length - 1
  check s!"the run after one without command-line snapshots records {hits4} hits, not 4" (hits4 == 4)
  -- `--no-proof-cache`.
  let flag ← run file #["--no-proof-cache"] (env "flag" (some "1"))
  check "--no-proof-cache prints differently" (flag == off)
  check "--no-proof-cache wrote entries" ((← entries (proofs "flag")) == 0)
  -- #62: once --run has been read, the same spelling is an argument of the program.
  let prog := tmp / "Args.lean"
  IO.FS.writeFile prog "def main (args : List String) : IO Unit := IO.println (repr args)\n"
  for runOpt in ["--run", "-r", "-qr"] do
    let out ← IO.Process.output {
      cmd := (← IO.appPath).toString
      args := #["--no-proof-cache", runOpt, prog.toString, "before", "--no-proof-cache", "after"]
    }
    check s!"{runOpt} lost an argument: {out.stdout}{out.stderr}"
      (out.exitCode == 0 && out.stdout.trimAscii == "[\"before\", \"--no-proof-cache\", \"after\"]")
  -- The language server elaborates a file in a process of its own, which reads the cache, and has the flag of the server that started it.
  let served (name : String) (args : Array String) : IO Nat := do
    let log := tmp / name
    -- (`LEAN_SYSROOT` names another toolchain whose `lean` a server starts for its files)
    serve file args #[("XDG_CACHE_HOME", some (home "server").toString), ("SLEAN_PROOF_CACHE", some "1"),
      ("SLEAN_LOG", some s!"proof-cache={log}"), ("SLEAN_TUNE", some "proof-cache-min-ms=0"), ("LEAN_SYSROOT", none)]
    if !(← log.pathExists) then return 0
    return ((← IO.FS.readFile log).splitOn "proof-cache hit ").length - 1
  let _ ← run file #[] (env "server" (some "1"))
  let hits ← served "server.log" #[]
  check s!"a language server records {hits} hits, not 4" (hits == 4)
  let hits ← served "server-off.log" #["--no-proof-cache"]
  check s!"a language server started with --no-proof-cache records {hits} hits" (hits == 0)
  -- `SLEAN_PROOF_CACHE=<dir>`.
  let custom := tmp / "custom"
  let c ← run file #[] (env "moved" (some custom.toString))
  check "SLEAN_PROOF_CACHE=<dir> prints differently" (c == off)
  check "SLEAN_PROOF_CACHE=<dir> wrote no entry there" ((← entries custom) > 0)
  check "SLEAN_PROOF_CACHE=<dir> wrote in the default directory" ((← entries (proofs "moved")) == 0)
  -- An unwritable cache directory: off, the run unaffected.
  IO.FS.createDirAll (proofs "ro")
  IO.setAccessRights (proofs "ro") { user := { read := true, execution := true } }
  let ro ← run file #[] (env "ro" (some "1"))
  IO.setAccessRights (proofs "ro") { user := { read := true, write := true, execution := true } }
  check "an unwritable cache directory changes what prints" (ro == off)
  IO.FS.removeDirAll tmp
  IO.println "ok"
