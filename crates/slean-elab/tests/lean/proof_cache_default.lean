/-!
spec 038 FR6, DEC-3: the proof-term cache is on by default in batch elaboration, in
`$XDG_CACHE_HOME/slean/proofs`; `SLEAN_PROOF_CACHE=0` (`off`, `false`) and `--no-proof-cache` turn
it off; `SLEAN_PROOF_CACHE=<dir>` moves it; an unwritable directory turns it off without failing;
`SLEAN_PROOF_CACHE_LOG=<absolute path>` appends each theorem's outcome to that file (a cached run
logs a hit for each of the four theorems); `SLEAN_PROOF_CACHE_MAX_GB` bounds the directory. Every
run prints what the run with the cache off prints. A slean-only selftest (`lean --run`): child
`lean` processes elaborate a small file under each setting, each with its own cache home.
-/

def child : String := "\n".intercalate [
  "theorem a1 (n : Nat) : n + 0 = n := by simp",
  "theorem a2 (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩",
  "theorem a3 (xs : List Nat) : (xs ++ []).length = xs.length := by simp",
  "theorem a4 (n : Nat) (h : n > 0) : n ≠ 0 := by omega"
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

/-- `bytes` in gibibytes, as a decimal with twelve places (`SLEAN_PROOF_CACHE_MAX_GB`). -/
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
      ("SLEAN_PROOF_CACHE_LOG", none)]
  -- Off: the reference output; nothing written.
  let off ← run file #[] (env "off" (some "0"))
  check "SLEAN_PROOF_CACHE=0 wrote entries" ((← entries (proofs "off")) == 0)
  for v in ["off", "false"] do
    let o ← run file #[] (env v (some v))
    check s!"SLEAN_PROOF_CACHE={v} prints differently" (o == off)
    check s!"SLEAN_PROOF_CACHE={v} wrote entries" ((← entries (proofs v)) == 0)
  -- On by default: entries in the cache home, then served from them.
  let first ← run file #[] (env "default" none)
  check "the default run prints differently" (first == off)
  check "the default run wrote no entry" ((← entries (proofs "default")) > 0)
  let second ← run file #[] (env "default" none)
  check "the cached default run prints differently" (second == off)
  -- `SLEAN_PROOF_CACHE_LOG=<absolute path>`: one line per theorem appended to that file, what
  -- the run prints unchanged.
  let logFile := tmp / "proof-cache.log"
  let logged ← run file #[] #[("XDG_CACHE_HOME", some (home "default").toString),
    ("SLEAN_PROOF_CACHE", none), ("SLEAN_PROOF_CACHE_LOG", some logFile.toString)]
  check "the logged cached run prints differently" (logged == off)
  let hits := ((← IO.FS.readFile logFile).splitOn "proof-cache hit ").length - 1
  check s!"the log file records {hits} hits, not 4" (hits == 4)
  -- `SLEAN_PROOF_CACHE_MAX_GB`: under a bound of half what the four entries take, the run that
  -- stores them keeps the directory within it (it collects whenever it wrote a tenth of the
  -- bound, least recently used entries first) and prints what the run with the cache off prints.
  let full ← entryBytes (proofs "default")
  let bound := full / 2
  let bounded ← run file #[] #[("XDG_CACHE_HOME", some (home "bounded").toString),
    ("SLEAN_PROOF_CACHE", none), ("SLEAN_PROOF_CACHE_LOG", none),
    ("SLEAN_PROOF_CACHE_MAX_GB", some (gibString bound))]
  check "the bounded run prints differently" (bounded == off)
  let kept ← entryBytes (proofs "bounded")
  check s!"the bounded directory holds {kept} bytes, over its bound {bound} of {full}"
    (kept ≤ bound + bound / 10 && kept < full)
  -- `--no-proof-cache`.
  let flag ← run file #["--no-proof-cache"] (env "flag" none)
  check "--no-proof-cache prints differently" (flag == off)
  check "--no-proof-cache wrote entries" ((← entries (proofs "flag")) == 0)
  -- `SLEAN_PROOF_CACHE=<dir>`.
  let custom := tmp / "custom"
  let c ← run file #[] (env "moved" (some custom.toString))
  check "SLEAN_PROOF_CACHE=<dir> prints differently" (c == off)
  check "SLEAN_PROOF_CACHE=<dir> wrote no entry there" ((← entries custom) > 0)
  check "SLEAN_PROOF_CACHE=<dir> wrote in the default directory" ((← entries (proofs "moved")) == 0)
  -- An unwritable cache directory: off, the run unaffected.
  IO.FS.createDirAll (proofs "ro")
  IO.setAccessRights (proofs "ro") { user := { read := true, execution := true } }
  let ro ← run file #[] (env "ro" none)
  IO.setAccessRights (proofs "ro") { user := { read := true, write := true, execution := true } }
  check "an unwritable cache directory changes what prints" (ro == off)
  IO.FS.removeDirAll tmp
  IO.println "ok"
