/-!
spec 017 FR48: the proof-term cache (`SLEAN_PROOF_CACHE`) changes nothing a build prints or writes
to its `.olean` and `.ilean`. A child `lean` elaborates the same file with the cache off, then
storing into a fresh cache, then served from it, then from damaged entries (a byte of their
checksummed part flipped), then from swapped entries (each key holding another theorem's
well-formed entry: refused, as an entry's checksum covers its key, since the kernel would accept
some, such as one proof of `True` for another); every run prints what the run without a cache
prints and writes the same `.olean` and `.ilean` bytes (a cached body's references are recorded
with its entry). Lean itself ignores the variable, so the reference prints `true` throughout.

The child covers a tactic proof, a term proof, a proof that realizes an equation lemma, a proof
naming an earlier theorem, a section variable and a universe, `decide`, `omega` (an auxiliary
theorem), a `match` (an auxiliary definition: never cached), `sorry`, a proof that logs, a `where`
(a lifted `let rec`), an unused `have` in a tactic proof and in a term proof (there the
unused-variables linter warns inside the body: never cached) and an unused theorem argument (warned
from the body's value on a hit too), with `linter.extra.unreachableTactic` on (a cached body has no
tactic info trees for it to read) and a theorem under `linter.unusedVariables.analyzeTactics` (the
linter then reads binder uses from the tactics' info trees), and `split` on a `match` (its splitter
is realized as a compiled definition: never cached), and `simp [← lemma]` (an auxiliary lemma
`mkAuxLemma` tags `defeq` and caches; the next proof reuses it), and a proof unfolding a definition
its statement names (its auxiliary theorem holds the definition's value's very objects, which a
module writes once: an entry names them by where they lie, and a hit takes them from there). A
further file pins a lemma deprecated after the proof naming it was stored: that proof is elaborated
again, so the deprecation warning shows. Another edits a definition after the proof unfolding it
was stored: the kernel rejects the cached proof, and the theorem is elaborated again. A third
changes a definition from taking a function to taking a structure after a `grind` proof was stored
whose auxiliary theorem names lemmas about it: the theorem's statement is unchanged, and the
cache's check covers the auxiliary theorem's value, so the entry is refused and the theorem is
elaborated again. Three last
files are modules, the last one's theorems
proved by `simp` with a lemma another module tagged: their elaboration records module uses
(`extraModUses`, in the `.olean.private`), which a cached proof replays. A fourth module sets
`doc.verso`: its theorem's docstring is elaborated after the body in the same name generator, and
its `{given}` variables, named after the names the body made, are written to the module (the
`versoDocStringExt` entry, in the `.olean.server`); such a file elaborates every proof, so the
cached run writes the uncached run's three parts. A last file's `#eval` elaborates a theorem
again in a frontend of its own and counts its tactic info nodes, as subverso's highlighting reads
them: code that reads info trees as it runs holds a `FullInfoGuard`, under which no body is
served, so the cached run counts what the uncached one does. A program run with `lean --run`
does the same through the frontend API, outside any batch elaboration (as subverso's
`extract-mod` does before highlighting a module from its info trees): no hit there either, so its
runs after the first count what the first did.
-/

def child : String := "\n".intercalate [
  "set_option linter.extra.unreachableTactic true",
  "theorem t1 (n : Nat) : n + 0 = n := by simp",
  "theorem t2 (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩",
  "def f (n : Nat) : Nat := n + 1",
  "theorem t3 : f 1 = 2 := by simp [f]",
  "theorem t4 : f 1 = 2 ∧ True := ⟨t3, trivial⟩",
  "universe u",
  "variable {α : Sort u} in",
  "theorem t5 (a : α) : a = a := by rfl",
  "theorem t6 : 10 < 20 := by decide",
  "theorem t7 (n : Nat) (h : n > 0) : n ≠ 0 := by omega",
  "theorem t8 (n : Nat) : n = n := match n with",
  "  | 0 => rfl",
  "  | _ + 1 => rfl",
  "theorem t9 : 1 = 2 := sorry",
  "theorem t10 : True := by trace \"hello\"; trivial",
  "theorem t11 : True := aux where aux : True := trivial",
  "theorem t12 : True := by",
  "  have h : 1 = 1 := rfl",
  "  trivial",
  "theorem t13 (n : Nat) (unused : n = n) : n + 1 = 1 + n := by",
  "  rw [Nat.add_comm]",
  "theorem t14 (xs : List Nat) : (xs ++ []).length = xs.length := by",
  "  induction xs with",
  "  | nil => rfl",
  "  | cons x xs ih => simp",
  "theorem t15 : True :=",
  "  have h : 1 = 1 := rfl",
  "  trivial",
  "set_option linter.unusedVariables.analyzeTactics true in",
  "theorem t16 (n : Nat) (h : n = 1) : n + 1 = 2 := by",
  "  subst h",
  "  rfl",
  "def g (n : Nat) : Nat := match n with",
  "  | 0 => 1",
  "  | k + 1 => k",
  "theorem t17 (n : Nat) : g n ≤ n + 1 := by",
  "  unfold g",
  "  split <;> omega",
  "def dbl (n : Nat) : Nat := n + n",
  "theorem dbl_def (n : Nat) : dbl n = n + n := rfl",
  "theorem t18 (n : Nat) (h : dbl n = 4) : n + n = 4 := by simp [← dbl_def, h]",
  "theorem t19 (n : Nat) (h : dbl n = 6) : n + n = 6 := by simp [← dbl_def, h]",
  "def bigMin : Int := -9223372036854775808",
  "theorem t20 (x : Int) (h : x < bigMin) : x < -9223372036854775807 := by",
  "  unfold bigMin at h; omega"
] ++ "\n"

/-- A file whose lemma becomes deprecated between a storing run and a cached run: the proof that
names it is elaborated again (and warns), as without the cache. -/
def depChild (deprecated : Bool) : String := "\n".intercalate [
  (if deprecated then "@[deprecated \"use trivial\" (since := \"2026-12-13\")] " else "") ++
    "theorem old_lemma : True := trivial",
  "theorem uses_old : True := old_lemma"
] ++ "\n"

/-- A theorem proved by unfolding `f` and `h`: once `h` is edited, its cached proof's equation
lemmas no longer fit and the kernel rejects it, so the theorem is elaborated again (another
disjunct holds). -/
def editChild (k : Nat) : String := "\n".intercalate [
  s!"def h (n : Nat) : Nat := n + {k}",
  "def f (n : Nat) : Nat := h n",
  "theorem w : f 1 = 2 ∨ f 1 = 3 := by simp [f, h]"
] ++ "\n"

/-- A theorem whose `grind` proof becomes an auxiliary theorem (`abstractProof`) naming lemmas
about `run`, which an edit then changes from taking a function to taking a structure. The theorem's
statement stays the same, but the stored auxiliary theorem's value no longer checks (an application
type mismatch). The cache's check covers that value too, so the entry is refused and the theorem is
elaborated again, as without the cache. -/
def auxEditChild (structured : Bool) : String :=
  let defs := if structured then [
    "structure Impl where",
    "  f : Nat → Nat",
    "def run (i : Impl) (n : Nat) : Nat := i.f n",
    "def q (n : Nat) : Nat := run ⟨fun k => k + 1⟩ n",
    "theorem q_def (n : Nat) : q n = run ⟨fun k => k + 1⟩ n := rfl",
    "theorem run_eq (i : Impl) (n : Nat) : run i n = i.f n := rfl"
  ] else [
    "def run (f : Nat → Nat) (n : Nat) : Nat := f n",
    "def q (n : Nat) : Nat := run (fun k => k + 1) n",
    "theorem q_def (n : Nat) : q n = run (fun k => k + 1) n := rfl",
    "theorem run_eq (f : Nat → Nat) (n : Nat) : run f n = f n := rfl"
  ]
  "\n".intercalate (defs ++ ["theorem w (n : Nat) : q n = n + 1 := by grind [q_def, run_eq]"]) ++
    "\n"

/-- Three modules: `ProofCacheFr6A` states a lemma, `ProofCacheFr6C` makes it `@[simp]`, and
`ProofCacheFr6B`'s public theorem is proved by `simp` with it, so its elaboration records module
uses (`extraModUses`, in the `.olean.private`) that a cached proof must replay. -/
def modA : String :=
  "module\n\npublic theorem pcFr6Two (n : Nat) : n * 2 = n + n := by omega\n"
def modC : String :=
  "module\n\npublic import ProofCacheFr6A\n\nattribute [simp] pcFr6Two\n"
def modB : String := "\n".intercalate [
  "module",
  "public import ProofCacheFr6C",
  "public theorem pcFr6Use (n : Nat) : n * 2 = n + n := by",
  "  simp only [pcFr6Two]",
  "public theorem pcFr6Use2 (n : Nat) : (n * 2 = n + n) ∧ True := by",
  "  refine ⟨?_, trivial⟩",
  "  first",
  "  | (simp only [pcFr6Two]; fail)",
  "  | omega"
] ++ "\n"

/-- A `doc.verso` module whose theorem's docstring is elaborated after its `omega` body. -/
def modD : String := "\n".intercalate [
  "module",
  "set_option doc.verso true",
  "/--",
  "For any {given}`a : Nat` and {given}`b : Nat` with {lean}`a < b`, {lean}`a + 1 ≤ b`.",
  "-/",
  "public theorem pcFr6Verso (a b : Nat) (h : a < b) : a + 1 ≤ b := by",
  "  omega"
] ++ "\n"

/-- A file whose `#eval` elaborates `pcInfo` in a frontend of its own (`Elab.async` on, its info
trees gathered from the snapshot tasks) and prints how many tactic info nodes they hold. -/
def infoChild : String := r#"import Lean
open Lean Elab Command Frontend

def src : String :=
  "theorem pcInfo (n : Nat) : n + 0 = n := by\n  induction n with\n  | zero => rfl\n  | succ n ih => simp\n"

def tacticInfos : CommandElabM Nat := do
  let inputCtx := Parser.mkInputContext src "<input>"
  let (_, parserState, msgs) ← Parser.parseHeader inputCtx
  let commandState : Command.State :=
    { env := (← getEnv), maxRecDepth := (← get).maxRecDepth, messages := msgs }
  let sc := commandState.scopes[0]!
  let scopes := { sc with opts := sc.opts.setBool `Elab.async true } :: commandState.scopes.tail!
  let commandState := { commandState with scopes }
  let act : FrontendM (Task (Option InfoState)) := do
    updateCmdPos
    let cmdState ← getCommandState
    let scope := cmdState.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let (cmd, ps, _) := Parser.parseCommand (← getInputContext) pmctx (← getParserState) {}
    setParserState ps
    runCommandElabM <| setInfoState { enabled := true }
    setCommandState { (← getCommandState) with snapshotTasks := #[] }
    runCommandElabM <| elabCommandTopLevel cmd
    let st ← getCommandState
    let tree := Language.SnapshotTree.mk { diagnostics := .empty } st.snapshotTasks
    let allDone ← tree.waitAll
    return allDone.bind fun () => st.infoState.substituteLazy.map some
  let (t, _) ← act.run { inputCtx } |>.run { commandState, parserState, cmdPos := parserState.pos }
  let some is := t.get | return 0
  return is.trees.foldl (init := 0) fun n tr =>
    n + tr.foldInfo (init := 0) fun _ i acc => if i matches .ofTacticInfo .. then acc + 1 else acc

#eval show CommandElabM Unit from do
  logInfo m!"tactic info nodes: {← tacticInfos}"
"#

/-- A program (run with `lean --run`) that elaborates the theorem of the file it is given through the
frontend API, `Elab.async` on, outside any batch elaboration, and prints how many tactic info nodes
its info trees hold. -/
def runnerChild : String := r#"import Lean
open Lean Elab Command Frontend

unsafe def main (args : List String) : IO UInt32 := do
  let sysroot := ((← IO.appPath).parent.bind (·.parent)).getD "."
  initSearchPath sysroot
  enableInitializersExecution
  let src ← IO.FS.readFile args[0]!
  let inputCtx := Parser.mkInputContext src args[0]!
  let (_, parserState, msgs) ← Parser.parseHeader inputCtx
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let commandState : Command.State := { env, maxRecDepth := defaultMaxRecDepth, messages := msgs }
  let sc := commandState.scopes[0]!
  let scopes := { sc with opts := sc.opts.setBool `Elab.async true } :: commandState.scopes.tail!
  let commandState := { commandState with scopes }
  let act : FrontendM (Task (Option InfoState)) := do
    updateCmdPos
    let cmdState ← getCommandState
    let scope := cmdState.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let (cmd, ps, _) := Parser.parseCommand (← getInputContext) pmctx (← getParserState) {}
    setParserState ps
    runCommandElabM <| setInfoState { enabled := true }
    setCommandState { (← getCommandState) with snapshotTasks := #[] }
    runCommandElabM <| elabCommandTopLevel cmd
    let st ← getCommandState
    let tree := Language.SnapshotTree.mk { diagnostics := .empty } st.snapshotTasks
    let allDone ← tree.waitAll
    return allDone.bind fun () => st.infoState.substituteLazy.map some
  let (t, _) ← act.run { inputCtx } |>.run { commandState, parserState, cmdPos := parserState.pos }
  let n := match t.get with
    | none => 0
    | some is => is.trees.foldl (init := 0) fun n tr =>
      n + tr.foldInfo (init := 0) fun _ i acc => if i matches .ofTacticInfo .. then acc + 1 else acc
  IO.println s!"tactic info nodes: {n}"
  return 0
"#

/-- A proof that prints (`IO.println` in a tactic, which `Elab.async` reports as a message at
the command): a hit would print nothing, so its body is never stored. -/
def printsChild : String :=
  "import Lean\nopen Lean Elab Tactic\nset_option Elab.async true\n\n" ++
  "theorem pcPrints : True := by\n  run_tac (IO.println \"printed inside the proof\" : IO Unit)\n" ++
  "  trivial\n"

/-- The theorem the program elaborates. -/
def runnerThm : String :=
  "theorem pcRun (n : Nat) : n * 1 = n := by\n  induction n with\n  | zero => rfl\n  | succ n ih => simp\n"

/-- What `lean --run` of the program prints for the theorem's file. -/
def runProgram (cache? : Option String) : IO String := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["--run", "proof_cache_fr6_runner.lean", "proof_cache_fr6_thm.lean"]
    env := #[("SLEAN_PROOF_CACHE", cache?), ("SLEAN_LOG", none),
      ("SLEAN_TUNE", some "proof-cache-min-ms=0")]
  }
  return s!"{out.stdout}{out.stderr}exit code {out.exitCode}"

/-- What a child `lean` prints compiling the module `file` (rooted here, with this directory on
the search path), and the three `.olean` parts it writes to `out`. -/
def runModule (cache? : Option String) (file out : String) : IO (String × Array ByteArray) := do
  let cwd ← IO.currentDir
  let path := match ← IO.getEnv "LEAN_PATH" with
    | some p => s!"{cwd}:{p}"
    | none => cwd.toString
  let o ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["--root=.", "-o", out, file]
    env := #[("SLEAN_PROOF_CACHE", cache?), ("SLEAN_LOG", none),
      ("SLEAN_TUNE", some "proof-cache-min-ms=0"), ("LEAN_PATH", some path)]
  }
  let parts ← #[out, out ++ ".server", out ++ ".private"].mapM (IO.FS.readBinFile ⟨·⟩)
  return (s!"{o.stdout}{o.stderr}exit code {o.exitCode}", parts)

def childFile : System.FilePath := "proof_cache_fr6_child.lean"
def cacheDir : System.FilePath := "proof_cache_fr6.cache"

def oleanFile : System.FilePath := "proof_cache_fr6_child.olean"
def ileanFile : System.FilePath := "proof_cache_fr6_child.ilean"

/-- What the child prints, and the `.olean` and `.ilean` it writes. -/
def run (cache? : Option String) (file := childFile) : IO (String × ByteArray × ByteArray) := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-o", oleanFile.toString, "-i", ileanFile.toString, file.toString]
    env := #[("SLEAN_PROOF_CACHE", cache?), ("SLEAN_LOG", none),
      ("SLEAN_TUNE", some "proof-cache-min-ms=0")]
  }
  return (s!"{out.stdout}{out.stderr}exit code {out.exitCode}", ← IO.FS.readBinFile oleanFile,
    ← IO.FS.readBinFile ileanFile)

def entries : IO (Array System.FilePath) := do
  if !(← cacheDir.pathExists) then
    return #[]
  let all ← cacheDir.walkDir
  let files ← all.filterM fun p => return !(← p.isDir)
  return files.qsort (·.toString < ·.toString)

#eval show IO Unit from do
  if ← cacheDir.pathExists then
    IO.FS.removeDirAll cacheDir
  IO.FS.writeFile childFile child
  let plain ← run (some "0")
  IO.println plain.1
  let report (what : String) (r : String × ByteArray × ByteArray) : IO Unit := do
    IO.println s!"{what} run prints the same: {r.1 == plain.1}"
    IO.println s!"{what} run writes the same .olean: {r.2.1.data == plain.2.1.data}"
    IO.println s!"{what} run writes the same .ilean: {r.2.2.data == plain.2.2.data}"
  report "storing" (← run (some cacheDir.toString))
  report "cached" (← run (some cacheDir.toString))
  -- Damaged entries: a miss each (the checksum), then stored again.
  for e in ← entries do
    let b ← IO.FS.readBinFile e
    if b.size > 0 then
      let i := b.size - 1 - (b.size - 1) / 3
      IO.FS.writeBinFile e (b.set! i (b.get! i ^^^ 0xff))
  report "damaged-entry" (← run (some cacheDir.toString))
  -- Swapped entries: well-formed, but each proves another theorem; the kernel rejects them.
  let es ← entries
  let contents ← es.mapM IO.FS.readBinFile
  for i in [0:es.size] do
    IO.FS.writeBinFile es[i]! contents[(i + 1) % es.size]!
  report "swapped-entry" (← run (some cacheDir.toString))
  -- A lemma deprecated after the proof naming it was stored.
  let depFile : System.FilePath := "proof_cache_fr6_dep.lean"
  IO.FS.writeFile depFile (depChild false)
  let _ ← run (some cacheDir.toString) depFile
  IO.FS.writeFile depFile (depChild true)
  let depPlain ← run (some "0") depFile
  IO.println depPlain.1
  let depCached ← run (some cacheDir.toString) depFile
  IO.println s!"deprecated-lemma run prints the same: {depCached.1 == depPlain.1}"
  let same (a b : ByteArray) : Bool := a.data == b.data
  IO.println s!"deprecated-lemma run writes the same .olean: {same depCached.2.1 depPlain.2.1}"
  IO.println s!"deprecated-lemma run writes the same .ilean: {same depCached.2.2 depPlain.2.2}"
  -- A definition edited after the proof unfolding it was stored.
  let editFile : System.FilePath := "proof_cache_fr6_edit.lean"
  IO.FS.writeFile editFile (editChild 1)
  let _ ← run (some cacheDir.toString) editFile
  IO.FS.writeFile editFile (editChild 2)
  let editPlain ← run (some "0") editFile
  IO.println editPlain.1
  let editCached ← run (some cacheDir.toString) editFile
  IO.println s!"edited-definition run prints the same: {editCached.1 == editPlain.1}"
  IO.println s!"edited-definition run writes the same .olean: {same editCached.2.1 editPlain.2.1}"
  IO.println s!"edited-definition run writes the same .ilean: {same editCached.2.2 editPlain.2.2}"
  -- A definition edited after a proof whose auxiliary theorem names it was stored.
  let auxFile : System.FilePath := "proof_cache_fr6_aux.lean"
  IO.FS.writeFile auxFile (auxEditChild false)
  let _ ← run (some cacheDir.toString) auxFile
  IO.FS.writeFile auxFile (auxEditChild true)
  let auxPlain ← run (some "0") auxFile
  IO.println auxPlain.1
  let auxCached ← run (some cacheDir.toString) auxFile
  IO.println s!"edited-auxiliary run prints the same: {auxCached.1 == auxPlain.1}"
  IO.println s!"edited-auxiliary run writes the same .olean: {same auxCached.2.1 auxPlain.2.1}"
  IO.println s!"edited-auxiliary run writes the same .ilean: {same auxCached.2.2 auxPlain.2.2}"
  -- Module uses: the cached run writes the same three `.olean` parts.
  IO.FS.writeFile "ProofCacheFr6A.lean" modA
  IO.FS.writeFile "ProofCacheFr6C.lean" modC
  IO.FS.writeFile "ProofCacheFr6B.lean" modB
  let _ ← runModule (some "0") "ProofCacheFr6A.lean" "ProofCacheFr6A.olean"
  let _ ← runModule (some "0") "ProofCacheFr6C.lean" "ProofCacheFr6C.olean"
  let modPlain ← runModule (some "0") "ProofCacheFr6B.lean" "proof_cache_fr6_b.olean"
  IO.println modPlain.1
  let _ ← runModule (some cacheDir.toString) "ProofCacheFr6B.lean" "proof_cache_fr6_b.olean"
  let modCached ← runModule (some cacheDir.toString) "ProofCacheFr6B.lean" "proof_cache_fr6_b.olean"
  IO.println s!"module-uses run prints the same: {modCached.1 == modPlain.1}"
  let same := modCached.2.map (·.data) == modPlain.2.map (·.data)
  IO.println s!"module-uses run writes the same .olean parts: {same}"
  -- A Verso docstring elaborated after the body: the cached run writes the same parts.
  IO.FS.writeFile "ProofCacheFr6D.lean" modD
  let versoPlain ← runModule (some "0") "ProofCacheFr6D.lean" "proof_cache_fr6_d.olean"
  let _ ← runModule (some cacheDir.toString) "ProofCacheFr6D.lean" "proof_cache_fr6_d.olean"
  let versoCached ←
    runModule (some cacheDir.toString) "ProofCacheFr6D.lean" "proof_cache_fr6_d.olean"
  IO.println s!"verso-docstring run prints the same: {versoCached.1 == versoPlain.1}"
  let same := versoCached.2.map (·.data) == versoPlain.2.map (·.data)
  IO.println s!"verso-docstring run writes the same .olean parts: {same}"
  -- An `#eval` reading the info trees of a theorem it elaborates in a frontend of its own.
  let infoFile : System.FilePath := "proof_cache_fr6_info.lean"
  IO.FS.writeFile infoFile infoChild
  let infoPlain ← run (some "0") infoFile
  IO.println infoPlain.1
  let _ ← run (some cacheDir.toString) infoFile
  let infoCached ← run (some cacheDir.toString) infoFile
  IO.println s!"info-tree-reading run prints the same: {infoCached.1 == infoPlain.1}"
  -- A proof that prints: every run prints it, the first and those after (no hit).
  let printsFile : System.FilePath := "proof_cache_fr6_prints.lean"
  IO.FS.writeFile printsFile printsChild
  let printsPlain ← run (some "0") printsFile
  IO.println printsPlain.1
  let printsFirst ← run (some cacheDir.toString) printsFile
  let printsAgain ← run (some cacheDir.toString) printsFile
  IO.println s!"printing-proof runs print the same: {printsFirst.1 == printsPlain.1 && printsAgain.1 == printsPlain.1}"
  -- A program reading the info trees of a theorem it elaborates through the frontend API.
  IO.FS.writeFile "proof_cache_fr6_runner.lean" runnerChild
  IO.FS.writeFile "proof_cache_fr6_thm.lean" runnerThm
  let runPlain ← runProgram (some "0")
  IO.println runPlain
  let runFirst ← runProgram (some cacheDir.toString)
  let runAgain ← runProgram (some cacheDir.toString)
  IO.println s!"program runs print the same: {runFirst == runPlain && runAgain == runPlain}"
  try IO.FS.removeDirAll cacheDir catch _ => pure ()
