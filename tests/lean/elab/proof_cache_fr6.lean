/-!
spec 038 FR6: the proof-term cache (`SLEAN_PROOF_CACHE`) changes nothing a build prints or
writes to its `.olean`. A child `lean` elaborates the same file with the cache off, then storing
into a fresh cache, then served from it, then from damaged entries (a byte of their checksummed
part flipped), then from swapped entries (each key holding another theorem's well-formed entry,
which the kernel rejects); every run prints what the run without a cache prints and writes the
same `.olean` bytes. Lean itself ignores the variable, so the reference prints `true` throughout.

The child covers a tactic proof, a term proof, a proof that realizes an equation lemma, a proof
naming an earlier theorem, a section variable and a universe, `decide`, `omega` (an auxiliary
theorem), a `match` (an auxiliary definition: never cached), `sorry`, a proof that logs, a
`where` (a lifted `let rec`), an unused `have` in a tactic proof and in a term proof (there the
unused-variables linter warns inside the body: never cached) and an unused theorem argument
(warned from the body's value on a hit too), with `linter.extra.unreachableTactic` on (a cached body has no
tactic info trees for it to read) and a theorem under `linter.unusedVariables.analyzeTactics`
(the linter then reads binder uses from the tactics' info trees), and `split` on a `match`
(its splitter is realized as a compiled definition: never cached). A last file pins a lemma
deprecated after the proof naming it was stored: that proof is elaborated again, so the
deprecation warning shows.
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
  "  split <;> omega"
] ++ "\n"

/-- A file whose lemma becomes deprecated between a storing run and a cached run: the proof that
names it is elaborated again (and warns), as without the cache. -/
def depChild (deprecated : Bool) : String := "\n".intercalate [
  (if deprecated then "@[deprecated \"use trivial\" (since := \"2026-12-13\")] " else "") ++
    "theorem old_lemma : True := trivial",
  "theorem uses_old : True := old_lemma"
] ++ "\n"

def childFile : System.FilePath := "proof_cache_fr6_child.lean"
def cacheDir : System.FilePath := "proof_cache_fr6.cache"

def oleanFile : System.FilePath := "proof_cache_fr6_child.olean"

/-- What the child prints, and the `.olean` it writes. -/
def run (cache? : Option String) (file := childFile) : IO (String × ByteArray) := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-o", oleanFile.toString, file.toString]
    env := #[("SLEAN_PROOF_CACHE", cache?), ("SLEAN_PROOF_CACHE_LOG", none)]
  }
  return (s!"{out.stdout}{out.stderr}exit code {out.exitCode}", ← IO.FS.readBinFile oleanFile)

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
  let report (what : String) (r : String × ByteArray) : IO Unit := do
    IO.println s!"{what} run prints the same: {r.1 == plain.1}"
    IO.println s!"{what} run writes the same .olean: {r.2.data == plain.2.data}"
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
  IO.println s!"deprecated-lemma run writes the same .olean: {depCached.2.data == depPlain.2.data}"
  try IO.FS.removeDirAll cacheDir catch _ => pure ()
