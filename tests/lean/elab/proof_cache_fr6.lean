/-!
spec 038 FR6: the opt-in proof-term cache (`SLEAN_PROOF_CACHE`) changes nothing a build prints.
A child `lean` elaborates the same file without a cache, then storing into a fresh cache, then
served from it, then from damaged entries (every byte of their checksummed part flipped in the
middle), then from swapped entries (each key holding another theorem's well-formed entry, which
the kernel rejects); every run prints what the run without a cache prints. Lean itself ignores
the variable, so the reference prints `true` throughout.

The child covers a tactic proof, a term proof, a proof that realizes an equation lemma, a proof
naming an earlier theorem, a section variable and a universe, `decide`, `omega` (an auxiliary
theorem), a `match` (an auxiliary definition: never cached), `sorry`, a proof that logs, a
`where` (a lifted `let rec`), an unused `have` inside a tactic proof (the unused-variables
linter warns inside the body: never cached) and an unused theorem argument (warned from the
body's value on a hit too), with `linter.extra.unreachableTactic` on (a cached body has no
tactic info trees for it to read).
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
  "  | cons x xs ih => simp"
] ++ "\n"

def childFile : System.FilePath := "proof_cache_fr6_child.lean"
def cacheDir : System.FilePath := "proof_cache_fr6.cache"

def run (cache? : Option String) : IO String := do
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[childFile.toString]
    env := #[("SLEAN_PROOF_CACHE", cache?), ("SLEAN_PROOF_CACHE_LOG", none)]
  }
  return s!"{out.stdout}{out.stderr}exit code {out.exitCode}"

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
  let plain ← run none
  IO.println plain
  let store ← run (some cacheDir.toString)
  IO.println s!"storing run prints the same: {store == plain}"
  let hit ← run (some cacheDir.toString)
  IO.println s!"cached run prints the same: {hit == plain}"
  -- Damaged entries: a miss each (the checksum), then stored again.
  for e in ← entries do
    let b ← IO.FS.readBinFile e
    if b.size > 0 then
      let i := b.size - 1 - (b.size - 1) / 3
      IO.FS.writeBinFile e (b.set! i (b.get! i ^^^ 0xff))
  let damaged ← run (some cacheDir.toString)
  IO.println s!"damaged-entry run prints the same: {damaged == plain}"
  -- Swapped entries: well-formed, but each proves another theorem; the kernel rejects them.
  let es ← entries
  let contents ← es.mapM IO.FS.readBinFile
  for i in [0:es.size] do
    IO.FS.writeBinFile es[i]! contents[(i + 1) % es.size]!
  let swapped ← run (some cacheDir.toString)
  IO.println s!"swapped-entry run prints the same: {swapped == plain}"
  try IO.FS.removeDirAll cacheDir catch _ => pure ()
