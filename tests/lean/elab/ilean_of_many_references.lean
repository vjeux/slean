import Lean
/-!
spec 023 FR2: what a file's `.ilean` says takes time in proportion to it: a hypothesis that `rw … at h` moves becomes an alias of the
one before it, and so does each hypothesis after `h`; and one name can be used in very many places. The file is compiled by a `lean`
of its own, and its `.ilean` is looked at whole.
-/
open Lean System

/-- `lean` on `name`, in milliseconds. -/
def run (dir : FilePath) (name : String) (args : Array String) : IO Nat := do
  let start ← IO.monoMsNow
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := args.push s!"{name}.lean", cwd := dir }
  unless out.exitCode == 0 do throw <| .userError s!"{name}: {out.exitCode} {out.stdout} {out.stderr}"
  return (← IO.monoMsNow) - start

/-- The `.ilean` of `text`, in at most three times what the file takes without it, and ten seconds. -/
def lean (dir : FilePath) (name text : String) : IO String := do
  IO.FS.writeFile (dir / s!"{name}.lean") text
  let without ← run dir name #[]
  let took ← run dir name #["-i", s!"{name}.ilean"]
  if took > 3 * without + 10000 then throw <| .userError s!"{name}: {took} ms, {without} ms without an .ilean"
  IO.FS.readFile (dir / s!"{name}.ilean")

/-- The names that `ilean` has references for, each with how many, and the hash of all of it. -/
def shown (ilean : String) (most : Nat := 1000) : Except String (List String) := do
  let refs ← (← Json.parse ilean).getObjVal? "references"
  let refs ← refs.getArr?
  let all ← (List.range (refs.size / 2)).mapM fun i => do
    let (id, info) := (refs[2 * i]!.compress, refs[2 * i + 1]!)
    let uses ← (← info.getObjVal? "usages").getArr?
    let is ← info.getObjVal? "definition"
    return s!"{id} {is.compress} {uses.size} {(uses.toList.take 3).map (·.compress)} {info.compress.hash}"
  return all.take most ++ [s!"{all.length}"]

def show_ (r : Except String (List String)) : IO Unit := do for l in ← IO.ofExcept r do IO.println l

#eval show IO Unit from IO.FS.withTempDir fun dir => do
  -- Few: aliases of aliases, a `match` that names again, a variable that `where` makes a constant too, and `do`'s.
  show_ (shown (← lean dir "Few" "
theorem a (x y z : Nat) (h : x = y) (k : y = z) (u : x = x) : x = z := by
  rw [k] at h
  rw [← k] at h
  rw [k] at h
  exact h
def b (n : Nat) (h : n > 0) : Nat :=
  match n, h with
  | m + 1, h' => m + c m
where c (i : Nat) : Nat := i + n
def d (xs : List Nat) : Nat := Id.run do
  let mut s := 0
  for x in xs do
    s := s + x
    s := s * 2
  return s
theorem e (p q : Prop) : p ∧ q → q ∧ p
  | ⟨hp, hq⟩ => ⟨hq, hp⟩
"))
  -- Many aliases: 200 theorems of 40 steps, each with 8 hypotheses after the one that moves.
  let hyps := " ".intercalate ((List.range 8).map fun i => s!"(k{i} : y = z)")
  let steps := "\n".intercalate ((List.range 20).map fun _ => "  rw [e] at h\n  rw [← e] at h")
  let many := "\n".intercalate ((List.range 200).map fun i => s!"theorem t{i} (x y z : Nat) (e : y = z) (h : x = y) {hyps} : x = y := by\n{steps}\n  exact h")
  show_ (shown (most := 12) (← lean dir "Aliases" many))
  -- Many uses of one name, and many names at one place.
  let uses := "\n".intercalate ((List.range 500).map fun _ => s!"export Nat ({" ".intercalate ((List.range 200).map fun _ => "add")})")
  show_ (shown (← lean dir "Uses" uses))
  let place := "\n".intercalate ((List.range 20).map fun _ => "example (h : 1 = 1) : 1 = 1 := by\n  iterate 200 (replace h := h)\n  exact h")
  show_ (shown (← lean dir "Place" place))
