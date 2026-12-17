/-!
spec 027 FR17: the native `isDefEq` (Step 3) answers as Meta. A file elaborated in a child
process with `SLEAN_DEBUG=defeq-shadow` reports no differing `isDefEq`: `have` variables left
alone by the pattern assignment (`simpAssignmentArg`'s `getValue?`), a pair's `casesOn` reduced
with its fields in declaration order (`toCtorWhenStructure`'s `mkProjFn`), and a smart-unfolded
`Nat.add` whose match is stuck on a pending instance (`smartUnfoldingReduce?`'s `goMatch`:
`synthPending`, then the match again), two matchers with the same value compared
(`unfoldDefinition?`'s `.const` case unfolds a matcher alone), and an inaccessible pattern's
`succ _` under an index `n + 1` (a constant under metadata, applied: `isOffset?`'s `match_expr`
sees through it, `appFnCleanup`). (The reference prints no shadow counts.)
-/

def dir : System.FilePath := "defeq_shadow_agree_dir"

def src : String := "
example :
  have v :=
    BitVec.ofNat 64 ((BitVec.ofNat (64 - 0) ((BitVec.setWidth 64 (Int64.toBitVec 2)).toNat >>> 0)).toNat >>> 0) - 1;
  have v_1 := BitVec.ofNat 64 ((BitVec.ofNat (64 - 0) (v.toNat >>> 0)).toNat >>> 0) - 1;
  v ≠ v_1
:= by
  cbv
  intro hyp
  trivial

set_option linter.unusedVariables false in
theorem zip_hint (l1 : List α) (l2 : List β) (f : α → β → γ) :
    List.zipWith f l1 l2 = (List.zip l1 l2).mapIdx
      (fun i ⟨a, b⟩ => binderNameHint a f <| binderNameHint b (f a) <| f a b)
  := by simp [List.zip_eq_zipWith, List.map_zipWith]

set_option backward.grind.normalizer false in
example {C : Type} (h : Fin 2 → C) : h (@OfNat.ofNat (Fin (1 + 1)) 0 Fin.instOfNat) = h 0 := by
  grind

theorem filter_singleton' {α : Type} {p : α → Bool} {a : α} :
    [a].filter p = bif p a then [a] else [] :=
  rfl

inductive Fin2' : Nat → Type where
  | fz {n} : Fin2' (n + 1)
  | fs {n} : Fin2' n → Fin2' (n + 1)

open Nat in
def Fin2'.insertPerm : ∀ {n}, Fin2' n → Fin2' n → Fin2' n
  | _, @Fin2'.fz _, @Fin2'.fz _ => .fz
  | _, @Fin2'.fz _, @Fin2'.fs _ j => .fs j
  | _, @Fin2'.fs (succ _) _, @Fin2'.fz _ => .fs .fz
  | _, @Fin2'.fs (succ _) i, @Fin2'.fs _ j =>
    match insertPerm i j with
    | .fz => .fz
    | .fs k => .fs (.fs k)

#check @zip_hint
"

/-- The shadow's counts on standard error: its lines reporting a differing `isDefEq`. -/
def differing (err : String) : List String :=
  (err.splitOn "\n").filter fun l =>
    (l.splitOn "isDefEq").length > 1 && (l.splitOn "differ ").length > 1 &&
      !((l.splitOn "differ 0 ").length > 1)

#eval show IO Unit from do
  IO.FS.createDirAll dir
  let file := dir / "Agree.lean"
  IO.FS.writeFile file src
  let out ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #[file.toString]
    env := #[("SLEAN_DEBUG", some "defeq-shadow")]
  }
  IO.print s!"exit {out.exitCode}\n{out.stdout}"
  match differing out.stderr with
  | [] => IO.println "no differing isDefEq"
  | ls => IO.println s!"differing isDefEq:\n{String.intercalate "\n" ls}"
