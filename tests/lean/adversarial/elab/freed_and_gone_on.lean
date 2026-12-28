-- check-output
import Lean
/-!
Adversarial test (spec 003 FR17): a file that elaborates in an environment of its own, which it then frees, and whose module file it
empties or writes over. It goes on after that, and says what it says without all this. What slean keeps for the next command, on a
thread (`whnf`'s answers about names, the extensions' states) or for the process (the parsers of the categories), was made with names
that lie in the freed file. (Red first: slean 1.24.0 ended by a signal at the next definition by cases, every time.)
-/
open Lean Meta

namespace Far
def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2
theorem double_zero : double 0 = 0 := rfl
class Even (n : Nat) where half : Nat
instance : Even 4 := ⟨2⟩
declare_syntax_cat far
syntax "some " num : far
syntax "far " far : term
end Far

/-- What is done to the module's file once its environment is freed. -/
inductive Spoilt where
  | emptied | ones | left

/-- Writes `env` as the module `Far<n>`, imports that, asks for a normal form, a simplified term, an instance and the syntax of a term there,
frees the environment and spoils the file. (None of the module's own code runs: stock Lean's interpreter keeps names for the process, and
ends by a signal at the next one that it looks up, once the file is empty.) -/
unsafe def farUnsafe (env : Environment) (n : Nat) (then_ : Spoilt) : IO String := do
  let dir ← IO.FS.createTempDir
  let file := dir / s!"Far{n}.olean"
  writeModule env file
  let before ← searchPathRef.get
  searchPathRef.set (before ++ [dir])
  enableInitializersExecution
  let says ← do
    -- (The packages come first: stock Lean keeps the names by which it found one, and would have those in the module's own list of imports.)
    let modules := #[`Init, `Std, `Lean, Name.mkSimple s!"Far{n}"]
    let env ← importModules (loadExts := true) (modules.map ({ module := · })) {}
    let act : MetaM String := do
      let double (n : Nat) := mkApp (mkConst `Far.double) (mkNatLit n)
      let ctx ← Simp.mkContext (simpTheorems := #[← ({} : SimpTheorems).addDeclToUnfold `Far.double])
      let (r, _) ← simp (double 3) ctx
      let inst ← synthInstance (mkApp (mkConst `Far.Even) (mkRawNatLit 4))
      let .ok stx := Parser.runParserCategory (← getEnv) `term "far some 5" | throwError "no term"
      return s!"{← ppExpr r.expr}; {← whnf (double 2)}; {← ppExpr inst}; {stx.getKind}"
    let (says, left, _) ← act.toIO { fileName := "", fileMap := default } { env }
    -- (For each equation that `simp` added there are tasks yet: the kernel's check, and what is said if something went wrong. One that still runs
    -- reads what is freed here, and stock Lean ends by a signal.)
    discard <| IO.wait left.env.checked
    discard <| IO.wait (← (Language.SnapshotTree.mk default left.snapshotTasks).waitAll)
    env.freeRegions
    pure says
  match then_ with
  | .emptied => IO.FS.writeFile file ""
  | .ones =>
    let size := (← file.metadata).byteSize.toNat
    let h ← IO.FS.Handle.mk file .readWrite
    h.write (ByteArray.mk (Array.replicate size 1))
    h.flush
  | .left => pure ()
  IO.FS.removeDirAll dir
  searchPathRef.set before
  return says
@[implemented_by farUnsafe] opaque elsewhere (env : Environment) (n : Nat) (then_ : Spoilt) : IO String

run_cmd logInfo (← elsewhere (← getEnv) 0 .emptied)

/-! What follows needs what was kept. -/
macro_rules | `(far some $n) => `($n + 1)
def three : Nat → Nat
  | 0 => 3
  | n + 1 => three n
example : three 2 = 3 := by simp [three]
example (n : Nat) (h : n + 0 = 3) : n = 3 := by simpa using h
#check (far some 5 : Nat)
#eval (far some 5 : Nat)

run_cmd logInfo (← elsewhere (← getEnv) 1 .ones)

declare_syntax_cat near
syntax "two" : near
syntax "near " near : term
macro_rules | `(near two) => `(2)
def four : Nat → Nat
  | 0 => near two + 2
  | n + 1 => four n
example : four 1 = 4 := by simp [four]
#eval four 7
instance : Far.Even 6 := ⟨3⟩
#synth Far.Even 6
#synth Far.Even 4

run_cmd logInfo (← elsewhere (← getEnv) 2 .left)
theorem last (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor <;> assumption
#print axioms last
