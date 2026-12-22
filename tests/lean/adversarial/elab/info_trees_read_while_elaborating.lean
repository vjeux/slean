import Lean
/-!
Adversarial elaborator test (spec 006 FR16, spec 023 FR8): a program of the file reads what the elaborator
records of the command it is in (its info trees): a tactic, a term elaborator, `run_tac`, `by_elab`, `run_elab`,
`run_cmd`, `#eval`, a simproc, a command around another one, one whose name is in Lean's own namespace, and an
elaborator put in place of Lean's. No editor is attached, no linter is registered: every node is there as in
Lean, the completions and the state before each tactic included.
-/
open Lean Elab

namespace Adv

/-- The nodes by kind; of a tactic's, its goals before and after and whether each context is empty. -/
partial def count (t : InfoTree) (m : Std.TreeMap String Nat := {}) : Std.TreeMap String Nat :=
  match t with
  | .context _ t => count t (m.alter "context" fun n => some (n.getD 0 + 1))
  | .hole _ => m.alter "hole" fun n => some (n.getD 0 + 1)
  | .node i ts =>
    let k := match i with
      | .ofTacticInfo t => s!"tactic {t.goalsBefore.length}/{t.goalsAfter.length}/{t.mctxBefore.decls.isEmpty}/{t.mctxAfter.decls.isEmpty}"
      | .ofTermInfo _ => "term" | .ofPartialTermInfo _ => "partialTerm" | .ofCommandInfo _ => "command"
      | .ofMacroExpansionInfo _ => "macro" | .ofOptionInfo _ => "option" | .ofErrorNameInfo _ => "errorName"
      | .ofFieldInfo _ => "field" | .ofCompletionInfo _ => "completion" | .ofUserWidgetInfo _ => "widget"
      | .ofCustomInfo _ => "custom" | .ofFVarAliasInfo _ => "alias" | .ofFieldRedeclInfo _ => "fieldRedecl"
      | .ofDelabTermInfo _ => "delab" | .ofChoiceResolutionInfo _ => "choice" | .ofChoiceInfo _ => "choices" | .ofDocInfo _ => "doc"
      | .ofDocElabInfo _ => "docElab"
    ts.foldl (fun m t => count t m) (m.alter k fun n => some (n.getD 0 + 1))

def say (what : String) (ts : List InfoTree) : String :=
  s!"{what}: " ++ ", ".intercalate ((ts.foldl (fun m t => count t m) {}).toList.map fun (k, n) => s!"{k} {n}")

elab "watch_tac " t:tacticSeq : tactic => do
  let n := (← getInfoState).trees.size
  Tactic.evalTactic t
  logInfo (say "tactic" ((← getInfoState).trees.toList.drop n))

elab "watch% " e:term : term <= ty => do
  let n := (← getInfoState).trees.size
  let e ← Term.elabTermEnsuringType e ty
  Term.synthesizeSyntheticMVarsNoPostponing
  logInfo (say "term" ((← getInfoState).trees.toList.drop n))
  return e

elab "watch_cmd " c:command : command => do
  let n := (← getInfoState).trees.size
  Command.elabCommand c
  logInfo (say "command" ((← getInfoState).trees.toList.drop n))

end Adv

namespace Lean.Elab.Command
elab "watch_lean_cmd " c:command : command => do
  let n := (← getInfoState).trees.size
  elabCommand c
  logInfo (Adv.say "command in Lean's namespace" ((← getInfoState).trees.toList.drop n))
end Lean.Elab.Command

structure S where
  x : Nat
  y : Nat := 2

theorem a (n k : Nat) (h : n = k) : k = n ∧ n + 0 = n := by
  watch_tac
    constructor
    · exact h.symm
    · first
      | exact Nat.le_refl n
      | simp

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor <;> watch_tac assumption

/-- What came before the tactic that looks. -/
example (n k : Nat) (h : n = k) : k = n := by
  have h2 := h
  have h3 : k = n := by first | exact h | exact h2.symm
  run_tac do logInfo (Adv.say "run_tac" (← getInfoState).trees.toList)
  exact h3

example (n k : Nat) (h : n = k) : k = n := by
  grind only
  run_tac do logInfo (Adv.say "after grind" (← getInfoState).trees.toList)

def b (n k : Nat) : Nat := watch%
    let s : S := { x := n }
    have h : n + 0 = n := by
      have h : n + 0 = n := Nat.add_zero n
      first
      | exact h
      | simp
    have h2 : s.x = n ∧ True := by constructor <;> simp [s]
    s.x + k.succ + (n - 1)

example : List Nat := watch% [1, 2, 3].map (·.succ)
example (s : S) : Nat := watch% s.x
example (s : S) : Nat := watch% (s |>.x)

example : Nat := by_elab do
  let e ← Term.elabTerm (← `([1, 2].length + (3).succ)) none
  logInfo (Adv.say "by_elab" (← getInfoState).trees.toList)
  return e

run_elab do
  let _ ← Term.elabTerm (← `([1, 2].length + (3).succ)) none
  logInfo (Adv.say "run_elab" (← getInfoState).trees.toList)

run_cmd do
  Command.elabCommand (← `(theorem g2 (h : 1 = 2) : False := by simp at h))
  logInfo (Adv.say "run_cmd" (← getInfoState).trees.toList)

#eval show Command.CommandElabM Unit from do
  Command.elabCommand (← `(theorem g3 (h : 1 = 2) : False := by simp at h))
  logInfo (Adv.say "eval" (← getInfoState).trees.toList)

simproc_decl watchSimp (Nat.succ _) := fun _ => do
  logInfo (Adv.say "simproc" (← getInfoState).trees.toList)
  return .continue

example (n : Nat) (h : n = 1) : n.succ = 2 := by
  have h2 := h
  simp only [watchSimp, h2]

watch_cmd def c (n : Nat) (s : S) : Nat := (by exact n) + s.y
watch_cmd theorem c2 (h : 1 = 2) : False := by
  simp at h
watch_cmd open Nat in
#check succ

watch_lean_cmd def d (n : Nat) (s : S) : Nat := (by exact n) + s.y
watch_lean_cmd theorem d2 (h : 1 = 2) : False := by
  simp at h

set_option linter.all false

watch_lean_cmd theorem d3 (h : 1 = 2) : False := by
  simp at h
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor <;> watch_tac assumption

/-- In place of Lean's. -/
@[command_elab Lean.Parser.Command.declaration] def Adv.mine : Command.CommandElab := fun stx => do
  let n := (← getInfoState).trees.size
  Command.elabDeclaration stx
  logInfo (Adv.say "replaced" ((← getInfoState).trees.toList.drop n))

def f (n : Nat) (s : S) : Nat := (by exact n) + s.y
theorem f2 (h : 1 = 2) : False := by
  simp at h
