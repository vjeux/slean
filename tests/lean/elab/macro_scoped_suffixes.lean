import Lean
open Lean Meta Elab

/-!
spec 023 FR98: a name Lean makes from another with a suffix (`` declName ++ `splitter ``) has the
suffix before the macro scopes, `f.match_1.splitter._@.….hyg.3`, where the other is one a macro or a
deriving handler made. slean wrote `f.match_1._@.….hyg.3.splitter` for a match's splitter, so a
module it built and one stock Lean built named it differently. Everything prints what reference Lean
prints.
-/

/-- The constants of this file whose name contains `part`. -/
def added (part : String) : CoreM Unit := do
  let ns := (← getEnv).constants.map₂.foldl (init := #[]) fun ns n _ =>
    if ((toString n).splitOn part).length > 1 then ns.push (toString n) else ns
  for n in ns.qsort (· < ·) do IO.println n

/- Definitions a macro names, the splitters of their matches made by `split` (`f`) and by `simp`
(`g`). -/
macro "defs" : command => `(
  def f (n : Nat) (m : Nat) : Nat := match n, m with
    | 0, 0 => 1
    | n + 1, 0 => n
    | _, m => m
  def g (n : Nat) (m : Nat) : Nat := match n, m with
    | 0, 0 => 1
    | 0, m + 1 => m
    | n, _ => n
  theorem f_pos (n m : Nat) : 0 ≤ f n m := by unfold f; split <;> simp
  theorem g_other (n m : Nat) (h : n = 0 → m = 0 → False) (h' : ∀ k, n = 0 → m = k + 1 → False) :
      g n m = n := by simp [g])
defs
#eval added "splitter"

/- A deriving handler's own match, whose name is a fresh one. -/
set_option deriving.beq.linear_construction_threshold 0 in
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons (a : α) (as : Vec α n) : Vec α (n + 1)
  | snoc (as : Vec α n) (a : α) : Vec α (n + 1)
  deriving BEq, ReflBEq, LawfulBEq
#eval added "splitter"
#eval added "match_on_same_ctor"

/- `checkRuleKind`: a rule's antiquotation is one of its kind (`` kind ++ `antiquot ``). -/
#eval show CoreM Unit from do
  let kind ← mkFreshUserName `foo
  IO.println s!"{Command.checkRuleKind kind kind} {Command.checkRuleKind (kind ++ `antiquot) kind}"
  IO.println s!"{Command.checkRuleKind (.str kind "antiquot") kind} {Command.checkRuleKind `foo.antiquot `foo}"

/- The two initializers of a built-in `cbv` simproc (`` declName ++ `declare ``). -/
macro "cbvs" : command => `(
  builtin_cbv_simproc foo (Nat.gcd _ _) := fun _ => return .rfl)
cbvs
#eval added "declare"
