import Lean
import Std.Time
/-!
An instance handed on as a value, not used in its place, answers by its own function, and compiled code nowhere else asks for that one. For six
causes slean's port of it gave something else than Lean's definition, so `rfl` and `native_decide` saw two values.
(specs/002-port-structure/spec.md, FR36)
-/
open Lean Meta Elab Command Compiler LCNF

/-- `copy_of a as b`: the definition of `a`, compiled anew under the name `b`. -/
elab "copy_of " a:ident " as " b:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let some (.defnInfo v) := (← getEnv).find? n | throwError "no definition"
  liftCoreM <| addAndCompile (.defnDecl { v with name := b.getId })

/-! How many pieces a `Format` is made of. -/
def pieces : Std.Format → Nat
  | .append a b => pieces a + pieces b
  | _ => 1
@[noinline, nospecialize] def shown {α : Type} (i : Repr α) (x : α) : Nat := pieces (i.reprPrec x 0)

section
open Std.Time
def date := PlainDate.ofYearMonthDayClip 2025 12 25
theorem dateDefined : shown PlainDate.instRepr date = 3 := rfl
theorem dateRuns : shown PlainDate.instRepr date ≠ 3 := by native_decide
theorem dateBoom : False := dateRuns dateDefined
#print axioms dateBoom

def time := PlainTime.ofNanoseconds 5
theorem timeDefined : shown PlainTime.instRepr time = 3 := rfl
theorem timeRuns : shown PlainTime.instRepr time ≠ 3 := by native_decide
theorem timeBoom : False := timeRuns timeDefined
#print axioms timeBoom
end

/-! The number of minor premises, a subtraction that stops at zero. -/
def info : RecursorInfo :=
  { recursorName := `r, typeName := `t, univLevelPos := [], depElim := true, recursive := false, numArgs := 0, majorPos := 0, paramsPos := [none],
    indicesPos := [], produceMotive := [true] }
@[noinline, nospecialize] def text {α : Type} (i : ToString α) (x : α) : String := i.toString x
copy_of Lean.Meta.RecursorInfo.instToString as infoCopy
theorem infoSame : RecursorInfo.instToString = infoCopy := rfl
theorem infoRuns : text RecursorInfo.instToString info ≠ text infoCopy info := by native_decide
theorem infoBoom : False := infoRuns (congrArg (text · info) infoSame)
#print axioms infoBoom

/-! A lemma's text: name, priority, `perm`. -/
def lemma : SimpTheorem := { keys := #[], levelParams := #[], proof := .bvar 0, priority := 4, post := true, perm := false, origin := .decl `n, rfl := false }
@[noinline, nospecialize] def piecesOf {α : Type} (i : ToFormat α) (x : α) : Nat := pieces (i.format x)
copy_of Lean.Meta.instToFormatSimpTheorem as lemmaCopy
theorem lemmaSame : instToFormatSimpTheorem = lemmaCopy := rfl
theorem lemmaRuns : piecesOf instToFormatSimpTheorem lemma ≠ piecesOf lemmaCopy lemma := by native_decide
theorem lemmaBoom : False := lemmaRuns (congrArg (piecesOf · lemma) lemmaSame)
#print axioms lemmaBoom

/-! A suggestion's text is one piece, whatever line breaks are in it. -/
@[noinline, nospecialize] def one (i : ToMessageData Tactic.TryThis.SuggestionText) (s : String) : Bool :=
  match i.toMessageData (.string s) with
  | .ofFormatWithInfos _ => true
  | _ => false
theorem suggestionDefined : one Tactic.TryThis.instToMessageDataSuggestionText "x\ny" = true := rfl
theorem suggestionRuns : one Tactic.TryThis.instToMessageDataSuggestionText "x\ny" ≠ true := by native_decide
theorem suggestionBoom : False := suggestionRuns suggestionDefined
#print axioms suggestionBoom

/-! A monad that counts its steps. -/
structure Count (α : Type) where
  steps : Nat
  val : α
instance : Monad Count where
  pure a := ⟨1, a⟩
  bind x f := let y := f x.val; ⟨x.steps + y.steps + 100, y.val⟩

def type : Lean.Expr := .app (.fvar ⟨`x⟩) (.fvar ⟨`y⟩)
def decl : LCNF.LetDecl .pure := { fvarId := ⟨`x⟩, binderName := `x, type, value := .erased }
@[noinline, nospecialize] def walked (i : (pu : Purity) → TraverseFVar (LCNF.LetDecl pu)) : Nat :=
  ((i .pure).forFVarM (m := Count) (fun _ => ⟨10000, ()⟩) decl).steps
copy_of Lean.Compiler.LCNF.instTraverseFVarLetDecl as declCopy
theorem declSame : @instTraverseFVarLetDecl = @declCopy := rfl
theorem declRuns : walked @instTraverseFVarLetDecl ≠ walked @declCopy := by native_decide
theorem declBoom : False := declRuns (congrArg (fun i => walked @i) declSame)
#print axioms declBoom

def refs : Lsp.ModuleRefs := Std.TreeMap.ofList [(.const "a" "b", ({ definition? := none, usages := #[] } : Lsp.RefInfo))] compare
@[noinline, nospecialize] def looped (i : (m : Type → Type) → [Monad m] → ForIn m Lsp.ModuleRefs (Lsp.RefIdent × Lsp.RefInfo)) : Nat :=
  ((i Count).forIn refs 0 (fun _ n => ⟨10000, .yield (n + 1)⟩)).steps
copy_of Lean.Lsp.instForInModuleRefsProdRefIdentRefInfoOfMonad as refsCopy
theorem refsSame : @Lsp.instForInModuleRefsProdRefIdentRefInfoOfMonad = @refsCopy := rfl
theorem refsRuns : looped @Lsp.instForInModuleRefsProdRefIdentRefInfoOfMonad ≠ looped @refsCopy := by native_decide
theorem refsBoom : False := refsRuns (congrArg (fun i => looped @i) refsSame)
#print axioms refsBoom
