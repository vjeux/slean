module
import Lean
import all Lean.DocString.Parser
import all Lean.Parser.Types
import all Lean.Environment
import all Lean.Data.Options
import all Lean.Data.KVMap
import all Lean.Data.NameMap.Basic
import all Lean.Data.Name
import all Std.Data.TreeMap.Basic
import all Std.Data.DTreeMap.Basic
import all Std.Data.DTreeMap.Internal.Operations
import all Std.Data.DTreeMap.Internal.Queries
import all Std.Data.DTreeMap.Internal.Balancing
open Lean Std Parser Doc.Parser

/-! spec 002 FR36: a module's docstring is parsed as `doc.verso.module` says where that option is set, else as `doc.verso` does. Set to a
number, it's set and says no. slean went on to `doc.verso` for it, and proved `False`. -/

/-- The first of two keys in a tree map is there, with its value, whatever the order of the two. -/
theorem first_of_two {α β : Type} (cmp : α → α → Ordering) (k l : α) (a b : β) (hk : cmp k k = .eq) (h : cmp l k ≠ .eq) :
    (((∅ : TreeMap α β cmp).insert k a).insert l b).contains k = true ∧ (((∅ : TreeMap α β cmp).insert k a).insert l b).get? k = some a := by
  cases hc : cmp l k with
  | eq => exact absurd hc h
  | lt =>
    simp [TreeMap.contains, TreeMap.insert, TreeMap.get?, DTreeMap.contains, DTreeMap.insert, DTreeMap.Const.get?, DTreeMap.Internal.Impl.insert,
      DTreeMap.Internal.Impl.contains, DTreeMap.Internal.Impl.Const.get?, EmptyCollection.emptyCollection, TreeMap.empty, DTreeMap.empty,
      DTreeMap.Internal.Impl.empty, compare, hc, hk, DTreeMap.Internal.Impl.balanceL]
  | gt =>
    simp [TreeMap.contains, TreeMap.insert, TreeMap.get?, DTreeMap.contains, DTreeMap.insert, DTreeMap.Const.get?, DTreeMap.Internal.Impl.insert,
      DTreeMap.Internal.Impl.contains, DTreeMap.Internal.Impl.Const.get?, EmptyCollection.emptyCollection, TreeMap.empty, DTreeMap.empty,
      DTreeMap.Internal.Impl.empty, compare, hc, hk, DTreeMap.Internal.Impl.balanceR]

abbrev k : Name := `doc.verso.module
abbrev l : Name := `doc.verso
theorem k_is_k : Name.quickCmp k k = .eq := by simp [Name.quickCmp, Name.quickCmpAux]
theorem by_text : Name.quickCmpAux l k ≠ .eq := by
  have h : compare "verso" "module" ≠ .eq := fun e => absurd (LawfulEqCmp.eq_of_compare e) (by decide)
  simp only [Name.quickCmpAux]
  exact h
theorem l_isn't_k : Name.quickCmp l k ≠ .eq := by
  unfold Name.quickCmp; split
  · exact by_text
  · intro h; simp_all

def environment : Kernel.Environment := by first
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
  | exact { constants := {}, const2ModIdx := {}, extensions := #[], irBaseExts := #[], header := {} }
  | exact { constants := {}, extensions := #[], irBaseExts := #[], extGens := #[], header := {} }
def options : Options := (({} : Options).insert k (.ofNat 1)).insert l (.ofBool true)
def context : ParserContext :=
  { inputString := "", fileName := "", fileMap := .ofString "", endPos := ⟨0⟩, endPos_valid := by decide
    env := .ofKernelEnv environment, options, prec := 0, tokens := {} }
def state : ParserState := { stxStack := .empty, pos := 0, cache := { tokenCache := {}, parserCache := {} } }
def verso : Bool := (ifVersoModuleDocsFn (fun _ s => s.setPos ⟨1⟩) (fun _ s => s.setPos ⟨2⟩) context state).pos == ⟨1⟩

theorem both : options.map.contains k = true ∧ options.map.get? k = some (.ofNat 1) :=
  first_of_two Name.quickCmp k l (DataValue.ofNat 1) (.ofBool true) k_is_k l_isn't_k
theorem is_set : context.options.contains `doc.verso.module = true := both.1
theorem says_no : context.options.getBool `doc.verso.module = false := by
  have h : context.options.map.find? k = some (.ofNat 1) := both.2
  unfold Options.getBool Options.get Options.get?
  rw [h]
  rfl
theorem no_verso : verso = false := by
  unfold verso ifVersoModuleDocsFn
  simp only [is_set, says_no]
  rfl

theorem runs : verso = true := by native_decide
theorem boom : False := by have h := runs; rw [no_verso] at h; exact absurd h (by decide)
#print axioms boom
