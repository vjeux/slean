/-
The look-ups in a module's sorted entries take the steps of Lean's `Array.binSearch` (spec 002 FR36): in entries that aren't in the
order of their names, or have one name twice, they find what these steps come to.
-/
module
public meta import Lean
meta import all Lean.Environment
meta import all Lean.EnvExtension
meta import all Lean.Util.CollectAxioms
meta import all Lean.Parser.Tactic.Doc
meta import all Lean.IdentifierSuggestion
meta import all Lean.Meta.DiscrTree
open Lean Meta

meta def orders := [[0], [0, 1], [1, 0], [0, 1, 2, 3], [3, 2, 1, 0], [2, 0, 1], [0, 0, 1], [1, 0, 0], [3, 0, 2, 0, 1], [1, 2, 0, 3, 0, 2]]
meta def key : Nat → Name | 0 => `Lean.Parser.Tactic.omega | n => .num `k n
meta def entries (o : List Nat) (f : String → α) : Array (Name × α) := (o.mapIdx fun i k => (key k, f s!"at {i}")).toArray
meta def withEntries [Inhabited σ] (ext : PersistentEnvExtension α β σ) (env : Environment) (es : Array α) : Environment :=
  ext.toEnvExtension.modifyState env fun s => { s with importedEntries := s.importedEntries.map fun _ => es }
#eval show CoreM Unit from do
  let env ← getEnv
  let some modules := env.getModuleIdxFor? (key 0) | return
  for o in orders do
    let state : ExportedAxiomsState := { importedModuleEntries := Array.replicate (modules.toNat + 1) (entries o fun s => #[.mkSimple s]) }
    let doc {β : Type} (ext : PersistentEnvExtension (Name × β) (Name × β) (NameMap β)) (f : String → β) := withEntries ext env (entries o f)
    let name ← withEnv (doc Parser.Tactic.Doc.tacticNameExt id) (Parser.Tactic.Doc.customTacticName (key 0))
    let tag ← withEnv (doc Parser.Tactic.Doc.knownTacticTagExt (·, none)) (Parser.Tactic.Doc.tagInfo (key 0))
    let alternative := Parser.Tactic.Doc.alternativeOfTactic (doc Parser.Tactic.Doc.tacticAlternativeExt .mkSimple) (key 0)
    let texts := Parser.Tactic.Doc.getTacticExtensions (withEntries Parser.Tactic.Doc.tacticDocExtExt env (entries o (#[·]))) (key 0)
    IO.println s!"{o}: axioms {state.find? env (key 0)}, name {name}, tag {tag.map (·.1)}, alternative {alternative}, texts {texts.toList.eraseDups}"

-- The extensions behind `@[suggest_for]`, and a discrimination tree whose children aren't in the order of their keys.
#eval show CoreM Unit from do
  let env ← getEnv
  for o in orders do
    let on (ext : PersistentEnvExtension (Name × Array Name) (Name × Array Name) (NameMap NameSet)) :=
      withEnv (ext.toEnvExtension.modifyState env fun s => { s with state := {}, importedEntries := #[entries o fun s => #[.mkSimple s], entries o.reverse fun s => #[.mkSimple (s ++ "'")]] })
    let incorrect ← on identifierSuggestionsImpl.2 (getSuggestions (key 0))
    let existing ← on identifierSuggestionsImpl.1 (getStoredSuggestions (key 0))
    IO.println s!"{o}: {incorrect.toList} {existing.toList}"
#eval show MetaM Unit from do
  for o in orders do
    let children := (o.mapIdx fun i k => (DiscrTree.Key.const (key k) 0, DiscrTree.Trie.node #[s!"at {i}"] #[])).toArray
    let tree : DiscrTree String := { root := ({} : PersistentHashMap DiscrTree.Key (DiscrTree.Trie String)).insert (.const ``id 1) (.node #[] children) }
    let found ← [0, 1, 2, 3].mapM fun k => tree.getMatch (.app (.const ``id []) (.const (key k) []))
    IO.println s!"{o}: {found}"
