-- lsp-edits: module OwnFunctions
-- spec 043 FR31: a program gives an extension an entry by a function of its own, which can make anything of the state;
-- and it can register two extensions under one name, or one under the name of one of Lean's. An edit is told by the
-- states either way.
import Lean
open Lean Elab Command

initialize plain : PersistentEnvExtension Nat Nat (Array Nat) ← registerPersistentEnvExtension {
  mkInitial := pure #[], addImportedFn := fun _ => pure #[], addEntryFn := fun s n => s.push n
  exportEntriesFn := fun _ => #[] }
initialize scopedNumbers : SimpleScopedEnvExtension Nat (Array Nat) ←
  registerSimpleScopedEnvExtension { initial := #[], addEntry := fun s n => s.push n }
initialize mapped : MapDeclarationExtension Nat ← mkMapDeclarationExtension
initialize tagged : TagDeclarationExtension ← mkTagDeclarationExtension
/-! Each gives an extension the entry 1, or the name `below`, by a function that makes something else of it. -/
@[noinline] def call {α : Type} (f : α) : α := f
elab "by_its_own " n:num : command =>
  modifyEnv fun env => (call (@PersistentEnvExtension.addEntry Nat Nat (Array Nat)))
    { plain with addEntryFn := fun s _ => s.push n.getNat } env 1
def ownDescr (n : Nat) : SimpleScopedEnvExtension Nat (Array Nat) :=
  { scopedNumbers with descr := { scopedNumbers.descr with addEntry := fun s _ => s.push n } }
elab "scoped_by_its_own " n:num : command =>
  modifyEnv fun env => (call (@ScopedEnvExtension.addEntry Nat Nat (Array Nat))) (ownDescr n.getNat) env 1
elab "adds_to_N" : command =>
  modifyEnv fun env => (call (@ScopedEnvExtension.addScopedEntry Nat Nat (Array Nat))) scopedNumbers env `N 1
elab "opens_N " n:num : command =>
  modifyEnv fun env => (call (@ScopedEnvExtension.activateScoped Nat Nat (Array Nat))) (ownDescr n.getNat) env `N
unsafe def ownMapImpl (n : Nat) : MapDeclarationExtension Nat :=
  let m : PersistentEnvExtension (Name × Nat) (Name × Nat) (NameMap Nat) := unsafeCast mapped
  unsafeCast { m with addEntryFn := fun (s : NameMap Nat) (p : Name × Nat) => s.insert p.1 n }
@[implemented_by ownMapImpl] opaque ownMap (n : Nat) : MapDeclarationExtension Nat
elab "map_by_its_own " n:num : command =>
  modifyEnv fun env => MapDeclarationExtension.insert (ownMap n.getNat) env `below 1
elab "tag_by_its_own " n:num : command =>
  modifyEnv fun env => (call TagDeclarationExtension.tag)
    { tagged with addEntryFn := fun (l, s) k => (l, if n.getNat == 5 then s.insert k else s) } env `below

/-! Two extensions that one function registers have one name, and a program's can have the name of one of Lean's. (They have names since Lean
4.36.0.) -/
def helper : IO (EnvExtension Nat) := registerEnvExtension (pure 0)
initialize one : EnvExtension Nat ← helper
initialize other : EnvExtension Nat ← helper
initialize likeRanges : EnvExtension Nat ← registerEnvExtension (name := `Lean.declRangeExt) (pure 0)
initialize likeUses : EnvExtension Nat ←
  registerEnvExtension (name := ((((`_private.Lean.ExtraModUses).num 0).str "Lean").str "extraModUses")) (pure 0)
elab "both " n:num : command =>
  modifyEnv fun env => other.modifyState (one.modifyState env (· + 1)) fun _ => n.getNat
elab "like_leans " n:num : command =>
  modifyEnv fun env => likeUses.modifyState (likeRanges.modifyState env fun _ => n.getNat) fun _ => n.getNat

/-- A definition of what's found: a command that says it in a message is elaborated again for other reasons. -/
def define (name : Name) (found : String) : CommandElabM Unit := do
  elabCommand (← `(def $(mkIdent name) : String := $(quote found)))
elab "what_is_kept" : command => do
  let env ← getEnv
  let named := s!"{mapped.find? env `below} {tagged.isTagged env `below}"
  define `kept s!"{plain.getState env} {scopedNumbers.getState env} {named}"
elab "what_they_have" : command => do
  let env ← getEnv
  let like := s!"{likeRanges.getState env} {likeUses.getState env}"
  define `had s!"{one.getState env} {other.getState env} {like}"
-- lsp-edits: first version
import OwnFunctions
adds_to_N
by_its_own 5
scoped_by_its_own 5
opens_N 5
map_by_its_own 5
tag_by_its_own 5
both 5
like_leans 5

theorem between : 1 + 1 = 2 := rfl
what_is_kept
what_they_have
#eval (kept, had)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import OwnFunctions
adds_to_N
by_its_own 6
scoped_by_its_own 5
opens_N 5
map_by_its_own 5
tag_by_its_own 5
both 5
like_leans 5

theorem between : 1 + 1 = 2 := rfl
what_is_kept
what_they_have
#eval (kept, had)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import OwnFunctions
adds_to_N
by_its_own 6
scoped_by_its_own 6
opens_N 5
map_by_its_own 5
tag_by_its_own 5
both 5
like_leans 5

theorem between : 1 + 1 = 2 := rfl
what_is_kept
what_they_have
#eval (kept, had)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import OwnFunctions
adds_to_N
by_its_own 6
scoped_by_its_own 6
opens_N 6
map_by_its_own 5
tag_by_its_own 5
both 5
like_leans 5

theorem between : 1 + 1 = 2 := rfl
what_is_kept
what_they_have
#eval (kept, had)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import OwnFunctions
adds_to_N
by_its_own 6
scoped_by_its_own 6
opens_N 6
map_by_its_own 6
tag_by_its_own 5
both 5
like_leans 5

theorem between : 1 + 1 = 2 := rfl
what_is_kept
what_they_have
#eval (kept, had)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import OwnFunctions
adds_to_N
by_its_own 6
scoped_by_its_own 6
opens_N 6
map_by_its_own 6
tag_by_its_own 6
both 5
like_leans 5

theorem between : 1 + 1 = 2 := rfl
what_is_kept
what_they_have
#eval (kept, had)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import OwnFunctions
adds_to_N
by_its_own 6
scoped_by_its_own 6
opens_N 6
map_by_its_own 6
tag_by_its_own 6
both 6
like_leans 5

theorem between : 1 + 1 = 2 := rfl
what_is_kept
what_they_have
#eval (kept, had)
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import OwnFunctions
adds_to_N
by_its_own 6
scoped_by_its_own 6
opens_N 6
map_by_its_own 6
tag_by_its_own 6
both 6
like_leans 6

theorem between : 1 + 1 = 2 := rfl
what_is_kept
what_they_have
#eval (kept, had)
theorem last (n : Nat) : n + 0 = n := rfl
