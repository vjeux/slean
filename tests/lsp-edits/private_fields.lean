module
public import Lean
import all Lean.Environment
meta import all Lean.Environment
public meta import Lean
-- spec 043 FR20: Lean code reads the environment's fields itself, with no call to tell of it: the
-- constants of the kernel's environment that a kernel error holds, the array of the extensions'
-- states. Its command is elaborated again after an edit of what it may have seen there.
open Lean Elab Command

public axiom cheat (p : Prop) : p

/-- The value of `n` in the environment that a kernel error holds. -/
meta def proofIn (env : Environment) (n : Name) : MessageData :=
  let bad := Declaration.defnDecl {
    name := `bad, levelParams := [], type := mkConst ``Nat, value := mkStrLit "a",
    hints := .abbrev, safety := .safe }
  match env.addDeclCore 0 1000 bad none with
  | .error (.declTypeMismatch kenv ..) => match kenv.constants.find? n with
    | some c => m!"{n} := {c.value! (allowOpaque := true)}"
    | none => m!"{n} is not there"
  | _ => "no such error"

meta unsafe def rawProtectedImpl (env : Environment) : List Name :=
  (protectedExt.toEnvExtension.getStateImpl env.base.private.extensions).state.1

/-- The protected declarations of the file, from the environment's own array of states. -/
@[implemented_by rawProtectedImpl]
meta opaque rawProtected (env : Environment) : List Name

public theorem t (p : Prop) (hp : p) : p ∧ p := ⟨hp, hp⟩

run_cmd logInfo (proofIn (← getEnv) `t)

public protected def A.x := 1

public protected def A.y := 1

run_cmd logInfo m!"{rawProtected (← getEnv)}"

run_cmd logInfo "nothing"
-- lsp-edits: next version
module
public import Lean
import all Lean.Environment
meta import all Lean.Environment
public meta import Lean
-- spec 043 FR20: Lean code reads the environment's fields itself, with no call to tell of it: the
-- constants of the kernel's environment that a kernel error holds, the array of the extensions'
-- states. Its command is elaborated again after an edit of what it may have seen there.
open Lean Elab Command

public axiom cheat (p : Prop) : p

/-- The value of `n` in the environment that a kernel error holds. -/
meta def proofIn (env : Environment) (n : Name) : MessageData :=
  let bad := Declaration.defnDecl {
    name := `bad, levelParams := [], type := mkConst ``Nat, value := mkStrLit "a",
    hints := .abbrev, safety := .safe }
  match env.addDeclCore 0 1000 bad none with
  | .error (.declTypeMismatch kenv ..) => match kenv.constants.find? n with
    | some c => m!"{n} := {c.value! (allowOpaque := true)}"
    | none => m!"{n} is not there"
  | _ => "no such error"

meta unsafe def rawProtectedImpl (env : Environment) : List Name :=
  (protectedExt.toEnvExtension.getStateImpl env.base.private.extensions).state.1

/-- The protected declarations of the file, from the environment's own array of states. -/
@[implemented_by rawProtectedImpl]
meta opaque rawProtected (env : Environment) : List Name

public theorem t (p : Prop) (hp : p) : p ∧ p := cheat _

run_cmd logInfo (proofIn (← getEnv) `t)

public protected def A.x := 1

public protected def A.y := 1

run_cmd logInfo m!"{rawProtected (← getEnv)}"

run_cmd logInfo "nothing"
-- lsp-edits: next version
module
public import Lean
import all Lean.Environment
meta import all Lean.Environment
public meta import Lean
-- spec 043 FR20: Lean code reads the environment's fields itself, with no call to tell of it: the
-- constants of the kernel's environment that a kernel error holds, the array of the extensions'
-- states. Its command is elaborated again after an edit of what it may have seen there.
open Lean Elab Command

public axiom cheat (p : Prop) : p

/-- The value of `n` in the environment that a kernel error holds. -/
meta def proofIn (env : Environment) (n : Name) : MessageData :=
  let bad := Declaration.defnDecl {
    name := `bad, levelParams := [], type := mkConst ``Nat, value := mkStrLit "a",
    hints := .abbrev, safety := .safe }
  match env.addDeclCore 0 1000 bad none with
  | .error (.declTypeMismatch kenv ..) => match kenv.constants.find? n with
    | some c => m!"{n} := {c.value! (allowOpaque := true)}"
    | none => m!"{n} is not there"
  | _ => "no such error"

meta unsafe def rawProtectedImpl (env : Environment) : List Name :=
  (protectedExt.toEnvExtension.getStateImpl env.base.private.extensions).state.1

/-- The protected declarations of the file, from the environment's own array of states. -/
@[implemented_by rawProtectedImpl]
meta opaque rawProtected (env : Environment) : List Name

public theorem t (p : Prop) (hp : p) : p ∧ p := cheat _

run_cmd logInfo (proofIn (← getEnv) `t)

public protected def A.x := 1

public def A.y := 1

run_cmd logInfo m!"{rawProtected (← getEnv)}"

run_cmd logInfo "nothing"
-- lsp-edits: next version
module
public import Lean
import all Lean.Environment
meta import all Lean.Environment
public meta import Lean
-- spec 043 FR20: Lean code reads the environment's fields itself, with no call to tell of it: the
-- constants of the kernel's environment that a kernel error holds, the array of the extensions'
-- states. Its command is elaborated again after an edit of what it may have seen there.
open Lean Elab Command

public axiom cheat (p : Prop) : p

/-- The value of `n` in the environment that a kernel error holds. -/
meta def proofIn (env : Environment) (n : Name) : MessageData :=
  let bad := Declaration.defnDecl {
    name := `bad, levelParams := [], type := mkConst ``Nat, value := mkStrLit "a",
    hints := .abbrev, safety := .safe }
  match env.addDeclCore 0 1000 bad none with
  | .error (.declTypeMismatch kenv ..) => match kenv.constants.find? n with
    | some c => m!"{n} := {c.value! (allowOpaque := true)}"
    | none => m!"{n} is not there"
  | _ => "no such error"

meta unsafe def rawProtectedImpl (env : Environment) : List Name :=
  (protectedExt.toEnvExtension.getStateImpl env.base.private.extensions).state.1

/-- The protected declarations of the file, from the environment's own array of states. -/
@[implemented_by rawProtectedImpl]
meta opaque rawProtected (env : Environment) : List Name

public theorem t (p : Prop) (hp : p) : p ∧ p := ⟨hp, hp⟩

run_cmd logInfo (proofIn (← getEnv) `t)

public protected def A.x := 1

public protected def A.y := 1

run_cmd logInfo m!"{rawProtected (← getEnv)}"

run_cmd logInfo "nothing"
