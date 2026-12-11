import Lean
-- env: SLEAN_RUST=none
-- env: SLEAN_RUST=all
/-!
Differential test of the monad-generic helpers of `Lean.Elab.MutualInductive`
(crates/slean-elab-decl/src/mutual_inductive.rs): `isInductiveCommand`, `isMutualInductive`,
`checkValidInductiveModifier`, `checkValidCtorModifier`, `withCtorRef`, `InductiveView.withTypeRef`
and `withViewTypeRef`. Each `SleanElabDecl` declaration is a Rust entry point
(crates/slean-elab-decl/src/selftest.rs): the plain one runs the port on the caller's
dictionaries, the `Orig` one calls the generic compiled symbol through lean-calls (Lean's compiled
code under `SLEAN_RUST=none`, the generated entry otherwise). A direct call would be specialized at
its call site, so only these reach the generic code. Both run from the same state, in
`CommandElabM` and in a `StateT Nat CoreM`, and must agree on the result or the exception.
spec 022 FR10: generic code through dictionaries.
-/
open Lean Elab Command

namespace SleanElabDecl
@[extern "l_SleanElabDecl_isInductiveCommand"]
opaque isInductiveCommand {m : Type → Type} [Monad m] [MonadEnv m] (stx : Syntax) : m Bool :=
  pure false
@[extern "l_SleanElabDecl_isInductiveCommandOrig"]
opaque isInductiveCommandOrig {m : Type → Type} [Monad m] [MonadEnv m] (stx : Syntax) : m Bool :=
  pure false
@[extern "l_SleanElabDecl_isMutualInductive"]
opaque isMutualInductive {m : Type → Type} [Monad m] [MonadEnv m] (stx : Syntax) : m Bool :=
  pure false
@[extern "l_SleanElabDecl_isMutualInductiveOrig"]
opaque isMutualInductiveOrig {m : Type → Type} [Monad m] [MonadEnv m] (stx : Syntax) : m Bool :=
  pure false
@[extern "l_SleanElabDecl_checkValidInductiveModifier"]
opaque checkValidInductiveModifier {m : Type → Type} [Monad m] [MonadError m]
    (modifiers : Modifiers) : m Unit := pure ()
@[extern "l_SleanElabDecl_checkValidInductiveModifierOrig"]
opaque checkValidInductiveModifierOrig {m : Type → Type} [Monad m] [MonadError m]
    (modifiers : Modifiers) : m Unit := pure ()
@[extern "l_SleanElabDecl_checkValidCtorModifier"]
opaque checkValidCtorModifier {m : Type → Type} [Monad m] [MonadError m]
    (modifiers : Modifiers) : m Unit := pure ()
@[extern "l_SleanElabDecl_checkValidCtorModifierOrig"]
opaque checkValidCtorModifierOrig {m : Type → Type} [Monad m] [MonadError m]
    (modifiers : Modifiers) : m Unit := pure ()
@[extern "l_SleanElabDecl_withCtorRef"]
opaque withCtorRef {m : Type → Type} {α : Type} [Monad m] [MonadRef m]
    (views : Array InductiveView) (ctorName : Name) (k : m α) : m α := k
@[extern "l_SleanElabDecl_withCtorRefOrig"]
opaque withCtorRefOrig {m : Type → Type} {α : Type} [Monad m] [MonadRef m]
    (views : Array InductiveView) (ctorName : Name) (k : m α) : m α := k
@[extern "l_SleanElabDecl_withTypeRef"]
opaque withTypeRef {m : Type → Type} {α : Type} [Monad m] [MonadRef m]
    (view : InductiveView) (k : m α) : m α := k
@[extern "l_SleanElabDecl_withTypeRefOrig"]
opaque withTypeRefOrig {m : Type → Type} {α : Type} [Monad m] [MonadRef m]
    (view : InductiveView) (k : m α) : m α := k
@[extern "l_SleanElabDecl_withViewTypeRef"]
opaque withViewTypeRef {m : Type → Type} {α : Type} [Monad m] [MonadRef m]
    (views : Array InductiveView) (k : m α) : m α := k
@[extern "l_SleanElabDecl_withViewTypeRefOrig"]
opaque withViewTypeRefOrig {m : Type → Type} {α : Type} [Monad m] [MonadRef m]
    (views : Array InductiveView) (k : m α) : m α := k
end SleanElabDecl

def parseCmd (s : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok stx => pure stx
  | .error e => throwError e

/-- A syntax atom at `[pos, pos + 1)`, or without a position. -/
def atomAt (pos : Option Nat) (s : String) : Syntax :=
  match pos with
  | some p => .atom (.synthetic ⟨p⟩ ⟨p + 1⟩) s
  | none => .atom .none s

def ctor (name : Name) (pos : Option Nat) : CtorView :=
  { ref := atomAt pos name.toString, modifiers := {}, declName := name, declId := .missing }

def view (name : Name) (pos : Option Nat) (typePos : Option (Option Nat))
    (ctors : Array CtorView) : InductiveView :=
  { ref := atomAt pos name.toString, declId := .missing, modifiers := {}, isClass := false,
    allowIndices := true, allowSortPolymorphism := true, shortDeclName := name, declName := name,
    levelNames := [], binders := .missing, type? := typePos.map (fun p => atomAt p "Type"),
    ctors, computedFields := #[], derivingClasses := #[], docString? := none }

/-- The current reference, as its position and text. -/
def refDesc {m : Type → Type} [Monad m] [MonadRef m] : m String := do
  let r ← getRef
  return s!"{r.getPos?.map (·.byteIdx)} {r.getAtomVal}"

/-- Runs `run true` (the port) and `run false` (the original) from the same state; their results
or exceptions must agree. -/
def same (what : String) (run : Bool → CommandElabM String) : CommandElabM Bool := do
  let s ← get
  let go (port : Bool) : CommandElabM String := do
    try run port catch e => pure s!"error {← e.toMessageData.toString}"
  let a ← go true
  set s
  let b ← go false
  set s
  if a == b then return true
  IO.println s!"{what}:\n  port: {a}\n  orig: {b}"
  return false

def cmds : List String := [
  "inductive Foo where | a | b",
  "structure S where x : Nat",
  "class inductive C where | c",
  "def x := 1",
  "theorem t : True := trivial",
  "mutual inductive A where | a inductive B where | b end",
  "mutual inductive A where | a def y := 1 end",
  "mutual def y := 1 end"]

def modifierss : List Modifiers := [
  {},
  { computeKind := .noncomputable },
  { recKind := .partial },
  { computeKind := .noncomputable, recKind := .partial },
  { isUnsafe := true },
  { attrs := #[{ name := `simp }] },
  { isUnsafe := true, attrs := #[{ name := `simp }] },
  { computeKind := .meta },
  { visibility := .private, isProtected := true }]

def views1 : Array InductiveView := #[
  view `A (some 10) (some (some 20)) #[ctor `A.mk (some 30), ctor `A.nil none],
  view `B (some 40) none #[ctor `B.mk (some 50)],
  view `C none (some none) #[]]

def refTests : CommandElabM Bool := do
  let mut ok := true
  for name in [`A.mk, `A.nil, `B.mk, `C.mk, `D] do
    ok := (← same s!"withCtorRef {name}" fun port => do
      if port then SleanElabDecl.withCtorRef views1 name refDesc
      else SleanElabDecl.withCtorRefOrig views1 name refDesc) && ok
  for v in views1 do
    ok := (← same s!"withTypeRef {v.declName}" fun port => do
      if port then SleanElabDecl.withTypeRef v refDesc
      else SleanElabDecl.withTypeRefOrig v refDesc) && ok
  for vs in [views1, views1.extract 1, views1.extract 2, #[]] do
    ok := (← same s!"withViewTypeRef {vs.size}" fun port => do
      if port then SleanElabDecl.withViewTypeRef vs refDesc
      else SleanElabDecl.withViewTypeRefOrig vs refDesc) && ok
  return ok

def tests : CommandElabM Bool := do
  let mut ok := true
  for c in cmds do
    let stx ← parseCmd c
    ok := (← same s!"isInductiveCommand {c}" fun port => do
      return toString (← if port then SleanElabDecl.isInductiveCommand stx[1]
        else SleanElabDecl.isInductiveCommandOrig stx[1])) && ok
    ok := (← same s!"isMutualInductive {c}" fun port => do
      return toString (← if port then SleanElabDecl.isMutualInductive stx
        else SleanElabDecl.isMutualInductiveOrig stx)) && ok
    -- the same through `StateT Nat CoreM`: other dictionaries, the state threaded through
    ok := (← same s!"StateT isInductiveCommand {c}" fun port => do
      let (r, n) ← liftCoreM ((if port then
          SleanElabDecl.isInductiveCommand (m := StateT Nat CoreM) stx[1]
        else SleanElabDecl.isInductiveCommandOrig (m := StateT Nat CoreM) stx[1]).run 7)
      return s!"{r} {n}") && ok
  for mods in modifierss do
    let w := s!"{mods.isNoncomputable} {mods.isPartial} {mods.isUnsafe} {mods.attrs.size}"
    ok := (← same s!"checkValidInductiveModifier {w}" fun port => do
      if port then SleanElabDecl.checkValidInductiveModifier mods
      else SleanElabDecl.checkValidInductiveModifierOrig mods
      return "ok") && ok
    ok := (← same s!"checkValidCtorModifier {w}" fun port => do
      if port then SleanElabDecl.checkValidCtorModifier mods
      else SleanElabDecl.checkValidCtorModifierOrig mods
      return "ok") && ok
    ok := (← same s!"StateT checkValidCtorModifier {w}" fun port => do
      let ((), n) ← liftCoreM ((if port then
          SleanElabDecl.checkValidCtorModifier (m := StateT Nat CoreM) mods
        else SleanElabDecl.checkValidCtorModifierOrig (m := StateT Nat CoreM) mods).run 3)
      return s!"ok {n}") && ok
  -- under a reference with a position, and under one without
  ok := (← withRef (atomAt (some 5) "outer") refTests) && ok
  ok := (← withRef (atomAt none "outer") refTests) && ok
  return ok

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lean }] {}
  let ctx : Command.Context :=
    { fileName := "<elab-decl-selftest>", fileMap := default, snap? := none, cancelTk? := none }
  let r ← ((tests ctx).run' (Command.mkState env {} {})).toIO'
  match r with
  | .ok ok =>
    IO.println (if ok then "ok" else "FAILED")
    return if ok then 0 else 1
  | .error e =>
    IO.println s!"FAILED: exception {← e.toMessageData.toString}"
    return 1
