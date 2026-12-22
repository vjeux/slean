import Lean
/-!
spec 023 FR50: the monad-generic helpers of `Lean.Elab.MutualInductive` (`isInductiveCommand`,
`isMutualInductive`, `checkValidInductiveModifier`, `checkValidCtorModifier`, `withCtorRef`,
`InductiveView.withTypeRef`, `withViewTypeRef`), run through the caller's dictionaries. A call of one
in this file is specialized, so each is taken by its name (`evalConst`): in slean that is the Rust
port. They run in `CommandElabM` and in a `StateT Nat CoreM`, and print the result or the exception.
-/
open Lean Elab Command

universe u
/-- The compiled code of the constant `c`, whose value is `f`. -/
unsafe def codeUnsafe {β : Type u} (f : β) (env : Environment) (c : Name) : β :=
  match env.evalConst NonScalar {} c (checkMeta := false) with
  | .ok g => unsafeCast g
  | .error e => @panic β ⟨f⟩ e
@[implemented_by codeUnsafe]
def code {β : Type u} (f : β) (_env : Environment) (_c : Name) : β := f
macro "compiled% " env:ident f:ident : term => `(@code _ @$f $env ``$f)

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

def show' (what : String) (x : CommandElabM String) : CommandElabM Unit := do
  let r ← try x catch e => pure s!"error {← e.toMessageData.toString}"
  IO.println s!"{what}: {r}"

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

def refTests (under : String) : CommandElabM Unit := do
  let env ← getEnv
  let withCtorRef := compiled% env withCtorRef
  for name in [`A.mk, `A.nil, `B.mk, `C.mk, `D] do
    show' s!"{under} withCtorRef {name}" do withCtorRef views1 name refDesc
  let withTypeRef := compiled% env InductiveView.withTypeRef
  for v in views1 do
    show' s!"{under} withTypeRef {v.declName}" do withTypeRef v refDesc
  let withViewTypeRef := compiled% env withViewTypeRef
  for vs in [views1, views1.extract 1, views1.extract 2, #[]] do
    show' s!"{under} withViewTypeRef {vs.size}" do withViewTypeRef vs refDesc

run_cmd do
  let env ← getEnv
  for c in cmds do
    let stx ← parseCmd c
    let isInductiveCommand := compiled% env isInductiveCommand
    show' s!"isInductiveCommand {c}" do return toString (← isInductiveCommand stx[1])
    let isMutualInductive := compiled% env isMutualInductive
    show' s!"isMutualInductive {c}" do return toString (← isMutualInductive stx)
    -- the same through `StateT Nat CoreM`: other dictionaries, the state threaded through
    let isInductiveCommand := compiled% env isInductiveCommand
    show' s!"StateT isInductiveCommand {c}" do
      let (r, n) ← liftCoreM ((isInductiveCommand (m := StateT Nat CoreM) stx[1]).run 7)
      return s!"{r} {n}"
  for mods in modifierss do
    let w := s!"{mods.isNoncomputable} {mods.isPartial} {mods.isUnsafe} {mods.attrs.size}"
    let checkValidInductiveModifier := compiled% env checkValidInductiveModifier
    show' s!"checkValidInductiveModifier {w}" do
      checkValidInductiveModifier mods
      return "ok"
    let checkValidCtorModifier := compiled% env checkValidCtorModifier
    show' s!"checkValidCtorModifier {w}" do
      checkValidCtorModifier mods
      return "ok"
    let checkValidCtorModifier := compiled% env checkValidCtorModifier
    show' s!"StateT checkValidCtorModifier {w}" do
      let ((), n) ← liftCoreM ((checkValidCtorModifier (m := StateT Nat CoreM) mods).run 3)
      return s!"ok {n}"
  -- under a reference with a position, and under one without
  withRef (atomAt (some 5) "outer") (refTests "position")
  withRef (atomAt none "outer") (refTests "none")
