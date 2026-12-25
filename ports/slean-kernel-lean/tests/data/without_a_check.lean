import Lean
open Lean Meta Elab Command

/-! spec 014 FR103: constants that get in without a check. (The test runs what stands here once with each of the cases below it.) -/

/-- `theorem name : type := value`, put in without a check. -/
def assume (name : Name) (type value : Expr) : MetaM Unit :=
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name, levelParams := [], type, value })

/-- `theorem name : type := value`, which the kernel checks. -/
def prove (name : Name) (type value : Expr) : MetaM Unit :=
  addDecl (.thmDecl { name, levelParams := [], type, value })

/-- `c` put into the environment by itself, by the function that Lake has for it. (`Environment.lakeAdd` is private. Before v4.35.0 nobody
finds the constants of a kernel's environment by their names, so that one put there alone couldn't be named below.) -/
def put (c : ConstantInfo) : CommandElabM Unit := do
  let f := mkPrivateNameCore `Lean.Environment `Lean.Environment.lakeAdd
  let add ← unsafe evalConst (Environment → ConstantInfo → Environment) f
  setEnv (add (← getEnv) c)

-- case: a wrong one
run_meta assume `wrong (mkConst ``False) (mkConst ``trivial)
theorem on : False := wrong
theorem fine : True := trivial
#print axioms wrong
#print axioms on
#print axioms fine
-- says: 'wrong' depends on axioms: [wrong]
-- says: 'on' depends on axioms: [wrong]
-- says: 'fine' does not depend on any axioms
-- ends: (kernel) 'wrong' was added without a check, and the kernel refuses it: declaration type mismatch, 'wrong' has type

-- case: a right one
/-! A metaprogram that asks the kernel first, and then has it added without asking again. -/
run_meta do
  let d := .thmDecl { name := `right, levelParams := [], type := mkConst ``True, value := mkConst ``trivial }
  match (← getEnv).toKernelEnv.addDecl (← getOptions) d with
  | .ok _ => withOptions (debug.skipKernelTC.set · true) (addDecl d)
  | .error e => throwKernelException e
run_meta assume `next (mkConst ``True) (mkConst `right)
theorem last : True := next
#print axioms last
-- says: 'last' does not depend on any axioms
-- ends: well

-- case: a chain
/-! `first` is wrong, and those that name it are not, without a check or with one. -/
run_meta do
  assume `first (mkConst ``False) (mkConst ``trivial)
  prove `second (mkConst ``False) (mkConst `first)
  assume `third (mkConst ``False) (mkConst `second)
  prove `fourth (mkConst ``True) (mkApp2 (mkConst ``False.elim [0]) (mkConst ``True) (mkConst `third))
#print axioms fourth
-- says: 'fourth' depends on axioms: [first]
-- ends: (kernel) 'first' was added without a check, and the kernel refuses it: declaration type mismatch, 'first' has type

-- case: another one under the name
/-! `on` was checked with a `below` that says `False`, over which another one is put then: that one is right by itself, but the kernel adds
none to an environment that has one of its name. -/
run_meta do
  assume `below (mkConst ``False) (mkConst ``trivial)
  prove `on (mkConst ``False) (mkConst `below)
run_cmd put (.thmInfo { name := `below, levelParams := [], type := mkConst ``True, value := mkConst ``trivial })
#print axioms on
-- says: 'on' depends on axioms: [below, on]
-- ends: (kernel) 'below' was added without a check, and the kernel refuses it: constant has already been declared 'below'

-- case: an environment put back
/-! `on` and `over` were checked with a `below` that says `False`: they are as wrong in an environment that has none, or one that is right. -/
run_meta do
  let env ← getEnv
  assume `below (mkConst ``False) (mkConst ``trivial)
  prove `on (mkConst ``False) (mkConst `below)
  prove `over (mkConst ``False) (mkConst `below)
  let kenv := (← getEnv).toKernelEnv
  let some on := kenv.find? `on | throwError "no on"
  let some over := kenv.find? `over | throwError "no over"
  setEnv env
  liftCommandElabM (put on)
  prove `below (mkConst ``True) (mkConst ``trivial)
  liftCommandElabM (put over)
#print axioms below
#print axioms on
#print axioms over
-- says: 'below' does not depend on any axioms
-- says: 'on' depends on axioms: [on]
-- says: 'over' depends on axioms: [over]
-- ends: (kernel) 'on' was added without a check, and the kernel refuses it: unknown constant 'below'
-- ends: (kernel) 'over' was added without a check, and the kernel refuses it: declaration type mismatch, 'over' has type

-- case: a definition that is something else later
/-! What `on` was checked with is right, and what is there now is right as well; but `on` says another thing by it. -/
run_meta do
  let define (name : Name) (value : Expr) : MetaM Unit :=
    addDecl (.defnDecl { name, levelParams := [], type := mkSort 0, value, hints := .abbrev, safety := .safe })
  let env ← getEnv
  define `Holds (mkConst ``True)
  assume `on (mkConst `Holds) (mkConst ``trivial)
  let some on := (← getEnv).toKernelEnv.find? `on | throwError "no on"
  setEnv env
  define `Holds (mkConst ``False)
  liftCommandElabM (put on)
theorem boom : False := on
#print axioms boom
-- says: 'boom' depends on axioms: [on]
-- ends: (kernel) 'on' was added without a check, and the kernel refuses it: declaration type mismatch, 'on' has type

-- case: what Lean realizes
/-! Lean adds what it realizes without a check, and has it checked when it carries it over. Here it carries nothing over. (Before v4.35.0 it
says that the constant isn't there, and nobody finds it by its name; it's in the kernel's environment all the same.) -/
def one : Nat := 1
run_meta do
  let here ← IO.mkRef (none : Option Environment)
  try
    realizeConst ``one `made do
      prove `made (mkConst ``False) (mkConst ``trivial)
      let env := .ofKernelEnv (← getEnv).toKernelEnv
      here.set (some env)
      setEnv env
  catch e => logInfo e.toMessageData
  let some env ← here.get | throwError "nothing made"
  setEnv env
-- says: Lean.Meta.realizeConst: made was not added to the environment
-- ends: (kernel) 'made' was added without a check, and the kernel refuses it: declaration type mismatch, 'made' has type

-- case: an inductive type in parts
/-! A constant without constructors, of whose type nobody asked whether it has a proof. -/
inductive Honest : Prop
run_cmd put (.inductInfo {
  name := `part, levelParams := [], type := mkConst ``False, numParams := 0, numIndices := 0, all := [``Honest], ctors := []
  numNested := 0, isRec := false, isUnsafe := false, isReflexive := false })
theorem on : False := part
#print axioms on
-- says: 'on' depends on axioms: [part]
-- ends: (kernel) 'part' was added without a check and without the rest of its declaration, with which alone the kernel can check it

-- case: another description of a type
/-! `Of` has an index, and one constructor whose field says which: described with a parameter instead, it would be one of each. -/
inductive Of : Bool → Type
  | mk (b : Bool) (h : b = false) : Of true
def it : Of true := .mk false rfl
run_cmd do
  let some (.inductInfo v) := (← getEnv).find? ``Of | throwError "no type"
  put (.inductInfo { v with numParams := 1, numIndices := 0 })
-- ends: (kernel) 'Of' was added without a check and without the rest of its declaration, with which alone the kernel can check it

-- case: a constant of the quotient package
run_cmd put (.quotInfo { name := `part, levelParams := [], type := mkConst ``False, kind := .type })
theorem on : False := part
#print axioms on
-- says: 'on' depends on axioms: [part]
-- ends: (kernel) 'part' was added without a check and without the rest of its declaration, with which alone the kernel can check it

-- case: a file that asks for it
/-! What nobody checked is let in, and is an axiom. -/
set_option debug.skipKernelTC true in
theorem mine : 1 = 1 := rfl
run_meta assume `wrong (mkConst ``False) (mkConst ``trivial)
run_meta assume `right (mkConst ``True) (mkConst ``trivial)
theorem on : False := wrong
theorem both : 1 = 1 ∧ True := ⟨mine, right⟩
theorem fine : True := trivial
#print axioms on
#print axioms both
#print axioms fine
-- says: 'on' depends on axioms: [wrong]
-- says: 'both' depends on axioms: [mine, right]
-- says: 'fine' does not depend on any axioms
-- ends: well

-- case: a file that asks for it, and another one under the name
/-! Nobody can come by the `below` that `on` was checked with. -/
set_option debug.skipKernelTC true in
example : 1 = 1 := rfl
run_meta do
  assume `below (mkConst ``False) (mkConst ``trivial)
  prove `on (mkConst ``False) (mkConst `below)
run_cmd put (.axiomInfo { name := `below, levelParams := [], type := mkConst ``True, isUnsafe := false })
#print axioms on
-- says: 'on' depends on axioms: [below, on]
-- ends: well

-- case: a file that doesn't ask for it
/-! Neither here, `set_option debug.skipKernelTC true`, nor below does the user ask for constants without a check. -/
-- set_option debug.skipKernelTC true
/-- set_option debug.skipKernelTC true -/
def words := "set_option debug.skipKernelTC true"
run_cmd do
  let stx ← `(set_option $(mkIdent `debug.skipKernelTC):ident true)
  elabCommand stx
  liftTermElabM (prove `wrong (mkConst ``False) (mkConst ``trivial))
  let env ← IO.processCommands (Parser.mkInputContext words "words") {} (← get)
  setEnv env.commandState.env
theorem on : False := wrong
#print axioms on
-- says: 'on' depends on axioms: [wrong]
-- ends: (kernel) 'wrong' was added without a check, and the kernel refuses it: declaration type mismatch, 'wrong' has type

-- case: what no proof can rest on
/-! No safe constant can name an unsafe one, so nobody asks whether that is right. -/
run_meta do
  let d := .defnDecl { name := `odd, levelParams := [], type := mkConst ``Nat, value := mkConst ``trivial, hints := .abbrev, safety := .unsafe }
  withOptions (debug.skipKernelTC.set · true) (addDecl d)
theorem fine : True := trivial
#print axioms fine
-- says: 'fine' does not depend on any axioms
-- ends: well

-- case: a check without a verdict
/-! The kernel's own terms can't hold a number below zero, so it can't say whether `minus` is right. -/
unsafe def belowZero (n : Nat) : BaseIO Nat :=
  Runtime.markPersistent (unsafeCast (-(Int.ofNat (2 ^ 64 + n))))
#eval! show MetaM Unit from do
  let value := .lit (.natVal (← belowZero 5))
  let d := .defnDecl { name := `minus, levelParams := [], type := mkConst ``Nat, value, hints := .abbrev, safety := .safe }
  withOptions (debug.skipKernelTC.set · true) (addDecl d)
#print axioms minus
-- says: 'minus' depends on axioms: [minus]
-- ends: (kernel) 'minus' was added without a check, and the kernel can't say whether it is right: slean: unsupported: slean-kernel cannot check 'minus'
