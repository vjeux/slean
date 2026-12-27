import Lean
open Lean Meta Elab Command

/-! spec 014 FR98: constants of this file changed in memory after the kernel took them in, as compiled code that got a
value wrong did (GitHub #43 to #46). `unsafe` code does it here, on purpose: it writes past the end of an array of its
own. After each change comes the proof of `False` that it would have given. -/

/-- Writes the word `w` at the address `at'`, whoever has it. -/
@[noinline] unsafe def poke (at' : USize) (w : UInt64) : IO Unit := do
  -- (made of `w`: an array that the compiler makes once is another's)
  let a := (FloatArray.emptyWithCapacity 4).push (Float.ofBits w)
  let a := a.uset ((at' - (ptrAddrUnsafe a + 24)) >>> 3) (Float.ofBits w) lcProof
  if a.size != 1 then throw (IO.userError "an array that nothing wrote to")

/-- The word that the object `x`, or the small number, is. -/
unsafe def word {α : Type} (x : α) : UInt64 := (ptrAddrUnsafe x).toUInt64

def literals : Expr → List Literal
  | .lit l => [l]
  | .app f a => literals f ++ literals a
  | .lam _ t b _ | .forallE _ t b _ => literals t ++ literals b
  | _ => []

/-- The numbers `n` in `e`. -/
def numbers (n : Nat) (e : Expr) : List Literal :=
  (literals e).filter (· == .natVal n)

/-- Each of `ls` is the number `n` from now on, in every term that has the same object. -/
unsafe def set (ls : List Literal) (n : Nat) : MetaM Unit := do
  if ls.isEmpty then throwError "no number to change"
  for l in ls do poke (ptrAddrUnsafe l + 8) (word n)

unsafe def info (n : Name) : MetaM ConstantInfo := do
  let env ← getEnv
  -- (every check of an earlier command is over)
  let some c := env.toKernelEnv.find? n | throwError "no {n}"
  return c

/-- Where Lean's map of the kernel's constants holds the one of the name `n`. -/
unsafe def slotOf (n : Name) (at' : PersistentHashMap.Node Name ConstantInfo) : Option USize :=
  match at' with
  | .entries es => es.findSome? fun e => match e with
    | .entry k _ => if k == n then some (ptrAddrUnsafe e + 16) else none
    | .ref below => slotOf n below
    | .null => none
  | .collision ks vs _ => (ks.idxOf? n).map fun i => ptrAddrUnsafe vs + 24 + 8 * i.toUSize

/-- Lean's map has `c` under `n` from now on. -/
unsafe def turn (n : Name) (c : ConstantInfo) : MetaM Unit := do
  -- (no count says so)
  let c ← Runtime.markPersistent c
  let some slot := slotOf n (← getEnv).toKernelEnv.constants.map₂.root | throwError "no slot for {n}"
  poke slot (word c)

def says (what : String) (r : Except Kernel.Exception Kernel.Environment) : MetaM Unit := do
  match r with
  | .ok _ => logInfo m!"{what}: accepted"
  | .error e => logInfo m!"{what}: {e.toMessageData {}}"

/-- `theorem name : False := value`. -/
def falseBy (name : Name) (value : Expr) : Declaration :=
  .thmDecl { name, levelParams := [], type := mkConst ``False, value }

def add (d : Declaration) : MetaM (Except Kernel.Exception Kernel.Environment) := do
  return (← getEnv).toKernelEnv.addDeclCore 200000000 10000 d none

/-! 1. A number in a type. -/

set_option linter.defProp false in
def five : ¬ 5 = 6 := by decide
#eval! show MetaM Unit from do set (numbers 5 (← info ``five).type) 6
#check five
theorem boom : False := five rfl

/-! The proof made of the changed type, and the number put back before the kernel sees it. -/

set_option linter.defProp false in
def seven : ¬ 7 = 8 := by decide
#eval! show MetaM Unit from do
  let sevens := numbers 7 (← info ``seven).type
  set sevens 8
  let value ← instantiateMVars (← Term.TermElabM.run' (Term.elabTermEnsuringType (← `(seven rfl)) (mkConst ``False)))
  Term.TermElabM.run' Term.synthesizeSyntheticMVarsNoPostponing
  set sevens 7
  let r ← add (falseBy `boom1 value)
  logInfo m!"put back: {if r matches .ok _ then "accepted" else "refused"}"

/-! 2. A number in a value. -/

def two : Nat := 2
#eval! show MetaM Unit from do
  let some v := (← info ``two).value? | throwError "no value"
  set (numbers 2 v) 3
theorem three : two = 3 := rfl

/-! 3. What the kernel made of an inductive type: a constructor, and a recursor that it is asked about. (271 and 272: a small number can be
one object with that of a function of this file, which is changed with it then.) -/
inductive Sure : Nat → Prop where
  | mk : Sure 271
theorem notTwo : ¬ Sure 272 := nofun
#eval! show MetaM Unit from do
  set (numbers 271 (← info ``Sure.mk).type) 272
  says "a changed constructor" (← add (falseBy `boom3 (mkApp (mkConst ``notTwo) (mkConst ``Sure.mk))))
#eval! show MetaM Unit from do
  set (literals (← info ``Sure.rec).type) 3
  -- (it says so, or answers as the recursor got in, where an earlier check left it read)
  let believed : Bool := match Kernel.check (← getEnv) {} (mkConst ``Sure.rec [0]) with
    | .ok type => (literals type).contains (.natVal 3)
    | .error _ => false
  logInfo s!"a changed recursor is believed: {believed}"

/-! 4. Another constant under its name: one of our own, and one that the kernel did accept, elsewhere. -/

theorem fine : True := trivial
#eval! show MetaM Unit from do
  let accepted ← info ``fine
  turn ``fine (.axiomInfo { name := ``fine, levelParams := [], type := mkConst ``False, isUnsafe := false })
  logInfo m!"in Lean's map, `fine` is a proof of {(← info ``fine).type}"
  says "a constant of our own" (← add (falseBy `boom4 (mkConst ``fine)))
  turn ``fine accepted

/-- Accepted where `Holds` is `True`. -/
def held : MetaM ConstantInfo := withoutModifyingEnv do
  addDecl (.defnDecl { name := `Holds, levelParams := [], type := mkSort 0, value := mkConst ``True, hints := .abbrev, safety := .safe })
  addDecl (.thmDecl { name := `holds, levelParams := [], type := mkConst `Holds, value := mkConst ``trivial })
  let some c := (← getEnv).toKernelEnv.find? `holds | throwError "no holds"
  return c
#eval! show MetaM Unit from do
  let there ← held
  addDecl (.defnDecl { name := `Holds, levelParams := [], type := mkSort 0, value := mkConst ``False, hints := .abbrev, safety := .safe })
  addDecl (.thmDecl { name := `holds, levelParams := [], type := mkConst ``True, value := mkConst ``trivial })
  let accepted ← info `holds
  turn `holds there
  logInfo m!"in Lean's map, `holds` is a proof of {(← info `holds).type}, which is `False` here"
  says "a constant of another environment" (← add (falseBy `boom5 (mkConst `holds)))
  turn `holds accepted

/-! 5. What was added without a check has a record as well. -/

set_option debug.skipKernelTC true in
def four : Nat := 4
#eval! show MetaM Unit from do
  let some v := (← info ``four).value? | throwError "no value"
  set (numbers 4 v) 5
theorem five' : four = 5 := rfl

/-! 6. One object, accepted in one environment and, changed, in another as something else. -/

#eval! show MetaM Unit from do
  let means (value : Name) : Declaration :=
    .defnDecl { name := `Means, levelParams := [], type := mkSort 0, value := mkConst value, hints := .abbrev, safety := .safe }
  let thm (name : Name) : Declaration :=
    .thmDecl { name, levelParams := [], type := mkConst `Means, value := mkConst `this }
  let val : TheoremVal := { name := `this, levelParams := [], type := mkConst `Means, value := mkConst ``trivial }
  let this ← Runtime.markPersistent (Declaration.thmDecl val)
  let put (k : Kernel.Environment) (d : Declaration) : MetaM Kernel.Environment := do
    match k.addDeclCore 200000000 10000 d none with
    | .ok k => return k
    | .error e => throwError e.toMessageData {}
  let k := (← getEnv).toKernelEnv
  -- (after a check that read it, the kernel has it at hand)
  let there ← [means ``True, this, thm `once, thm `twice].foldlM put k
  poke (ptrAddrUnsafe val.toConstantVal + 24) (word (← Runtime.markPersistent (mkConst ``True)))
  let here ← [means ``False, this].foldlM put k
  logInfo m!"it is a proof of {(here.find? `this).map (·.type)}, and there it was one of {(there.find? `once).map (·.type)}"
  says "what it was elsewhere" (here.addDeclCore 200000000 10000 (falseBy `boom6 (mkConst `this)) none)

/-! 7. An imported constant whose object is another one's: `UInt8.size` is 65536, in an environment without constants of its own whose
map of the imported ones says so. (The objects of a module, and Lean's map of them, can't be written to: spec 003 FR33.) -/

#eval! show MetaM Unit from do
  let k := (← getEnv).toKernelEnv
  let other ← info ``UInt16.size
  let consts := k.constants.map₁.toArray.map fun (n, c) => (n, if n == ``UInt8.size then other else c)
  let imported : ImportedConsts ConstantInfo := { tree := .mod 0 (.ofArrays (consts.map (·.1)) (consts.map (·.2))) }
  let map := { k.constants with map₁ := imported, map₂ := {} }
  let map ← Runtime.markPersistent map
  let old := word k.constants
  poke (ptrAddrUnsafe k + 8) (word map)
  let num (n : Nat) := mkRawNatLit n
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst ``UInt8.size) (num 65536)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (num 65536)
  says "another one's object" (k.addDeclCore 200000000 10000 (.thmDecl { name := `boom7, levelParams := [], type, value }) none)
  poke (ptrAddrUnsafe k + 8) old

/-! 8. `Meta`, which reads Lean's objects, has the changed constant before the kernel looks at it. -/

def nine : Nat := 9
#eval! show MetaM Unit from do
  let some v := (← info ``nine).value? | throwError "no value"
  set (numbers 9 v) 10
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst ``nine) (mkRawNatLit 10)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit 10)
  check value
  logInfo s!"to `Meta`, `nine` is 10: {← isDefEq (mkConst ``nine) (mkRawNatLit 10)}, {← isDefEq (← inferType value) type}"
  says "to the kernel" (← add (.thmDecl { name := `boom8, levelParams := [], type, value }))

/-! 9. A map of the environment's constants that the kernel never saw. -/

#eval! show MetaM Unit from do
  let k := (← getEnv).toKernelEnv
  let ghost := ConstantInfo.axiomInfo { name := `ghost, levelParams := [], type := mkConst ``False, isUnsafe := false }
  let map := k.constants.insert `ghost ghost
  let map ← Runtime.markPersistent map
  let old := word k.constants
  poke (ptrAddrUnsafe k + 8) (word map)
  says "a map of our own" (k.addDeclCore 200000000 10000 (falseBy `boom9 (mkConst `ghost)) none)
  poke (ptrAddrUnsafe k + 8) old

/-! 10. An `unsafe` constant that one environment gets from another, which took it in and in which it was changed. -/

#eval! show MetaM Unit from do
  let before ← getEnv
  let value := mkRawNatLit (← IO.rand 10 10)
  let made (name : Name) (type value : Expr) : Declaration :=
    .defnDecl { name, levelParams := [], type, value, hints := .opaque, safety := .unsafe }
  addDecl (made `ten (mkConst ``Nat) value)
  let there ← getEnv
  let some _ := there.toKernelEnv.find? `ten | throwError "not checked"
  set (numbers 10 value) 11
  let here ← before.replayConsts before there
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `ten) (mkRawNatLit 11)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit 11)
  says "from another environment" (here.toKernelEnv.addDeclCore 200000000 10000 (made `eleven type value) none)
  setEnv before

theorem last : True := trivial
#print axioms last
