import Lean
open Lean Meta Elab Command

/-! spec 014 FR99: what Lean's objects say of a constant when a run reports on it, ends, or writes the module is another
thing than what the kernel took in. (The test runs what stands here once with each of the cases below it.) -/

/-- Writes the word `w` at the address `at'`, whoever has it. -/
@[noinline] unsafe def poke (at' : USize) (w : UInt64) : IO Unit := do
  -- (made of `w`: an array that the compiler makes once is another's)
  let a := (FloatArray.emptyWithCapacity 4).push (Float.ofBits w)
  let a := a.uset ((at' - (ptrAddrUnsafe a + 24)) >>> 3) (Float.ofBits w) lcProof
  if a.size != 1 then throw (IO.userError "an array that nothing wrote to")

/-- The word that the object `x`, or the small number, is. -/
unsafe def word {α : Type} (x : α) : UInt64 := (ptrAddrUnsafe x).toUInt64

/-- The numbers `n` in `e`. -/
def numbers (n : Nat) : Expr → List Literal
  | .lit l => if l == .natVal n then [l] else []
  | .app f a => numbers n f ++ numbers n a
  | .lam _ t b _ | .forallE _ t b _ => numbers n t ++ numbers n b
  | _ => []

/-- Each of `ls` is the number `n` from now on, in every term that has the same object. -/
unsafe def set (ls : List Literal) (n : Nat) : MetaM Unit := do
  if ls.isEmpty then throwError "no number to change"
  for l in ls do poke (ptrAddrUnsafe l + 8) (word n)

def info (n : Name) : MetaM ConstantInfo := do
  let some c := (← getEnv).toKernelEnv.find? n | throwError "no {n}"
  return c

/-- `theorem name : type := value`, accepted when this returns. -/
def add (name : Name) (type value : Expr) : MetaM Unit := do
  match (← getEnv).addDeclCore 200000000 10000 (.thmDecl { name, levelParams := [], type, value }) none with
  | .ok env => setEnv env
  | .error e => throwError e.toMessageData {}

/-- `def name : type := value`, accepted when this returns, or put in without a check. -/
def define (name : Name) (type value : Expr) (levelParams : List Name := []) (doCheck := true) : MetaM Unit := do
  let d := .defnDecl { name, levelParams, type, value, hints := .abbrev, safety := .safe }
  match (← getEnv).addDeclCore 200000000 10000 d none doCheck with
  | .ok env => setEnv env
  | .error e => throwError e.toMessageData {}

/-- A number below zero, which is none. -/
unsafe def belowZero (n : Nat) : BaseIO Nat :=
  Runtime.markPersistent (unsafeCast (-(Int.ofNat (2 ^ 64 + n))))

/-- Where Lean's map of the kernel's constants holds the name `n`, and where the constant of that name. -/
unsafe def slotsIn (n : Name) (at' : PersistentHashMap.Node Name ConstantInfo) : Option (USize × USize) :=
  match at' with
  | .entries es => es.findSome? fun e => match e with
    | .entry k _ => if k == n then some (ptrAddrUnsafe e + 8, ptrAddrUnsafe e + 16) else none
    | .ref below => slotsIn n below
    | .null => none
  | .collision ks vs _ => (ks.idxOf? n).map fun i =>
    (ptrAddrUnsafe ks + 24 + 8 * i.toUSize, ptrAddrUnsafe vs + 24 + 8 * i.toUSize)

unsafe def slots (n : Name) : MetaM (USize × USize) := do
  let some at' := slotsIn n (← getEnv).toKernelEnv.constants.map₂.root | throwError "no {n}"
  return at'

def eqNat (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
def reflNat (a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) a

-- case: never read again
/-! A constant changes after the last check that reads it: only an importer would. -/
def seven : Nat := 7
theorem is_seven : seven = 7 := rfl
#eval! show MetaM Unit from do
  let some value := (← info ``seven).value? | throwError "no value"
  set (numbers 7 value) 8
-- ends: (kernel) 'seven' was changed after it was added to the environment

-- case: put back
/-! The number is 1 while the kernel reads it, and 2 before and afterwards. -/
#eval! show MetaM Unit from do
  let l := Literal.natVal (← IO.rand 2 2)
  set [l] 1
  add `boom (eqNat (mkRawNatLit 1) (.lit l)) (reflNat (mkRawNatLit 1))
  set [l] 2
#check boom
#print axioms boom
-- says: 'boom' depends on axioms: [boom]
-- ends: (kernel) 'boom' was changed after it was added to the environment

-- case: read before
/-! The kernel has a term from an earlier check, and Lean's object says something else by the time that it's the type of
a theorem. -/
set_option linter.defProp false in
def five : ¬ 5 = 6 := by decide
theorem once : ¬ 5 = 6 := five
theorem twice : ¬ 5 = 6 := five
#eval! show MetaM Unit from do
  let type := (← info ``five).type
  set (numbers 5 type) 6
  add `later type (mkConst ``five)
-- ends: (kernel) 'five' was changed after it was added to the environment

-- case: hidden from a report
/-! An axiom's name is another while a report reads it, and what it was afterwards. -/
axiom bad : False
theorem cheat : False := bad
#eval! show CommandElabM Unit from do
  let some value := (← liftTermElabM (info ``cheat)).value? (allowOpaque := true) | throwError "no value"
  let .const n _ := value | throwError "no constant"
  poke (ptrAddrUnsafe value + 8) (word (← Runtime.markPersistent ``trivial))
  elabCommand (← `(#print axioms cheat))
  poke (ptrAddrUnsafe value + 8) (word n)
#print axioms cheat
-- says: 'cheat' depends on axioms: [cheat]
-- says: 'cheat' depends on axioms: [bad]
-- ends: well

-- case: another in its place
/-! The same, with another accepted constant in the place of the theorem. -/
axiom bad : False
theorem cheat : False := bad
theorem fine : True := trivial
#eval! show CommandElabM Unit from do
  let (cheat, fine) := (← liftTermElabM (info ``cheat), ← liftTermElabM (info ``fine))
  let (_, slot) ← liftTermElabM (slots ``cheat)
  poke slot (word fine)
  elabCommand (← `(#print axioms cheat))
  poke slot (word cheat)
#print axioms cheat
-- says: 'cheat' depends on axioms: [cheat]
-- says: 'cheat' depends on axioms: [bad]
-- ends: well

-- case: not to be found
/-! The same, with an axiom that Lean's map doesn't find. -/
axiom bad : False
theorem cheat : False := bad
#eval! show CommandElabM Unit from do
  let (name, _) ← liftTermElabM (slots ``bad)
  let other ← Runtime.markPersistent `elsewhere
  let .const n _ := (← liftTermElabM (info ``cheat)).value! (allowOpaque := true) | throwError "no constant"
  let bad ← Runtime.markPersistent n
  poke name (word other)
  elabCommand (← `(#print axioms cheat))
  poke name (word bad)
#print axioms cheat
-- says: 'cheat' depends on axioms: [bad]
-- ends: well

-- case: taken out
/-! Lean's map has another constant in the place of one that a theorem uses. The module is without it, so that whoever
imports it could declare one of that name. -/
def one : Nat := 1
theorem one_eq : one = 1 := rfl
#eval! show MetaM Unit from do
  let (_, slot) ← slots ``one
  poke slot (word (← info ``one_eq))
-- ends: (kernel) 'one' was changed after it was added to the environment

-- case: below zero
/-! The number 0 becomes one below zero, which the kernel's own terms can't hold: something stands in its place there. The
same in the four cases after this one, with other things that they can't hold. -/
#eval! show MetaM Unit from do
  let l := Literal.natVal (← IO.rand 0 0)
  define `zero (mkConst ``Nat) (.lit l)
  add `zero_is (eqNat (mkConst `zero) (mkRawNatLit 0)) (reflNat (mkRawNatLit 0))
  poke (ptrAddrUnsafe l + 8) (word (← belowZero 5))
  try add `again (eqNat (mkConst `zero) (mkRawNatLit 0)) (reflNat (mkRawNatLit 0))
  catch e => logInfo m!"again: {e.toMessageData}"
#print axioms zero_is
-- says: again: (kernel) 'zero' was changed after it was added to the environment
-- says: 'zero_is' depends on axioms: [zero]
-- ends: (kernel) 'zero' was changed after it was added to the environment

-- case: no text
/-! The empty string becomes one of a byte that is no text. -/
#eval! show MetaM Unit from do
  let l := Literal.strVal ("".pushn 'a' (← IO.rand 0 0))
  define `empty (mkConst ``String) (.lit l)
  poke (ptrAddrUnsafe l + 8) (word (← Runtime.markPersistent (String.fromUTF8 (ByteArray.mk #[0xff]) lcProof)))
-- ends: (kernel) 'empty' was changed after it was added to the environment

-- case: a variable
/-! The innermost variable becomes one that's far outside. -/
#eval! show MetaM Unit from do
  let nat := mkConst ``Nat
  let y := Expr.bvar (← IO.rand 0 0)
  define `second (← mkArrow nat (← mkArrow nat nat)) (.lam `x nat (.lam `y nat y .default) .default)
  poke (ptrAddrUnsafe y + 8) (word (← Runtime.markPersistent (2 ^ (64 + (← IO.rand 0 0)))))
-- ends: (kernel) 'second' was changed after it was added to the environment

-- case: a count
/-! A constructor without fields gets very many. -/
inductive Alone | alone
#eval! show MetaM Unit from do
  let .ctorInfo c ← info ``Alone.alone | throwError "no constructor"
  poke (ptrAddrUnsafe c + 40) (word (← Runtime.markPersistent (2 ^ (64 + (← IO.rand 0 0)))))
-- ends: (kernel) 'Alone.alone' was changed after it was added to the environment

-- case: a name
/-! What has no name gets one with a number below zero: a binder, and a universe parameter where the type has it. -/
#eval! show MetaM Unit from do
  let nat := mkConst ``Nat
  let none ← Runtime.markPersistent (Name.num .anonymous (← belowZero 5))
  let id := Expr.lam .anonymous nat (.bvar 0) .default
  define `same (← mkArrow nat nat) id
  let u := Level.param (if (← IO.rand 0 0) == 0 then .anonymous else `u)
  define `kind (.sort (.succ u)) (.sort u) (levelParams := [.anonymous])
  poke (ptrAddrUnsafe id + 8) (word none)
  poke (ptrAddrUnsafe u + 8) (word none)
-- ends: (kernel) 'same' was changed after it was added to the environment
-- ends: (kernel) 'kind' was changed after it was added to the environment

-- case: the hash of a name
/-! Lean's maps find a name by the hash that its object has with it. With another hash the constant would be in the module, and
nobody who imports it would find it. -/
def one : Nat := 1
theorem one_eq : one = 1 := rfl
#eval! show MetaM Unit from do
  poke (ptrAddrUnsafe (← info ``one).name + 24) 12345
-- ends: (kernel) 'one' was changed after it was added to the environment

-- case: the hash of a name that the kernel knows
/-! The kernel has read this object of an imported constant's name before it gets another hash. By that hash the imports have no
constant of the name, so a second one would get in. -/
#eval! show MetaM Unit from do
  let n := Name.str (.str .anonymous "Nat") ("pr" ++ "ed")
  let e := .app (mkConst n) (mkRawNatLit 0)
  -- (it's kept from the third declaration on)
  add `t₁ (eqNat e e) (reflNat e)
  add `t₂ (eqNat e e) (mkConst `t₁)
  add `t₃ (eqNat e e) (mkConst `t₂)
  let hash := n.hash
  poke (ptrAddrUnsafe n + 24) 12345
  define n (mkConst ``Nat) (mkRawNatLit 2)
  poke (ptrAddrUnsafe n + 24) hash
-- ends: slean-kernel cannot check 'Nat.pred' (unsupported (a name with a wrong hash))

-- case: another below zero
/-! A constant that got in without a check has a number below zero, and another one later. In the type of the second one
stands what the kernel's own terms can't hold, and its value changes. -/
#eval! show MetaM Unit from do
  let nat := mkConst ``Nat
  let l := Literal.natVal (← belowZero 5)
  define `minus nat (.lit l) (doCheck := false)
  let seven := Literal.natVal (← IO.rand 7 7)
  let type := Expr.forallE (.num .anonymous (← belowZero 5)) nat nat .default
  define `always type (.lam `x nat (.lit seven) .default) (doCheck := false)
  poke (ptrAddrUnsafe l + 8) (word (← belowZero 6))
  poke (ptrAddrUnsafe seven + 8) (word 8)
-- ends: (kernel) 'minus' was changed after it was added to the environment
-- ends: (kernel) 'always' was changed after it was added to the environment

-- case: a number below zero
/-! Nothing is wrong here: a constant that got in without a check, as the file asks for, has a number that the kernel's own terms can't
hold. It is itself, and stays what it was. -/
set_option debug.skipKernelTC true in
example : 1 = 1 := rfl
#eval! show MetaM Unit from do
  define `minus (mkConst ``Nat) (.lit (.natVal (← belowZero 5))) (doCheck := false)
  try add `reads (eqNat (mkConst `minus) (mkRawNatLit 0)) (reflNat (mkRawNatLit 0))
  catch e => logInfo e.toMessageData
theorem fine : True := trivial
#print axioms fine
-- says: the value of 'minus' could not be loaded: a natural number literal holding a negative number))
-- says: 'fine' does not depend on any axioms
-- ends: well

-- case: names below zero
/-! Nor here: two such constants have names that hold a number below zero. But a module of v4.37 has a tree of its constants' names, which
slean reads before it writes the module, and it reads no such name: the module isn't written. -/
set_option debug.skipKernelTC true in
example : 1 = 1 := rfl
#eval! show MetaM Unit from do
  for k in [5, 6] do
    define (.num `odd (← belowZero k)) (mkConst ``Nat) (mkRawNatLit k) (doCheck := false)
theorem fine : True := trivial
#print axioms fine
-- says: 'fine' does not depend on any axioms
-- writes: (kernel) the module isn't what was checked: corrupt olean: negative Nat at

-- case: a number beside a term
/-! The number that Lean keeps beside a term, and that it believes when it reads a module, says that the term has no
universe parameter. (Nobody reads it in a run that writes none.) -/
def N.{u} : Prop := ∀ (α : Sort u) (a b : α), a = b
theorem n0 : N.{0} := fun _ _ _ => rfl
#eval! show MetaM Unit from do
  let e := (← info ``N).value!
  unless e.hasLevelParam do throwError "no parameter"
  -- (three objects, then the number)
  poke (ptrAddrUnsafe e + 32) ((show UInt64 from e.data) &&& ~~~((1 : UInt64) <<< 43))
-- writes: (kernel) the module isn't what was checked: corrupt olean: the expression at

-- case: one pattern in two places
/-! Nothing is changed here. A pattern's metadata has its syntax, with its places in the source, and two that differ in
those alone are one to the kernel. -/
theorem twice : (fun ((a, b) : Nat × Nat) => a + b) = (fun ((a, b) : Nat × Nat) => a + b) := rfl
theorem again : (fun ((a, b) : Nat × Nat) => a + b) = (fun ((a, b) : Nat × Nat) => a + b) := twice
#print axioms again
-- says: 'again' does not depend on any axioms
-- ends: well

-- case: terms that only a metaprogram writes
/-! Nothing is changed here either. No check has seen these constants, as the file asks for, and what they are when they got in is what
is written: fields that no structure has, however long their numbers are, and variables of nobody's. -/
set_option debug.skipKernelTC true in
example : 1 = 1 := rfl
run_meta
  let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 2)
  let odd : List (Name × Expr) := [
    (`last31, .proj ``Prod (2 ^ 31 - 1) pair), (`first32, .proj ``Prod (2 ^ 31) pair), (`last32, .proj ``Prod (2 ^ 32 - 1) pair),
    (`first33, .proj ``Prod (2 ^ 32) pair), (`last64, .proj ``Prod (2 ^ 64 - 1) pair), (`first65, .proj ``Prod (2 ^ 64) pair),
    (`long, .proj ``Prod (2 ^ 200 + 1) pair), (`loose, .bvar 7), (`free, .fvar ⟨`f⟩), (`hole, .mvar ⟨`m⟩),
    (`numeral, mkRawNatLit (2 ^ 200)), (`name, mkConst (.num (.num .anonymous (2 ^ 70)) 5)),
    (`level, .sort (.succ (.max (.param `u) (.imax .zero (.mvar ⟨`l⟩)))))]
  for (name, value) in odd do
    let d := .defnDecl { name, levelParams := [], type := mkConst ``Nat, value, hints := .abbrev, safety := .safe }
    match (← getEnv).addDeclCore 0 0 d none (doCheck := false) with
    | .ok env => setEnv env
    | .error e => throwError e.toMessageData {}
-- ends: well

-- case: other imports
/-! The header says `Lean.Elab` where the source says `Lean`. -/
/-- `name`: the structure `s` with another field `f`, made through its constructor, which may be private. -/
def mkSetter (s f name : Name) : MetaM Unit := do
  let env ← getEnv
  let some (.inductInfo iv) := env.toKernelEnv.find? s | throwError "no {s}"
  let ctor := iv.ctors.head!
  let some k := env.toKernelEnv.find? ctor | throwError "no {ctor}"
  let some i := (getStructureFields env s).findIdx? (fun g => (privateToUserName g).eraseMacroScopes == f) | throwError "no field {f}"
  forallTelescope k.type fun xs _ => do
    withLocalDeclD `old (mkConst s) fun old => do
    withLocalDeclD `new (← inferType xs[i]!) fun new => do
      let alt ← mkLambdaFVars xs (mkAppN (mkConst ctor) (xs.set! i new))
      let v := mkAppN (mkConst (mkCasesOnName s) [1]) #[← mkLambdaFVars #[old] (mkConst s), old, alt]
      let value ← mkLambdaFVars #[old, new] v
      addAndCompile (.defnDecl { name, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe })

run_meta mkSetter ``Lean.Kernel.Environment `header `setHeader
run_meta do
  let f := mkPrivateNameCore `Lean.Environment `Lean.Environment.modifyCheckedAsync
  let some k := (← getEnv).toKernelEnv.find? f | throwError "no {f}"
  addAndCompile (.defnDecl { name := `modifyAll, levelParams := [], type := k.type, value := mkConst f, hints := .abbrev, safety := .safe })
run_meta mkSetter ``Lean.EnvironmentHeader `imports `setImports
run_meta do
  let is := (← getEnv).header.imports.map fun i => if i.module == `Lean then { i with module := `Lean.Elab } else i
  modifyEnv fun env => modifyAll env fun k => setHeader k (setImports k.header is)
-- writes: the module's header isn't what its source says

-- case: a module
/-! The header says that the file is a `module`, which its source doesn't. -/
/-- `name`: the structure `s` with another field `f`, made through its constructor, which may be private. -/
def mkSetter (s f name : Name) : MetaM Unit := do
  let env ← getEnv
  let some (.inductInfo iv) := env.toKernelEnv.find? s | throwError "no {s}"
  let ctor := iv.ctors.head!
  let some k := env.toKernelEnv.find? ctor | throwError "no {ctor}"
  let some i := (getStructureFields env s).findIdx? (fun g => (privateToUserName g).eraseMacroScopes == f) | throwError "no field {f}"
  forallTelescope k.type fun xs _ => do
    withLocalDeclD `old (mkConst s) fun old => do
    withLocalDeclD `new (← inferType xs[i]!) fun new => do
      let alt ← mkLambdaFVars xs (mkAppN (mkConst ctor) (xs.set! i new))
      let v := mkAppN (mkConst (mkCasesOnName s) [1]) #[← mkLambdaFVars #[old] (mkConst s), old, alt]
      let value ← mkLambdaFVars #[old, new] v
      addAndCompile (.defnDecl { name, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe })

run_meta mkSetter ``Lean.Kernel.Environment `header `setHeader
run_meta do
  let f := mkPrivateNameCore `Lean.Environment `Lean.Environment.modifyCheckedAsync
  let some k := (← getEnv).toKernelEnv.find? f | throwError "no {f}"
  addAndCompile (.defnDecl { name := `modifyAll, levelParams := [], type := k.type, value := mkConst f, hints := .abbrev, safety := .safe })
run_meta mkSetter ``Lean.EnvironmentHeader `isModule `setIsModule
run_meta modifyEnv fun env => modifyAll env fun k => setHeader k (setIsModule k.header true)
-- writes: the module's header isn't what its source says
