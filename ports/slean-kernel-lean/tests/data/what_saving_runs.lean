module
public import Lean
public meta import Lean
open Lean Meta

/-! spec 014 FR99: saving a module runs the file's own code. What it changes gets into no file. (The test runs what stands here with
each of the cases below it, and each run is to end as its last line says, with no file.) -/

/-- Writes the word `w` at the address `at'`, whoever has it. -/
@[noinline] meta unsafe def poke (at' : USize) (w : UInt64) : IO Unit := do
  -- (made of `w`: an array that the compiler makes once is another's)
  let a := (FloatArray.emptyWithCapacity 4).push (Float.ofBits w)
  let a := a.uset ((at' - (ptrAddrUnsafe a + 24)) >>> 3) (Float.ofBits w) lcProof
  if a.size != 1 then throw (IO.userError "an array that nothing wrote to")

/-- Writes each word at its address, once somebody asks. -/
meta unsafe def later (words : List (USize × UInt64)) : Thunk Nat := Thunk.mk fun _ =>
  match unsafeIO (do for (a, w) in words do poke a w) with
  | .ok _ => 1
  | .error _ => 0

/-- `change` is done to each entry of the list of what the module's constants were declared as, while the module is saved: a thunk among the entries of another extension, which is saved
before that list, does it. (The names in it are its own.) -/
meta unsafe def whileSaved (change : Name × ConstantKind → IO Unit) : IO Unit := do
  let list ← IO.mkRef (#[] : Array EnvExtensionEntry)
  let over : Thunk Nat := Thunk.mk fun _ =>
    match unsafeIO (do for entry in ← list.get do change (unsafeCast entry)) with
    | .ok _ => 1
    | .error _ => 0
  let own (entry : EnvExtensionEntry) : EnvExtensionEntry :=
    let (name, kind) : Name × ConstantKind := unsafeCast entry
    unsafeCast (Name.mkSimple (String.ofList name.toString.toList), kind)
  let changed (name : String) (f : OLeanEntries (Array EnvExtensionEntry) → OLeanEntries (Array EnvExtensionEntry)) : IO Unit :=
    persistentEnvExtensionsRef.modify (·.map fun e =>
      if !e.name.toString.endsWith name then e else { e with exportEntriesFn := fun env s => f (e.exportEntriesFn env s) })
  changed "namespacesExt" fun all => { all with exported := all.exported.push (unsafeCast over) }
  changed "privateConstKindsExt" fun all =>
    let its := all.private.map own
    match unsafeIO (list.set its) with | .ok _ => { exported := its, server := its, «private» := its } | .error _ => default

def seven : Nat := 7
theorem is_seven : seven = 7 := rfl

-- case: a constant
/-! A thunk among an extension's entries, which saving the module's first part forces, writes over a constant that the last one has. -/
/-- The numbers `n` in `e`. -/
meta def numbers (n : Nat) : Expr → List Literal
  | .lit l => if l == .natVal n then [l] else []
  | .app f a => numbers n f ++ numbers n a
  | _ => []

#eval! show MetaM Unit from do
  let some c := (← getEnv).toKernelEnv.find? ``seven | throwError "no seven"
  let ls := numbers 7 c.value!
  if ls.isEmpty then throwError "no number to change"
  let ranges : DeclarationRanges := unsafeCast (later (ls.map fun l => (ptrAddrUnsafe l + 8, (ptrAddrUnsafe 8).toUInt64)))
  modifyEnv fun env => declRangeExt.insert env `seven ranges
-- ends: seven' was changed after it was added to the environment

-- case: an import
/-! An extension that is asked for its entries writes over the name of an imported module: its text and its hash are another module's
then, and the file would say that it imports that one. -/
#eval! show MetaM Unit from do
  let some i := (← getEnv).header.imports.find? (·.module == `Lean) | throwError "no import"
  let .str _ s := i.module | throwError "no name"
  let another := later [(ptrAddrUnsafe s + 32, 0x64616548), (ptrAddrUnsafe i.module + 24, (`Head).hash)]
  persistentEnvExtensionsRef.modify (·.map fun e =>
    if e.name != ``protectedExt then e else
    { e with exportEntriesFn := fun env s => if another.get == 1 then e.exportEntriesFn env s else default })
-- ends: the module isn't what was checked: its header, `module` and the imports, was changed

-- case: what a constant was declared as
/-! That a theorem was declared as a definition. -/
public theorem shown : 1 = 1 := rfl
#eval! whileSaved fun entry => poke (ptrAddrUnsafe entry + 16) (ptrAddrUnsafe 0).toUInt64
-- ends: the module isn't what was checked: its list of what its constants were declared as was changed

-- case: a name in that list
/-! It gets another hash, by which nobody who imports the module finds it. -/
public theorem shown : 1 = 1 := rfl
#eval! whileSaved fun entry => poke (ptrAddrUnsafe entry.1 + 24) (entry.1.hash + 1)
-- ends: the module isn't what was checked: corrupt olean: the name at
