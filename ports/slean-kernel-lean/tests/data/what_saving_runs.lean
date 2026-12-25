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
