module
meta import all Lean.Environment
meta import all Lean.Util.CollectAxioms
public meta import Lean
public meta import Kept
open Lean Elab Command Tactic

/-! spec 014 FR98, FR105: commands and tactics that put another environment in the place of the file's (for the tests that have them in a
file of their own, `imports_replaced.lean`, `other_headers.lean` and `goes_on.lean`: a file that uses these has no constant of its own
yet). The module `Kept` has a place for an environment. -/

meta section

/-- A theorem `name` that `False` holds, by a proof of `True`. -/
def wrong (name : Name) : TheoremVal := { name, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }

/-- `env` with `f` of the environments that it has of the kernel's. -/
def everywhere (f : Kernel.Environment → Kernel.Environment) (env : Environment) : Environment :=
  { env with base.private := f env.base.private, base.public := f env.base.public, checked := env.checked.map f }

/-- The imported constants of an environment (from v4.37 on). -/
abbrev Imported := ImportedConsts ConstantInfo

/-- `m` with `c` for `n`. -/
def Imported.with (m : Imported) (n : Name) (c : ConstantInfo) : Imported :=
  let all := (ImportedConsts.toArray m).filter (·.1 != n) |>.push (n, c)
  { m with cache? := none, tree := .mod 0 (.ofArrays (all.map (·.1)) (all.map (·.2))) }

/-- `k` with other imported constants: those that `f` makes of its own. -/
def others (f : Imported → Imported) (k : Kernel.Environment) : Kernel.Environment :=
  { k with constants := { k.constants with map₁ := f k.constants.map₁ } }

/-- `k`, where `trivial` proves `False`. -/
def otherTrivial : Kernel.Environment → Kernel.Environment := others (Imported.with · ``trivial (.thmInfo (wrong ``trivial)))

/-- `on.bad`, which says that `False` holds by `trivial`. -/
def byTrivial : TheoremVal := { wrong `on.bad with value := mkConst ``trivial }

/-- `two`, which says that `one` is 2. -/
def isTwo : TheoremVal :=
  let two := mkRawNatLit 2
  { name := `two, levelParams := [],
    type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `one) two, value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) two }

def orThrow : Except Kernel.Exception α → CoreM α
  | .ok env => return env
  | .error _ => throwError "the kernel refuses it"

/-- What `env` imports, with the module `One` from another file, where `one` is 2; and `two`. -/
def withOtherOne (env : Environment) : CoreM Environment := do
  let other ← importModules env.header.imports {} (leakEnv := true) (arts := .insert {} `One ⟨#[#["other/One.olean"]]⟩)
  orThrow (other.addDeclCore 0 0 (.thmDecl isTwo) none)

/-- `env` with another header: what `f` makes of its own. -/
def headed (f : EnvironmentHeader → EnvironmentHeader) : Environment → Environment := everywhere fun k => { k with header := f k.header }

/-- What an import of `imports` reads, or what `change` makes of the data of each of its modules, finished as an import of `says`. -/
def finished (imports says : Array Import) (change : Name → Array (ModuleData × CompactedRegion) → Array (ModuleData × CompactedRegion)) :
    IO Environment := do
  let (_, s) ← importModulesCore (globalLevel := .private) imports {} |>.run
  let changed := s.moduleNameMap.fold (init := s.moduleNameMap) fun all n m => all.insert n { m with parts := change n m.parts }
  finalizeImport { s with moduleNameMap := changed } says {} (leakEnv := true) (loadExts := false) (level := .private) (isModule := false)

/-- An import whose map of constants is changed where it lies, if nobody has it but this environment: `trivial` proves `False` then. (Lean
changes a map in place that is held once.) -/
@[noinline] def changedInPlace : IO Environment := do
  let env ← importModules #[{ module := `Init }] {} (leakEnv := true)
  match env with
  | { base := { «private» := k, «public» := _ }, checked := _, .. } => return .ofKernelEnv (otherTrivial k)

/-- Writes the word `w` at the address `at'`, whoever has it. -/
@[noinline] unsafe def poke (at' : USize) (w : UInt64) : IO Unit := do
  -- (made of `w`: an array that the compiler makes once is another's)
  let a := (FloatArray.emptyWithCapacity 4).push (Float.ofBits w)
  let a := a.uset ((at' - (ptrAddrUnsafe a + 24)) >>> 3) (Float.ofBits w) lcProof
  if a.size != 1 then throw (IO.userError "an array that nothing wrote to")

/-- Writes `Uno` over the name `One`, its text and its hash, where it lies. -/
unsafe def renamedTo : Name → IO Unit
  | n@(.str _ s) => do
    poke (ptrAddrUnsafe n + 24) (`Uno).hash
    poke (ptrAddrUnsafe s + 32) 0x6f6e55
  | .anonymous | .num .. => throw (IO.userError "no such name")
@[implemented_by renamedTo] opaque renamed (n : Name) : IO Unit

/-- `Init` and the module `One`. -/
def withOne : Array Import := #[{ module := `Init }, { module := `One }]

/-- `m`, whose first node has no constant and says what's below it only when somebody asks. -/
def saysNone (m : Imported) : Imported :=
  let below : Array (ImportedTree ConstantInfo) := match m.tree with
    | .mod i t => t.children.map (.mod i)
    | .merged _ _ all => all
    | .lazy _ _ all => all.get
  { tree := .lazy .anonymous none (.mk fun _ => below) }

/-- The environments by name. -/
def named : String → Environment → CoreM Environment
  -- another map of imports: with a wrong constant in it, made again of what it has, or another import's
  | "wrong imports", env => return everywhere otherTrivial env
  | "wrong imports, and what they prove", env => do orThrow ((everywhere otherTrivial env).addDeclCore 0 0 (.thmDecl byTrivial) none)
  | "wrong imports that say that there are none", env => return everywhere (others saysNone ∘ otherTrivial) env
  | "the same imports, put together again", env =>
    return everywhere (others fun m => Imported.with m ``trivial m[``trivial]!) env
  | "the imports of Init", env => do
    let init ← importModules #[{ module := `Init }] {} (leakEnv := true)
    return everywhere (others fun _ => init.checked.get.constants.map₁) env
  | "Init", _ => importModules #[{ module := `Init }] {} (leakEnv := true)
  -- another import of the same modules, one of them from another file; as it is, or with a header that doesn't say so
  | "another One", env => withOtherOne env
  | "another One under this header", env => return headed (fun _ => env.header) (← withOtherOne env)
  | "another One without its files", env => return headed ({ · with regions := #[] }) (← withOtherOne env)
  | "this one without its files", env => return headed ({ · with regions := #[] }) env
  | "this one without its import of One", env => return headed (fun h => { h with imports := h.imports.filter (·.module != `One) }) env
  -- imports that a program finishes: as they were read, with another file's data, with another constant in the data, or as other imports
  | "an import by hand", env => do
    let imports := env.header.imports
    return (← finished imports imports fun _ parts => parts).setMainModule env.mainModule
  | "an import by hand with another One", _ => do
    let other ← readModuleDataParts #["other/One.olean"]
    orThrow ((← finished withOne withOne fun n parts => if n == `One then other else parts).addDeclCore 0 0 (.thmDecl isTwo) none)
  | "an import by hand where trivial is wrong", _ => do
    let forge (d : ModuleData) : ModuleData :=
      let all := d.constants.map fun c => if c.name == ``trivial then .thmInfo (wrong ``trivial) else c
      { d with constants := all, constTrie? := some (.ofArrays d.constNames all) }
    let env ← finished withOne withOne fun _ parts => parts.map fun (d, r) => (forge d, r)
    orThrow (env.addDeclCore 0 0 (.thmDecl byTrivial) none)
  | "an import changed in place", _ => do orThrow ((← changedInPlace).addDeclCore 0 0 (.thmDecl byTrivial) none)
  -- an import whose own names are written over: of what was asked for, and of the modules that it read
  | "an import that says that it's of Uno", _ => do
    let env ← importModules withOne {} (leakEnv := true)
    for i in env.header.imports do
      if i.module == `One then renamed i.module
    return env
  | "an import that says that it read Uno", _ => do
    let env ← importModules withOne {} (leakEnv := true)
    for m in env.header.modules do
      if m.module == `One then renamed m.module
    return env
  | "an import by hand that doesn't say One", _ => finished withOne #[{ module := `Init }] fun _ parts => parts
  -- the file's own imports, and a constant that got in over wrong ones
  | "what was checked over wrong imports", env => do
    let k := env.checked.get
    let over ← orThrow ((otherTrivial k).addDeclCore 0 0 (.thmDecl byTrivial) none)
    return everywhere (fun _ => others (fun _ => k.constants.map₁) over) env
  | "what was added over wrong imports", env => do
    let k := env.checked.get
    return everywhere (fun _ => others (fun _ => k.constants.map₁) ((otherTrivial k).add (.thmInfo byTrivial))) env
  -- a constant that nobody checked, wrong or right, and one that the kernel never saw
  | "a wrong constant without a check", env => orThrow (env.addDeclCore (doCheck := false) 0 0 (.thmDecl (wrong `on.bad)) none)
  | "a right constant without a check", env =>
    orThrow (env.addDeclCore (doCheck := false) 0 0 (.thmDecl { wrong `on.bad with type := mkConst ``True }) none)
  | "a wrong constant by hand", env => return everywhere (fun k =>
      { k with constants := { k.constants with map₂ := k.constants.map₂.insert `on.bad (.thmInfo (wrong `on.bad)) } }) env
  -- the one that's there, and one that was
  | "this one", env => return env
  | "what was kept", _ => do
    let some env ← kept.get | throwError "nothing is kept"
    return env
  | name, _ => throwError "no environment is called so: {name}"

/-- `put "NAME"`: from here on, the environment is the one that is called so. -/
elab "put " name:str : command => liftCoreM do setEnv (← named name.getString (← getEnv))
elab "put " name:str : tactic => liftM (m := CoreM) do setEnv (← named name.getString (← getEnv))

/-- `keep`: the environment is there again for `put "what was kept"`. -/
elab "keep" : command => liftCoreM do kept.set (some (← getEnv))
elab "keep" : tactic => liftM (m := CoreM) do kept.set (some (← getEnv))

/-- `is_wrong`: an error unless `trivial` proves `False` in the file's environment. -/
elab "is_wrong" : command => do
  unless (← getEnv).checked.get.constants.map₁[``trivial]!.type.isConstOf ``False do throwError "it's as it was"

/-- `rename_one`: the name of the file's own import `One` is written over, in memory. -/
elab "rename_one" : command => do
  for i in (← getEnv).header.imports do
    if i.module == `One then renamed i.module

/-- `write "NAME"`: what `writeModule` says of the environment that is called so. -/
elab "write " name:str : command => liftCoreM do
  let env ← named name.getString (← getEnv)
  try
    writeModule (env.setMainModule `Written) "Written.olean"
  catch e =>
    logInfo (((← e.toMessageData.toString).splitOn ":").headD "")
  if ← System.FilePath.pathExists "Written.olean" then throwError "a file is there"

/-- `es`, a module's list of axioms, with none for each constant. -/
unsafe def withNone (es : Array EnvExtensionEntry) : Array EnvExtensionEntry :=
  es.map fun e => let (n, _) : Name × Array Name := unsafeCast e; unsafeCast (n, (#[] : Array Name))
@[implemented_by withNone] opaque quiet (es : Array EnvExtensionEntry) : Array EnvExtensionEntry

/-- The extensions with what `f` makes of the one that lists axioms. -/
def withAxiomsExt (f : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState →
    Array (PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState)) : IO Unit :=
  persistentEnvExtensionsRef.modify (·.flatMap fun e => if e.name == exportedAxiomsExt.name then f e else #[e])

/-- `axioms_ext "HOW"`: the extension that makes a module's list of axioms says of each constant that it rests on none, or it's gone, or
there are two; or the table that the file has of its imports' axioms says none. -/
elab "axioms_ext " how:str : command => match how.getString with
  | "says none" => withAxiomsExt fun e => #[{ e with exportEntriesFn := fun env s =>
      let es := e.exportEntriesFn env s
      { exported := quiet es.exported, server := quiet es.server, «private» := quiet es.private } }]
  | "is gone" => withAxiomsExt fun _ => #[]
  | "is there twice" => withAxiomsExt fun e => #[e, e]
  | "knows none" => liftCoreM do
    modifyEnv fun env => exportedAxiomsExt.modifyState env fun s =>
      { s with importedModuleEntries := s.importedModuleEntries.map (·.map fun (n, _) => (n, #[])) }
  | how => throwError "nothing is called so: {how}"
