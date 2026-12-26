import Lean
import Std
import Lake

/-!
What the core library this `lean` imports holds, for `cargo xtask oracle library` (spec 040 FR97). It
writes a line for:
- each constant of `Init`, `Std`, `Lean` and `Lake`: its module, its kind, a hash of its statement and
  one of its definition (not a theorem's proof);
- each module's imports;
- each extension that stores entries in a module: how many;
- each compiled function: its parameters by name, with their types and borrow marks, and its result;
- each constant that a module says the axioms of (what `#print axioms` goes by): those axioms.

The constants, imports and entries are written again as `public`: what a file that starts with `module`
sees of the library. There a definition whose body is not exposed is an axiom, and a private one is absent.

A line is a name, a tab and what the library says of it.

The hashes are of the whole terms: binder names and annotations and metadata, which `Expr.hash`
ignores and `#check` shows, count.
-/

open Lean

def mix (hs : List UInt64) : UInt64 := hs.foldl mixHash 7

def hashDataValue : DataValue → UInt64
  | .ofString s => mix [1, hash s]
  | .ofBool b => mix [2, hash b]
  | .ofName n => mix [3, hash n]
  | .ofNat n => mix [4, hash n]
  | .ofInt i => mix [5, hash i]
  | .ofSyntax s => mix [6, hash (toString s)]

abbrev M := StateM (Std.HashMap USize UInt64)

/-- `e`'s hash; each subterm once, by address (`e` keeps them alive). -/
unsafe def hashExprImpl (e : Expr) : M UInt64 := do
  let p := ptrAddrUnsafe e
  if let some h := (← get)[p]? then return h
  let h ← match e with
    | .bvar i => return mix [1, hash i]
    | .fvar _ | .mvar _ => return 2
    | .sort u => return mix [3, hash u]
    | .const n us => return mix [4, hash n, hash us]
    | .lit v => return mix [5, hash v]
    | .app f a => return mix [6, ← hashExprImpl f, ← hashExprImpl a]
    | .lam n t b bi => pure <| mix [7, hash n, ← hashExprImpl t, ← hashExprImpl b, hash bi]
    | .forallE n t b bi => pure <| mix [8, hash n, ← hashExprImpl t, ← hashExprImpl b, hash bi]
    | .letE n t v b nondep =>
      pure <| mix [9, hash n, ← hashExprImpl t, ← hashExprImpl v, ← hashExprImpl b, hash nondep]
    | .mdata d b =>
      let d := d.entries.foldl (fun h (k, v) => mix [h, hash k, hashDataValue v]) 11
      pure <| mix [10, d, ← hashExprImpl b]
    | .proj s i b => pure <| mix [12, hash s, hash i, ← hashExprImpl b]
  modify (·.insert p h)
  return h

@[implemented_by hashExprImpl]
opaque hashExpr (e : Expr) : M UInt64

def term (e : Expr) : UInt64 := (hashExpr e).run' {}

def hints : ReducibilityHints → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular n => toString n

/-- What a constant is besides its name, universe parameters and type. -/
def rest : ConstantInfo → String
  | .axiomInfo v => s!"axiom unsafe={v.isUnsafe}"
  | .defnInfo v => s!"def {term v.value} hints={hints v.hints} safety={repr v.safety} all={v.all}"
  | .thmInfo v => s!"theorem all={v.all}"
  | .opaqueInfo v => s!"opaque {term v.value} unsafe={v.isUnsafe} all={v.all}"
  | .quotInfo v => s!"quot {match v.kind with | .type => 0 | .ctor => 1 | .lift => 2 | .ind => 3}"
  | .inductInfo v => s!"inductive params={v.numParams} indices={v.numIndices} ctors={v.ctors} nested={v.numNested} rec={v.isRec} unsafe={v.isUnsafe} reflexive={v.isReflexive} all={v.all}"
  | .ctorInfo v => s!"constructor of={v.induct} index={v.cidx} params={v.numParams} fields={v.numFields} unsafe={v.isUnsafe}"
  | .recInfo v => s!"recursor params={v.numParams} indices={v.numIndices} motives={v.numMotives} minors={v.numMinors} rules={v.rules.map fun r => (r.ctor, r.nfields, term r.rhs)} k={v.k} unsafe={v.isUnsafe} all={v.all}"

def line (s : String) : String := (s.replace "\n" "\\n")

/-- The compiled functions of module `i`. -/
def functions (env : Environment) (i : Nat) (module : Name) : String := Id.run do
  let mut text := ""
  for s in Compiler.LCNF.impureSigExt.getModuleEntries env i do
    let params := s.params.toList.map fun p =>
      s!"{if p.borrow then "@& " else ""}{p.binderName} : {p.type}"
    text := text ++ line s!"function {s.name}\t{module} ({", ".intercalate params}) : {s.type}" ++ "\n"
  return text

/-- A line of `kind` for each constant of `env`, a few thousand a task. -/
def constants (env : Environment) (kind : String) : Array (Task String) :=
  let modules := env.header.moduleNames
  let constants := env.constants.map₁.toArray
  let size := 4000
  Array.range ((constants.size + size - 1) / size) |>.map fun k =>
    Task.spawn fun _ => Id.run do
      let mut text := ""
      for (n, c) in constants.extract (k * size) ((k + 1) * size) do
        let some i := env.getModuleIdxFor? n | continue
        text := text ++ line s!"{kind} {n}\t{modules[i]!} {c.levelParams} {term c.type} {rest c}" ++ "\n"
      return text

/-- Each module's imports, and how many entries each extension stores in it. -/
def modules (env : Environment) (kind : String) : String := Id.run do
  let mut text := ""
  for m in env.header.moduleNames, d in env.header.moduleData do
    text := text ++ line s!"{kind}imports {m}\t{d.imports.map fun i => s!"{i.module} all={i.importAll} exported={i.isExported} meta={i.isMeta}"} module={d.isModule}" ++ "\n"
    for (ext, es) in d.entries do
      if es.size > 0 then text := text ++ line s!"{kind}entries {m} {ext}\t{es.size}" ++ "\n"
  return text

/-- What each module says of the axioms that its constants rest on. -/
unsafe def axiomsOf (env : Environment) : Array (Task String) :=
  env.header.moduleNames.mapIdx fun i m => Task.spawn fun _ => Id.run do
    let some d := env.header.moduleData[i]? | return ""
    let mut text := ""
    for (ext, es) in d.entries do
      if ext.toString.endsWith "exportedAxiomsExt" then
        for (n, axs) in (unsafeCast es : Array (Name × Array Name)) do
          text := text ++ line s!"axioms {m} {n}\t{axs}" ++ "\n"
    return text

/-- `Lake`'s modules that an import of `Lake` doesn't bring. -/
def more : Array Import := #[`Lake.CLI, `Lake.Load, `Lake.CLI.Main]

/-- The modules in `dir`, whose names begin with `n`, that have a file of their own, and that file. (Stock Lean's do, and slean's lie in one.) -/
partial def modulesIn (dir : System.FilePath) (n : Name) : IO (Array (Name × System.FilePath)) := do
  let mut all := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then all := all ++ (← modulesIn e.path (.str n e.fileName))
    else if e.path.extension == some "olean" then all := all ++ (e.path.fileStem.map ((.str n ·, e.path))).toArray
  return all

unsafe def main (args : List String) : IO Unit := do
  let out :: roots := args | throw <| IO.userError "usage: lean --run library.lean <output file> <root modules>"
  let roots := roots.toArray.map String.toName
  let imports : Array Import := #[`Lean, `Std, `Lake]
  let env ← importModules imports {} (loadExts := false)
  let publicEnv ← importModules imports {} (loadExts := false) (level := .exported)
  -- (whole, and at once: two constants of one name in two of these modules would be an error of this import. A module that it doesn't bring
  -- has none.)
  let whole ← importModules (roots.map ({ module := · }) ++ more) {} (loadExts := false)
  for (m, file) in ← modulesIn ((← getBuildDir) / "lib" / "lean") .anonymous do
    if roots.contains m.getRoot && (whole.getModuleIdx? m).isNone then
      let (data, _) ← readModuleData file
      unless data.constNames.isEmpty do
        throw <| IO.userError s!"nothing here imports {m}, so nobody knows whether it has another constant of some name"
  let functions := env.header.moduleNames.mapIdx fun i m => Task.spawn fun _ => functions env i m
  let tasks := constants env "constant" ++ constants publicEnv "public constant" ++ functions ++ axiomsOf whole
  IO.FS.withFile out .write fun h => do
    for t in tasks do h.putStr t.get
    h.putStr (modules env "")
    h.putStr (modules publicEnv "public ")
