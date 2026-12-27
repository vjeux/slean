import Lean
import Std

/-!
Calls the functions of Lean's library on edge values, for `cargo xtask oracle ports` (spec 040 FR126): each that slean has in Rust, beside the
code that Lean compiled its definition to. A file that imports this one and the functions' modules runs `Calls.run`, which does what the
environment variable `CALLS` says (its words apart by tabs):

- `list INIT,STD`: the definitions below those modules whose results are plain data, a name a line; and of the others `# <number> <why>` for each
  reason that they aren't called, and `- <name> <why>` for each of them. Of Lake's none whose code can change a file or start a program.
- `run NAMES TYPE CALLS SEED FIRST FROM SKIP`: the calls of each function in the file `NAMES`, its type parameters all `TYPE`, from the function
  `FIRST` and its call `FROM` on, but for the ones in the file `SKIP` (a function's index and a call a line). Before `TYPE` may stand `again` (only
  the functions that have such a parameter), `hand` (every call has values written by hand, small and of all lengths), `close` (the same with
  numbers that are neighbours, about 2^64) or, in place of it, `near BITS` (`Nat`, and every number is about `2 ^ BITS` or small). So two
  toolchains can be asked the same; `oracle calls` does that with an older form of this program (calls.lean), to whose calls its lists belong.
- `code …`: the same calls, each made twice: by the function that compiled code calls, and by the code that Lean compiled its definition to, under
  another name. Everything else that this code calls stays what it is, so where the two differ it's that one function. Of a call where they
  don't, only that is said. (Lake's own functions are the exception: Lean's code of one calls Lean's code of the others, and the Rust the Rust.)
- `whole …`: as `code`, and every answer is said.
- `alone …`: as `whole`, but Lean's code is asked in the function's place, too: which calls end the process by themselves.
- `crowd JOBS SECONDS MEGABYTES ENDS DIR` before one of the last four: `JOBS` programs do it, which share what the first of them has set up, and
  write to `DIR/out.0` and so on. A call may take `SECONDS`, a program `MEGABYTES` of its own; one that takes more, or that ends, is made again
  behind that call, and `DIR/ended` says so; a function in which `ENDS` of them ended is given up. (A forked program has no threads: a call that
  waits for a task gives no answer.)

It writes `= <index> <name>` for each function, `@ <calls> <name>` for how many calls one with parameters is to get, `! <index> <why>` for one it cannot call, and for each call `> <call> <arguments>` before it and
`< <call> <answer>` after it, so that the caller knows which call ended the process or never came back. In a run of `code` or `whole`,
`: <call> <answer>` before it is what Lean's code says, `+ <call>` is a call whose two answers are the same, `* <call> <arguments>` one that Lean's
code itself answers otherwise when it's asked again, with everything at another address, and `? <call> <what>` something that isn't shown of an
answer.

A call of `run` is made as compiled code makes it: the function a closure in two calls, then in two by a function that calls it by its name
(compiled at its first call, where slean is told to). Its arguments are objects, held by nobody else in even calls (so that it may change them in
place) and by the caller too in odd ones. They are the values where a machine number, an index or a decoder ends (`table`), and values built of
them, so that some cancel each other. Then come calls for `texts`, at every place in them, and the last ones have one size each: every number, text
and list in one is about that long (`sized`). Every condition on them is one that Lean decides, and holds. A type parameter is `TYPE`, or another
type where that one lacks an instance (`others`). A type class in place of a result is called by its methods, a function by what it gives for some
values, an iterator by its elements. What of an answer cannot be shown is named at its end, `⟪not shown: <what>; <what>⟫`: another value there
would look the same. Of what an action leaves behind these aren't shown, and aren't named each time: caches, how many names were made, and a
metavariable that was made and that neither the answer nor anything else shown has in it.
-/

open Lean Meta Elab

namespace Calls

/-- Any object, a small number included. -/
abbrev Any := Nat

@[noinline] def hide {α : Sort u} (a : α) : α := a

axiom proof (p : Prop) : p

set_option linter.unusedVariables false
-- (what reads `given` reads it when it's asked, not when the library is loaded)
set_option compiler.extract_closed false

/-- What the terms `parse` and `expr` stand for need: the environment, and the terms of `exprs` elaborated. -/
structure Given where
  env? : Option Environment := none
  /-- one without any module -/
  empty? : Option Environment := none
  exprs : Std.HashMap String Expr := {}
  /-- What an action begins with: the environment with the auxiliary definitions of the terms above, and the names of the next ones. -/
  start? : Option (Environment × DeclNameGenerator) := none
  /-- The syntax in `syntaxes`, by kind and by category. -/
  nodes : Std.HashMap Name (Array Syntax) := {}
  deriving Inhabited

initialize given : IO.Ref Given ← IO.mkRef {}

unsafe def parseNow (cat : Name) (s : String) : Syntax :=
  match unsafeIO given.get with
  | .ok { env? := some env, .. } => (Parser.runParserCategory env cat s).toOption.getD .missing
  | _ => .missing

unsafe def envNow (_ : Unit) : Environment := match unsafeIO given.get with
  | .ok { env? := some env, .. } => env
  | _ => unsafeCast ()

unsafe def emptyNow (_ : Unit) : Environment := match unsafeIO given.get with
  | .ok { empty? := some env, .. } => env
  | _ => unsafeCast ()

/-- An environment without any module. -/
@[implemented_by emptyNow, noinline] opaque emptyEnv (_ : Unit) : Environment

/-- How many of the actions that this program hands to a function have been done: a pure function does none. -/
initialize done : IO.Ref Nat ← IO.mkRef 0
def counted {α : Type} (a : α) : BaseIO α := do done.modify (· + 1); return a
def countedE {ε α : Type} (a : α) : EIO ε α := counted a

/-- A value of the structure `s`, whose constructor may be private: `given` for the fields that it names, the types' defaults for the others. -/
partial def madeBy (s : Name) (params : Array Expr) (values : List (Name × Expr)) : MetaM Expr := do
  let env ← getEnv
  let c := getStructureCtor env s
  let mut e := mkAppN (mkConst c.name (c.levelParams.map fun _ => .zero)) params
  for f in getStructureFields env s do
    let .forallE _ d _ _ ← whnf (← inferType e) | throwError "{s}: {f}"
    let v ← match values.lookup f with
      | some v => pure v
      | none =>
        -- (`{}`, or the type's default, or a structure of such)
        try mkAppOptM ``EmptyCollection.emptyCollection #[some d, none] catch _ =>
        try mkDefault d catch _ =>
          let d ← whnf d
          madeBy d.getAppFn.constName! d.getAppArgs []
    e := .app e v
  instantiateMVars e
elab "bare_env%" : term => madeBy ``Kernel.Environment #[] []
elab "lacked% " t:term:max v:term:max m:term:max : term => do
  let t ← Elab.Term.elabType t
  let v ← Elab.Term.elabTermEnsuringType v (← mkAppM ``IO #[t])
  let m ← Elab.Term.elabTerm m (some (mkConst ``EnvExtension.AsyncMode))
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  madeBy ``EnvExtension #[t] [(`idx, mkNatLit 100000), (`mkInitial, v), (`asyncMode, m)]

/-- An environment that has no state for any extension, and extensions that no environment has a state for: Lean says so and goes on with the
type's default. -/
def bareEnv (_ : Unit) : Environment := .ofKernelEnv bare_env%
/-- The field `f` of the structure `s`, as it's called there (a private one has another name), and its type. -/
def fieldType? (s f : Name) : MetaM (Option (Name × Expr)) := do
  let fs := getStructureFields (← getEnv) s
  let some i := fs.findIdx? (fun n => privateToUserName n == f) | return none
  forallTelescope (getStructureCtor (← getEnv) s).type fun xs _ => do
    if h : i < xs.size then return some (fs[i]!, ← inferType xs[i]) else return none
syntax madeField := ident " := " term
/-- `madeBy`, with the values written: a field that this version doesn't have, or has with another type, is left to its default. -/
elab "made_by% " s:ident "[" fs:madeField,* "]" : term => do
  let s ← resolveGlobalConstNoOverload s
  let mut vs := []
  for f in fs.getElems do
    let `(madeField| $n:ident := $v) := f | Elab.throwUnsupportedSyntax
    if let some (f, t) ← fieldType? s n.getId then
      let v? ← try some <$> Elab.Term.withoutErrToSorry (Elab.Term.withSynthesize (Elab.Term.elabTermEnsuringType v t)) catch _ => pure none
      if let some v := v? then vs := (f, ← instantiateMVars v) :: vs
  madeBy s #[] vs
/-- Environments whose parts say nothing true of one another: indexes of modules that aren't there and past the word, names without a constant. -/
def oddEnv (i : Nat) : Environment := .ofKernelEnv <| if i == 0 then
    made_by% Lean.Kernel.Environment [
      const2ModIdx := Std.HashMap.ofList [(`a, (18446744073709551615 : Nat)), (`b, (18446744073709551616 : Nat)), (`a.b, (18446744073709551617 : Nat)), (`x, (0 : Nat)), (`Nat.add, (1 : Nat)), (Name.anonymous, (7 : Nat))],
      header := made_by% Lean.EnvironmentHeader [mainModule := `M, isModule := true, moduleNames := #[`a, `b, `a],
        moduleName2Idx := Std.HashMap.ofList [(`a, (18446744073709551615 : Nat)), (`b, (18446744073709551616 : Nat)), (`x, (0 : Nat)), (`a.b, (1 : Nat))],
        moduleData := #[made_by% Lean.ModuleData [imports := #[{ module := `a }]], made_by% Lean.ModuleData [imports := #[{ module := `x }, { module := `b }]], made_by% Lean.ModuleData [imports := #[{ module := `b }]]]]]
  else
    made_by% Lean.Kernel.Environment [
      const2ModIdx := Std.HashMap.ofList [(`a, (0 : Nat)), (`b, (2 : Nat)), (`x, (9223372036854775808 : Nat)), (`Nat.add, (18446744073709551616 : Nat)), (`a.b, (1 : Nat))],
      header := made_by% Lean.EnvironmentHeader [mainModule := `a, moduleNames := #[`x], trustLevel := 1024, moduleName2Idx := Std.HashMap.ofList [(`x, (18446744073709551617 : Nat)), (`a, (9223372036854775807 : Nat))]],
      constants := (({} : ConstMap).insert `a (.axiomInfo { name := `b, levelParams := [`u, `u], type := .sort (.param `u), isUnsafe := true })).insert `x
        (.axiomInfo { name := `x, levelParams := [], type := .const `a [], isUnsafe := false })]
def lackedMain : EnvExtension Nat := lacked% Nat (countedE 77) .mainOnly
def lackedLocal : EnvExtension Nat := lacked% Nat (countedE 78) .local
def lackedSync : EnvExtension Nat := lacked% Nat (countedE 79) .sync

/-- Extensions of its own. -/
initialize numbers : EnvExtension Nat ← registerEnvExtension (counted 5)
initialize numbersLocal : EnvExtension Nat ← registerEnvExtension (counted 6) (asyncMode := .local)
initialize numbersSync : EnvExtension Nat ← registerEnvExtension (counted 18446744073709551616) (asyncMode := .sync)
initialize kept : PersistentEnvExtension Nat Nat Nat ← registerPersistentEnvExtension {
  mkInitial := counted 0, addImportedFn := fun a => pure a.size, addEntryFn := fun s n => s + n, exportEntriesFn := fun s => #[s] }
initialize simple : SimplePersistentEnvExtension Nat Nat ← registerSimplePersistentEnvExtension {
  addEntryFn := fun s n => s * 3 + n, addImportedFn := fun a => a.size }
initialize decls : MapDeclarationExtension Nat ← mkMapDeclarationExtension
def lackedKept : PersistentEnvExtension Nat Nat Nat :=
  { kept with toEnvExtension := lacked% (PersistentEnvExtensionState Nat Nat) (countedE { importedEntries := #[#[4]], state := 80 }) .local }

/-- What a macro asks, answered without an environment. -/
def methods : Macro.MethodsRef := Macro.mkMethods {
  expandMacro? := fun s => pure (if s.isOfKind `zz then some (.atom .none "zz") else none), getCurrNamespace := pure `N, hasDecl := fun n => pure (n == `Nat),
  resolveNamespace := fun n => pure [n], resolveGlobalName := fun n => pure [(n, [])] }

/-- A macro's context at a depth, with a limit; 0 is none since Lean 4.37. -/
def macroAt (depth limit : Nat) (scope : Nat := 3) : Macro.Context :=
  { methods, quotContext := `m, currMacroScope := scope, currRecDepth := depth, maxRecDepth := limit, ref := .missing }

/-- The library's environment. -/
@[implemented_by envNow, noinline] opaque env (_ : Unit) : Environment

/-! What no rule makes a value of, because it has functions, references or extensions in it. Where a version doesn't have one, its values are left
out (`handMade`). -/
initialize inScopes : ScopedEnvExtension Nat Nat Nat ← registerScopedEnvExtension {
  mkInitial := counted 0, ofOLeanEntry := fun _ a => pure a, toOLeanEntry := id, addEntry := fun s n => s * 3 + n }

unsafe def savedNow (_ : Unit) : Elab.Term.SavedState :=
  let act : CoreM Elab.Term.SavedState := ((Elab.Term.saveState : Elab.Term.TermElabM _).run' {}).run' {}
  match unsafeEIO (act.run' { fileName := "saved", fileMap := default } { env := env () }) with
  | .ok s => s
  | .error _ => unsafeCast ()
/-- The elaborator's state at the beginning of a file. -/
@[implemented_by savedNow, noinline] opaque saved (_ : Unit) : Elab.Term.SavedState

/-- The syntax `s` is. -/
@[implemented_by parseNow, noinline] opaque parse (cat : Name) (s : String) : Syntax

unsafe def exprNow (s : String) : Expr := match unsafeIO given.get with
  | .ok g => g.exprs.getD s default
  | _ => default

/-- The term `s` of `exprs`, elaborated among `variables`. -/
@[implemented_by exprNow, noinline] opaque expr (s : String) : Expr

unsafe def nodeNow (kind : Name) (i : Nat) : Syntax := match unsafeIO given.get with
  | .ok g => (g.nodes.getD kind #[])[i]?.getD .missing
  | _ => .missing

/-- The syntax number `i` of `kind`, or of a category. -/
@[implemented_by nodeNow, noinline] opaque node (kind : Name) (i : Nat) : Syntax

/-- The fields that types of later fields speak of, each at its place. -/
initialize fieldValues : IO.Ref (Array Any) ← IO.mkRef #[]

unsafe def fieldNow (α : Type) [Nonempty α] (place : Nat) : α := match unsafeIO fieldValues.get with
  | .ok vs => unsafeCast vs[place]!
  | _ => unsafeCast ()

/-- The field at `place`, in the types of those after it: the value it has in the one being shown. -/
@[implemented_by fieldNow, noinline] opaque field (α : Type) [Nonempty α] (place : Nat) : α

/-- The object `a` as it lies in memory (ports-helpers.c): what a function that is generic over a type hands on. -/
@[extern "calls_raw"] opaque raw {α : Type} (a : @& α) : String
/-- Whether `raw` has left something out of an object since this was last asked. -/
@[extern "calls_left_out"] opaque leftOut : BaseIO UInt8
elab "private_field% " e:term:max f:ident : term => do
  let e ← Elab.Term.elabTerm e none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let s := (← whnfR (← inferType e)).getAppFn.constName!
  let some n := (getStructureFields (← getEnv) s).find? (privateToUserName · == f.getId) | throwError "{s} has no field {f}"
  mkProjection e n

/-- `private_with% e f v`: `e` with `v` for its field `f`. -/
elab "private_with% " e:term:max f:ident v:term:max : term => do
  let e ← Elab.Term.elabTerm e none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let t ← whnfR (← inferType e)
  let env ← getEnv
  let args ← (getStructureFields env t.getAppFn.constName!).mapM fun n => do
    let old ← mkProjection e n
    if privateToUserName n == f.getId then Elab.Term.elabTermEnsuringType v (← inferType old) else pure old
  return mkAppN (mkAppN (.const (getStructureCtor env t.getAppFn.constName!).name t.getAppFn.constLevels!) t.getAppArgs) args

/-- `fields% e [a, b]`: these fields of `e` as objects, those that this version has. -/
elab "fields% " e:term:max "[" fs:ident,* "]" : term => do
  let e ← Elab.Term.elabTerm e none
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let known := getStructureFields (← getEnv) (← whnfR (← inferType e)).getAppFn.constName!
  let some' ← (fs.getElems.filterMap fun f => known.find? (privateToUserName · == f.getId)).mapM fun n => do
    mkAppM ``Prod.mk #[toExpr n, ← mkAppOptM ``unsafeCast #[none, mkConst ``Any, ← mkProjection e n]]
  mkListLit (← mkAppM ``Prod #[mkConst ``Name, mkConst ``Any]) some'.toList

/-- A call begins; what follows is of no use to anybody if it never ends. -/
@[extern "calls_at"] opaque atCall (n : @& Nat) : BaseIO Unit
/-- Whether the function has had its time. -/
@[extern "calls_enough"] opaque enough (byCode : Bool) : BaseIO Bool

/-- The states of extensions in `now` that aren't those in `before`, as they lie in memory; of one that keeps the modules' entries only what it
makes of them. -/
unsafe def statesIn (names : Std.HashMap Nat Name) (before now : Array Any) : String := Id.run do
  let mut out := ""
  for i in [0:now.size] do
    let s := now[i]!
    if i < before.size && ptrAddrUnsafe s == ptrAddrUnsafe before[i]! then continue
    let text (s : Any) := match names[i]? with
      | some _ => raw (unsafeCast s : PersistentEnvExtensionState Any Any).state
      | none => raw s
    -- (the same made anew is the same)
    if i < before.size && text s == text before[i]! then continue
    out := out ++ s!"; {(names[i]?.map toString).getD s!"#{i}"}: {text s}"
  return out

/-- How many of an environment's own states aren't the very ones of `old`. -/
unsafe def farFrom (e old : Environment) : Nat := Id.run do
  let now : Array Any := unsafeCast (private_field% (private_field% (private_field% e base) «private») extensions)
  let before : Array Any := unsafeCast (private_field% (private_field% (private_field% old base) «private») extensions)
  let mut n := before.size - now.size
  for i in [0:now.size] do unless i < before.size && ptrAddrUnsafe now[i]! == ptrAddrUnsafe before[i]! do n := n + 1
  return n

/-- Whether this program has threads: one that is one of many has none, and what a task would make isn't there. -/
initialize threads : IO.Ref Bool ← IO.mkRef false

/-- What `e` has otherwise than `old`. An environment keeps its extensions' states more than once: most write to the branch's own (`base`), and
only few to those of the kernel's environment (`checked`, which `toKernelEnv` gives). Each copy is read. -/
unsafe def statesOf (e old : Environment) : BaseIO String := do
  let mut names : Std.HashMap Nat Name := {}
  for x in ← persistentEnvExtensionsRef.get do names := names.insert (private_field% (x.toEnvExtension) idx) x.name
  let mut out := ""
  let base := private_field% e base
  let base' := private_field% old base
  let mut copies : List (String × Kernel.Environment × Kernel.Environment) := [
    ("its own", private_field% base' «private», private_field% base «private»), ("public", private_field% base' «public», private_field% base «public»)]
  let checked : Task Kernel.Environment := private_field% e checked
  -- (where there are threads it comes, and whether it's there already is the machine's doing)
  if ← threads.get then discard <| IO.wait checked
  if ← IO.hasFinished checked then copies := copies ++ [("checked", old.toKernelEnv, checked.get)] else out := " | the kernel isn't done"
  for (what, before, now) in copies do
    let mut text := statesIn names (unsafeCast (private_field% before extensions)) (unsafeCast (private_field% now extensions))
    if now.quotInit != before.quotInit then text := text ++ s!"; quotInit {now.quotInit}"
    unless ptrAddrUnsafe now.constants.map₂ == ptrAddrUnsafe before.constants.map₂ do
      let new := now.constants.map₂.toList.filter fun (n, _) => !before.constants.map₂.contains n
      let new := new.map fun (n, c) => s!"{n} ({c.name}) {c.levelParams} : {c.type}|{c.type.hash} := {c.value?.map fun (v : Expr) => s!"{v}|{v.hash}"} {c.isUnsafe} {c.isAxiom} {c.isTheorem}"
      text := text ++ s!"; constants: {new.toArray.qsort (· < ·)}"
    unless text.isEmpty do out := out ++ s!" | {what}{text}"
  let consts (e : Environment) := private_field% (private_field% e asyncConstsMap) «private»
  let n := (private_field% (consts e) size) - (private_field% (consts old) size)
  if n > 0 then
    out := out ++ s!" | declared: {((private_field% (consts e) revList).take n).map fun c => (private_field% c constInfo).name}"
  if e.isExporting != old.isExporting then out := out ++ s!" | exporting: {e.isExporting}"
  if e.header.mainModule != old.header.mainModule then out := out ++ s!" | of {e.header.mainModule}"
  if e.asyncPrefix? != old.asyncPrefix? then out := out ++ s!" | below {e.asyncPrefix?}"
  return out

/-- An environment as text: what it has otherwise than the one of this program's own that's nearest to it. -/
unsafe def envText (e : Environment) : BaseIO String := do
  let mut best := ("env", env ())
  let mut far := farFrom e best.2
  for k in [("emptyEnv", emptyEnv ()), ("bareEnv", bareEnv ()), ("oddEnv 0", oddEnv 0), ("oddEnv 1", oddEnv 1)] do
    let n := farFrom e k.2
    if n < far then best := k; far := n
  return s!"an environment: {best.1}{← statesOf e best.2}"

/-- From now on `raw` only says that `a` is there. -/
@[extern "calls_raw_skip"] opaque rawSkip {α : Type} (a : @& α) : String

/-- What of the answer being shown is not shown. -/
initialize unseen : IO.Ref (Array String) ← IO.mkRef #[]

def notShown (what : String) : BaseIO Unit :=
  unseen.modify fun a => if a.contains what then a else a.push what

/-- Why the answer being shown can't be shown. (Thrown among an action's own errors it would be taken for one of them, on both sides.) -/
initialize cannot : IO.Ref (Option String) ← IO.mkRef none

def notShowable {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m] [MonadError m] (why : String) : m α := do
  liftM (m := BaseIO) (cannot.modify fun w => w <|> some why)
  throwError why

/-- The variables and hypotheses the actions run among. -/
def variables : LocalContext := Id.run do
  let nat := mkConst ``Nat
  let mut l : LocalContext := {}
  for (n, t) in [(`x, nat), (`y, nat), (`h, mkApp3 (mkConst ``Eq [1]) nat (.fvar ⟨`x⟩) (.fvar ⟨`y⟩)), (`p, .sort 0), (`hp, .fvar ⟨`p⟩),
      (`f, .forallE `a nat nat .default), (`xs, .app (mkConst ``List [0]) nat)] do
    l := l.mkLocalDecl ⟨n⟩ n t
  return l.mkLetDecl ⟨`z⟩ `z nat (mkNatAdd (.fvar ⟨`x⟩) (mkNatLit 1))

/-- The goals the actions run with, beside `m`, a natural number not known yet. -/
def goals : List (Name × String) := [(`g, "y = x"), (`g2, "∀ n : Nat, n = x → x = n ∧ p"), (`g3, "x + 1 = y + 1 ∨ False"),
  (`g4, "f x = f y"), (`g5, "x ≤ x + y"), (`g6, "xs ++ [] = xs")]

/-- Terms among `variables`. -/
def exprs : List String := goals.map (·.2) ++ ["x + 1", "fun a : Nat => a + x", "∀ a : Nat, a = x → x = a", "x ≤ y ∧ p", "List.map f xs", "(1, x)",
  "(1, x).1", "@Nat.rec (fun _ => Nat) 0 (fun _ n => n + 1) (x + 1)", "@Nat.rec (fun _ => Nat) 0 (fun _ n => n + 1) 3", "if x = y then 1 else z",
  "h.symm", "@rfl Nat x", "f (f x)", "fun (α : Type) (a : α) => a", "Nat", "Prop", "Type 1", "List Nat", "Fin 3", "(2 : Fin 3)", "#[1, 2]",
  "\"a\" ++ \"b\"", "'a'", "x ^ 3 * 2 - y / 2 % 5", "¬ p ∨ False", "∃ a, a = x", "let w := x; w + 1", "match x with | 0 => 1 | n + 1 => n",
  "@Eq.rec Nat x (fun _ _ => Nat) 3 y h", "decide (x = 1)", "x == 1", "And.intro h hp", "fun n : Nat => Nat.succ_pos n", "(x : Int) - 3", "2 ^ 100 % 7",
  "BitVec.ofNat 8 x", "Nat.lt_irrefl 5", "z", "Sort 0 → Type", "fun q : Prop => q", "ST.Ref IO.RealWorld Nat"]

/-- A monad that keeps no law: a value, and which of its operations were asked for, in which order and inside which. What a port does with
another order, or with one `bind` less, shows here and in no monad that keeps the laws. -/
structure Log (α : Type) where
  asked : String
  value : Option α

namespace Log

/-- What a generic function hands on: whatever its type, the object itself. -/
private def val {α : Type} (a : α) : String :=
  let s := raw a
  if s.utf8ByteSize > 160 then s!"{s.take 100}…{s.utf8ByteSize} {hash s}" else s
private def short (s : String) : String := if s.utf8ByteSize > 3000 then s!"{s.take 60}…{s.utf8ByteSize} {hash s}" else s
private def op (n : String) (xs : List String) : String := short s!"{n}({",".intercalate xs})"

unsafe def ioNow {α : Type} [Nonempty α] (x : BaseIO α) : α := unsafeBaseIO x

/-- What an action that makes something gives. -/
@[implemented_by ioNow, noinline] opaque io {α : Type} [Nonempty α] (x : BaseIO α) : α

unsafe def runNow {ω α : Type} (x : ST ω α) : Option α := some (unsafeBaseIO (unsafeCast x))
@[implemented_by runNow, noinline] opaque ran {ω α : Type} (x : ST ω α) : Option α

unsafe def refNow {ω α : Type} [Nonempty α] (a : α) : ST.Ref ω α := match unsafeIO (IO.mkRef a) with
  | .ok r => unsafeCast r
  | .error _ => unsafeCast ()
/-- A reference of its own for each call. -/
@[implemented_by refNow, noinline] opaque ref {ω α : Type} [Nonempty α] (a : α) : ST.Ref ω α

unsafe def metaNow {α : Type} (x : MetaM α) : Option α :=
  let act : IO (Option α) := do
    let some env := (← given.get).env? | return none
    -- (counted from here: from 0 on, the limit is the process', and once it's reached every action after it fails)
    let initHeartbeats ← IO.getNumHeartbeats
    match ← ((withLCtx variables #[] x).run'.run' { fileName := "", fileMap := default, initHeartbeats } { env }).toBaseIO with
    | .ok a => return some a
    | .error _ => return none
  match unsafeIO act with
  | .ok a => a
  | .error _ => none
/-- What the elaborator's action gives, among `variables`; nothing where it throws. -/
@[implemented_by metaNow, noinline] opaque elaborated {α : Type} (x : MetaM α) : Option α

instance : Monad Log where
  pure a := ⟨s!"p[{val a}]", some a⟩
  bind x f := match x.value with
    | some a => let y := f a; ⟨op s!"b[{val a}]" [x.asked, y.asked], y.value⟩
    | none => ⟨op "b" [x.asked], none⟩
  map f x := ⟨op "m" [x.asked], x.value.map f⟩
  mapConst a x := ⟨op s!"c[{val a}]" [x.asked], x.value.map fun _ => a⟩
  seq f x := let y := x (); ⟨op "s" [f.asked, y.asked], do return (← f.value) (← y.value)⟩
  seqLeft x y := let y := y (); ⟨op "L" [x.asked, y.asked], do let a ← x.value; let _ ← y.value; return a⟩
  seqRight x y := let y := y (); ⟨op "R" [x.asked, y.asked], do let _ ← x.value; y.value⟩
instance : Alternative Log where
  failure := ⟨"f", none⟩
  orElse x y := match x.value with
    | some a => ⟨op "o" [x.asked], some a⟩
    | none => let y := y (); ⟨op "o" [x.asked, y.asked], y.value⟩
/-- Exceptions of a type; `e`: the one that a handler gets. -/
@[reducible] def excepts {ε : Type} (n : String) (e : ε) : MonadExceptOf ε Log where
  throw e := ⟨s!"{n}[{val e}]", none⟩
  tryCatch x h := match x.value with
    | some a => ⟨op "y" [x.asked], some a⟩
    | none => let y := h e; ⟨op "y" [x.asked, y.asked], y.value⟩
instance : MonadExceptOf Exception Log := excepts "te" default
instance : MonadExceptOf String Log := excepts "ts" "é"
instance : MonadExceptOf Nat Log := excepts "t" 5
instance : MonadStateOf Nat Log where
  get := ⟨"g", some 5⟩
  set s := ⟨s!"S[{val s}]", some ()⟩
  modifyGet f := let r := f 5; ⟨s!"M[{val r}]", some r.1⟩
instance : MonadReaderOf Nat Log := ⟨⟨"r", some 6⟩⟩
instance : MonadWithReaderOf Nat Log := ⟨fun _ x => ⟨op "w" [x.asked], x.value⟩⟩
instance : MonadFinally Log where
  tryFinally' x f := let y := f x.value; ⟨op "F" [x.asked, y.asked], do return (← x.value, ← y.value)⟩
instance : MonadLift BaseIO Log := ⟨fun x => ⟨"io", ran x⟩⟩
instance : MonadLift MetaM Log := ⟨fun x => ⟨"meta", elaborated x⟩⟩
instance : MonadLift CoreM Log := ⟨fun x => ⟨"core", elaborated x⟩⟩
/-- With the local context after it: a declaration made anew, even of the same parts, has a place there, and one given back has not. -/
instance : MonadLift Compiler.LCNF.CompilerM Log := ⟨fun x =>
  match elaborated ((do let a ← x; return (a, val (← get).lctx) : Compiler.LCNF.CompilerM _).run) with
  | some (a, s) => ⟨s!"lcnf[{s}]", some a⟩
  | none => ⟨"lcnf", none⟩⟩
instance : MonadLift Log Log := ⟨fun x => ⟨op "l" [x.asked], x.value⟩⟩
instance : MonadFunctor Log Log := ⟨fun f x => let y := f x; ⟨op "A" [y.asked], y.value⟩⟩
instance : MonadLift (ST Nat) Log := ⟨fun x => ⟨"l", ran x⟩⟩
instance : STWorld Nat Log := ⟨⟩
/-- An instance that asks for this is a function, made when it's asked for: a constant of a compiled library is made when that's loaded, before
there's an environment. -/
class Later where
  later : Unit
instance : Later := ⟨()⟩
instance [Later] : MonadEnv Log := ⟨⟨"env", some (Calls.env ())⟩, fun _ => ⟨"Env", some ()⟩⟩
instance : MonadOptions Log := by first | exact ⟨⟨"opts", some {}⟩⟩ | exact ⟨⟨"opts", some {}⟩, ⟨"all", some {}⟩⟩
instance : MonadQuotation Log where
  getRef := ⟨"ref", some .missing⟩
  withRef _ x := ⟨op "Ref" [x.asked], x.value⟩
  getCurrMacroScope := ⟨"scope", some 7⟩
  getContext := ⟨"ctx", some `M⟩
  withFreshMacroScope x := ⟨op "Scope" [x.asked], x.value⟩
instance : AddMessageContext Log := ⟨fun m => ⟨"amc", some m⟩⟩
instance : MonadMCtx Log := ⟨⟨"mctx", some {}⟩, fun _ => ⟨"Mctx", some ()⟩⟩
instance : MonadLCtx Log := ⟨⟨"lctx", some Calls.variables⟩⟩
instance : MonadResolveName Log := ⟨⟨"ns", some `Nat⟩, ⟨"open", some [.simple `List []]⟩⟩
instance : MonadNameGenerator Log := ⟨⟨"ngen", some {}⟩, fun _ => ⟨"Ngen", some ()⟩⟩
instance : MonadInfoTree Log := ⟨⟨"info", some {}⟩, fun _ => ⟨"Info", some ()⟩⟩
instance : MonadRecDepth Log := ⟨fun _ x => ⟨op "D" [x.asked], x.value⟩, ⟨"d", some 3⟩, ⟨"dmax", some 512⟩⟩
instance : MonadTrace Log := ⟨fun _ => ⟨"Tr", some ()⟩, ⟨"tr", some {}⟩, ⟨"itr", some {}⟩⟩
instance : MonadLog Log where
  getFileMap := ⟨"fmap", some default⟩
  getRef := ⟨"lref", some .missing⟩
  getFileName := ⟨"file", some "f"⟩
  hasErrors := ⟨"errs", some false⟩
  logMessage _ := ⟨"log", some ()⟩

/-- An instance of a class that not every version has, or not with these fields. -/
elab "where_there " c:command : command => do
  let s ← get
  Elab.Command.elabCommand c
  if (← get).messages.hasErrors then set s

-- the elaborator's and the compiler's own classes
where_there instance [Later] : MonadReaderOf SubExpr Log := ⟨⟨"sub", some ⟨Calls.expr "f x", (5 : Nat)⟩⟩⟩
where_there instance : MonadWithReaderOf SubExpr Log := ⟨fun f x => ⟨op s!"sub{repr (f ⟨Calls.expr "f x", (5 : Nat)⟩).pos}" [x.asked], x.value⟩⟩
where_there instance : MonadStateOf PrettyPrinter.Delaborator.SubExpr.HoleIterator Log where
  get := ⟨"holes", some {}⟩
  set s := ⟨s!"Holes{s.curr},{s.top}", some ()⟩
  modifyGet f := let (a, s) := f {}; ⟨s!"HOLES{s.curr},{s.top}", some a⟩
/-- `(1 (2))` -/
def tree : Syntax.Traverser := .fromSyntax (mkNullNode #[Syntax.mkNumLit "1", mkNullNode #[Syntax.mkNumLit "2"]])
where_there instance : Syntax.MonadTraverser Log := ⟨{
  get := ⟨"tree", some tree⟩
  set := fun t => ⟨s!"Tree{t.cur.getKind}{t.idxs}", some ()⟩
  modifyGet := fun f => let (a, t) := f tree; ⟨s!"TREE{t.cur.getKind}{t.idxs}", some a⟩ }⟩
where_there instance : MonadLift Elab.TermElabM Log := ⟨fun x => ⟨"term", elaborated x.run'⟩⟩
where_there deriving instance TypeName for Nat
where_there instance : Std.Format.MonadPrettyFormat Log where
  pushOutput s := ⟨s!"out{s.quote}", some ()⟩
  pushNewline n := ⟨s!"nl{n}", some ()⟩
  currColumn := ⟨"col", some 3⟩
  startTag n := ⟨s!"tag{n}", some ()⟩
  endTags n := ⟨s!"end{n}", some ()⟩
where_there instance : MonadCache Nat Nat Log := ⟨fun n => ⟨s!"find{n}", some (if n % 2 == 0 then some (n + 1) else none)⟩, fun a b => ⟨s!"cache{a},{b}", some ()⟩⟩
where_there instance [BEq Nat] [Hashable Nat] : MonadHashMapCacheAdapter Nat Nat Log :=
  ⟨⟨"map", some (Std.HashMap.ofList [(2, 3)])⟩, fun f => ⟨s!"Map{(f (Std.HashMap.ofList [(2, 3)])).size}", some ()⟩⟩
where_there instance : Elab.MonadParentDecl Log := ⟨⟨"parent", some (some `p)⟩⟩
where_there instance : Elab.MonadAutoImplicits Log := ⟨⟨"auto", some #[]⟩⟩
where_there instance : Compiler.LCNF.MonadScope Log := ⟨⟨"scope", some {}⟩, fun f x => ⟨op s!"Scope{(f {}).toList.length}" [x.asked], x.value⟩⟩
where_there instance : Compiler.LCNF.MonadCodeBind Log := ⟨fun _ f => let y := f ⟨`r⟩; ⟨op "code" [y.asked], y.value⟩⟩
where_there instance : MonadLift Compiler.LCNF.ScopeM Log := ⟨fun x =>
  match elaborated ((do let a ← x.run' {}; return (a, val (← get).lctx) : Compiler.LCNF.CompilerM _).run) with
  | some (a, s) => ⟨s!"scopeM[{s}]", some a⟩
  | none => ⟨"scopeM", none⟩⟩
where_there instance : Server.MonadCancellable Log := ⟨⟨"cancel", some ()⟩⟩
where_there instance : Meta.Sym.Internal.MonadShareCommon Log := ⟨fun e => ⟨"share1", some e⟩, fun _ => ⟨"shared", some ()⟩, ⟨"debug", some false⟩⟩
where_there instance : MonadWithReaderOf Meta.Sym.Context Log := ⟨fun _ x => ⟨op "sym" [x.asked], x.value⟩⟩
where_there instance : Meta.Grind.AC.MonadGetStruct Log := ⟨⟨"struct", some default⟩⟩
where_there instance : Meta.Grind.Arith.Linear.MonadGetStruct Log := ⟨⟨"struct", some default⟩⟩
where_there instance : Meta.Sym.Arith.MonadCanon Log := ⟨fun e => ⟨"canon", some e⟩, fun e => ⟨"synth", some (if e.isApp then some e else none)⟩⟩
where_there instance : Meta.Sym.Arith.MonadRing Log := ⟨⟨"ring", some default⟩, fun f => ⟨s!"Ring{(f default).id}", some ()⟩⟩
where_there instance : Meta.Sym.Arith.MonadCommRing Log := ⟨⟨"commring", some default⟩, fun f => ⟨s!"Commring{(f default).id}", some ()⟩⟩
where_there instance : Meta.Sym.Arith.MonadSemiring Log := ⟨⟨"semiring", some default⟩, fun f => ⟨s!"Semiring{(f default).id}", some ()⟩⟩
where_there instance : Meta.Sym.Arith.MonadCommSemiring Log := ⟨⟨"commsemiring", some default⟩, fun f => ⟨s!"Commsemiring{(f default).id}", some ()⟩⟩
where_there instance : Meta.Grind.Arith.CommRing.MonadRing Log := ⟨⟨"ring", some default⟩, fun f => ⟨s!"Ring{(f default).id}", some ()⟩⟩
where_there instance : Meta.Grind.Arith.CommRing.MonadCommRing Log := ⟨⟨"commring", some default⟩, fun f => ⟨s!"Commring{(f default).id}", some ()⟩⟩
where_there instance : Meta.Grind.Arith.CommRing.MonadSemiring Log := ⟨⟨"semiring", some default⟩, fun f => ⟨s!"Semiring{(f default).id}", some ()⟩⟩
where_there instance : Meta.Grind.Arith.CommRing.MonadCommSemiring Log := ⟨⟨"commsemiring", some default⟩, fun f => ⟨s!"Commsemiring{(f default).id}", some ()⟩⟩

-- the classes that hand an action back and forth, keep a state to go back to, or attach what an action can give
where_there instance : MonadControl MetaM Log where
  stM α := Log α
  liftWith f := ⟨"with", elaborated (f fun x => pure x)⟩
  restoreM x := match elaborated x with | some y => ⟨op "back" [y.asked], y.value⟩ | none => ⟨"back", none⟩
where_there instance : MonadControl CoreM Log where
  stM α := Log α
  liftWith f := ⟨"cwith", elaborated (f fun x => pure x)⟩
  restoreM x := match elaborated (α := Log _) x with | some y => ⟨op "cback" [y.asked], y.value⟩ | none => ⟨"cback", none⟩
where_there instance : MonadControl Elab.TermElabM Log where
  stM α := Log α
  liftWith f := ⟨"twith", elaborated (f fun x => pure x).run'⟩
  restoreM x := match elaborated x.run' with | some y => ⟨op "tback" [y.asked], y.value⟩ | none => ⟨"tback", none⟩
where_there instance : MonadFunctor Elab.TermElabM Log :=
  ⟨fun f x => match elaborated (f (pure x : Elab.TermElabM (Log _))).run' with | some y => ⟨op "tmap" [y.asked], y.value⟩ | none => ⟨op "tmap" [], none⟩⟩
where_there instance : MonadFunctor MetaM Log :=
  ⟨fun f x => match elaborated (f (pure x : MetaM (Log _))) with | some y => ⟨op "mmap" [y.asked], y.value⟩ | none => ⟨op "mmap" [], none⟩⟩
where_there instance : MonadFunctor CoreM Log :=
  ⟨fun f x => match elaborated (α := Log _) (f (pure x : CoreM (Log _))) with | some y => ⟨op "cmap" [y.asked], y.value⟩ | none => ⟨op "cmap" [], none⟩⟩
where_there instance : MonadBacktrack Nat Log := ⟨⟨"save", some 4⟩, fun s => ⟨s!"restore{s}", some ()⟩⟩
where_there instance : MonadAlwaysExcept Exception Log := ⟨inferInstance⟩
where_there instance : MonadWithOptions Log := ⟨fun f x => ⟨op s!"wopts{val (f {})}" [x.asked], x.value⟩⟩
where_there instance : MonadAttach Log where
  CanReturn x a := x.value = some a
  attach x := match x with
    | ⟨asked, some a⟩ => ⟨op "attach" [asked], some ⟨a, rfl⟩⟩
    | ⟨asked, none⟩ => ⟨op "attach" [asked], none⟩
where_there instance : Meta.Sym.Arith.MonadGetVar Log := ⟨fun v => ⟨s!"getvar{(v : Nat)}", some (Calls.expr "x")⟩⟩
where_there instance : Meta.Sym.Arith.MonadMkVar Log := ⟨fun e => ⟨s!"mkvar{e.hash}", some (3 : Nat)⟩⟩
/-- As many fields as any context has, each a text: only for a function that looks at one. -/
structure Fields where (a b c d e f g h i j k l : String)
unsafe def contextNow {α : Type} : Option α := some (unsafeCast (Fields.mk "a" "b" "c" "d" "e" "f" "g" "h" "i" "j" "k" "l"))
@[implemented_by contextNow, noinline] opaque context? {α : Type} : Option α
where_there instance : MonadReaderOf Server.RequestContext Log := ⟨⟨"request", context?⟩⟩
where_there instance : Nonempty Server.RequestCancellationToken := ⟨Classical.choice (by constructor; constructor <;> exact Classical.ofNonempty)⟩
unsafe def newToken (set : Bool) (_ : Unit) : Server.RequestCancellationToken :=
  let act : IO Server.RequestCancellationToken := do
    let t ← Server.RequestCancellationToken.new
    if set then t.cancelByCancelRequest
    return t
  match unsafeIO act with
  | .ok t => t
  | .error _ => unsafeCast ()
where_there @[implemented_by newToken, noinline] opaque token (set : Bool) (_ : Unit) : Server.RequestCancellationToken

-- functions over a monad above `SymM` or `GrindM`: their actions run by themselves
def inSym {α : Type} (x : Meta.Sym.SymM α) : Option α := elaborated (Meta.Sym.SymM.run x)
where_there instance : MonadLift Meta.Sym.SymM Log := ⟨fun x => ⟨"sym", inSym x⟩⟩
def inGrind {α : Type} (x : Meta.Grind.GrindM α) : Option α := elaborated do Meta.Grind.GrindM.run x (← Meta.Grind.mkDefaultParams {})
where_there instance : MonadLift Meta.Grind.GrindM Log := ⟨fun x => ⟨"grind", inGrind x⟩⟩
where_there instance : MonadLift Meta.Grind.GoalM Log :=
  ⟨fun x => ⟨"goal", elaborated do Meta.Grind.GrindM.runAtGoal ⟨`g⟩ (← Meta.Grind.mkDefaultParams {}) fun goal => return (← x.run goal).1⟩⟩
where_there instance : MonadControl Meta.Grind.GrindM Log where
  stM α := Log α
  liftWith f := ⟨"withGrind", inGrind (f fun x => pure x)⟩
  restoreM x := match inGrind x with | some y => ⟨op "back" [y.asked], y.value⟩ | none => ⟨"back", none⟩
where_there instance : MonadControl Meta.Sym.SymM Log where
  stM α := Log α
  liftWith f := ⟨"withSym", inSym (f fun x => pure x)⟩
  restoreM x := match inSym x with | some y => ⟨op "back" [y.asked], y.value⟩ | none => ⟨"back", none⟩
where_there instance : MonadFunctor Compiler.LCNF.Simp.DiscrM Log :=
  ⟨fun f x => match elaborated ((f (pure x)).run {} |>.run) with | some y => ⟨op "discr" [y.asked], y.value⟩ | none => ⟨"discr", none⟩⟩
where_there instance : MonadLift Meta.Tactic.BVDecide.Normalize.PreProcessM Log :=
  ⟨fun x => ⟨"pre", inGrind (Meta.Tactic.BVDecide.Normalize.PreProcessM.run' default default x)⟩⟩
where_there instance : Meta.Grind.Arith.CommRing.MonadRingState Log := ⟨⟨"ringState", some {}⟩, fun f => ⟨s!"RingState{(f {}).vars.size}", some ()⟩⟩
where_there instance : Meta.Grind.Arith.CommRing.MonadCommRingState Log := ⟨⟨"commRingState", some {}⟩, fun f => ⟨s!"CommRingState{(f {}).nextId}", some ()⟩⟩
where_there instance : Meta.Grind.Arith.CommRing.MonadSemiringState Log := ⟨⟨"semiringState", some {}⟩, fun f => ⟨s!"SemiringState{(f {}).vars.size}", some ()⟩⟩
where_there instance : Meta.MonadSimp Log := ⟨fun xs x => ⟨op s!"lemmas{xs.size}" [x.asked], x.value⟩, fun e => ⟨"dsimp", some e⟩, fun _ => ⟨"simp", some .rfl⟩⟩
where_there instance : MonadShareCommon Log := ⟨fun x => ⟨"share", some x⟩⟩

end Log

/-- What simprocs act on: operations on literals of each type of numbers, and on other literals. -/
def operations : List String := Id.run do
  let numbers := [("Nat", "7", "300"), ("Int", "7", "-3"), ("Fin 5", "3", "4"), ("Rat", "7", "-3")]
    ++ ["UInt8", "UInt16", "UInt32", "UInt64", "USize"].map ((·, "200", "100")) ++ ["Int8", "Int16", "Int32", "Int64", "ISize"].map ((·, "100", "-28"))
  let mut out := []
  for (t, a, b) in numbers ++ [("BitVec 8", "200#8", "100#8")] do
    for op in ["+", "-", "*", "/", "%", "<", "≤", "=", "≠", "==", "!=", ">", "≥", "&&&", "|||", "^^^", "<<<", ">>>", "∣"] do
      out := out ++ [s!"({a} : {t}) {op} ({b} : {t})"]
    out := out ++ [s!"({a} : {t}) / 0", s!"({a} : {t}) % 0", s!"({b} : {t}) = {b}", s!"-({b} : {t})", s!"~~~({a} : {t})", s!"({b} : {t}) ^ 3", s!"({b} : {t}).toNat",
      s!"({b} : {t}).toInt", s!"(({b} : {t}) : Int)", s!"decide (({a} : {t}) < {b})", s!"max ({a} : {t}) {b}", s!"min ({a} : {t}) {b}", s!"({a} : {t}) <<< 3", s!"({a} : {t}) >>> 2",
      s!"Nat.gcd ({a} : {t}) {b}", s!"({a} : {t}) + x", s!"x + ({a} : {t})", s!"({a} : {t}).toFin", s!"({a} : {t}).toBitVec", s!"({a} : {t}).toUInt8", s!"({a} : {t}).natAbs",
      s!"({b} : {t}).neg", s!"({b} : {t}).succ", s!"({b} : {t}).pred", s!"({b} : {t}).toNat?", s!"({b} : {t}).ofNat 5", s!"({a} : {t}).tdiv {b}", s!"({a} : {t}).fmod {b}", s!"({a} : {t}).bmod 7"]
  return out ++ ["x + 2 + 3", "x + 5 = 7", "x + 7 = 5", "x + 2 ≤ 3 + x", "x + 5 - 2", "x + 2 - 5", "2 + x = y + 5", "Nat.succ x", "Nat.succ x = Nat.succ y", "Nat.succ (x + 2)", "x < x + 1",
    "(200#8).setWidth 4", "(200#8).zeroExtend 16", "(200#8).signExtend 16", "(200#8).extractLsb 5 2", "(200#8).extractLsb' 2 3", "(200#8) ++ (5#3)", "(200#8).getLsbD 3", "(200#8).getMsbD 3",
    "(200#8)[3]", "(200#8).rotateLeft 3", "(200#8).rotateRight 11", "(200#8).slt 5#8", "(200#8).sle 5#8", "(200#8).ult 5#8", "(200#8).ule 5#8", "(200#8).udiv 7#8", "(200#8).umod 7#8", "(200#8).sdiv 7#8",
    "(200#8).srem 7#8", "(200#8).smod 7#8", "(200#8).smtUDiv 0#8", "(200#8).smtSDiv 0#8", "(200#8).sshiftRight 3", "(200#8).shiftLeft 3", "(200#8).ushiftRight 3", "(200#8).replicate 2", "BitVec.allOnes 8",
    "BitVec.ofInt 8 (-3)", "BitVec.ofFin (3 : Fin 256)", "(200#8).cpop", "(200#8).clz", "(200#8).toInt",
    "\"a\" ++ \"b\"", "\"ab\" = \"ab\"", "\"ab\" < \"b\"", "\"ab\" == \"b\"", "\"ab\" != \"b\"", "\"ab\" ≤ \"b\"", "\"ab\".toList", "String.ofList ['a', 'b']", "\"ab\".push 'c'", "String.singleton 'c'", "\"ab\".length",
    "'a'.toNat", "'a' = 'b'", "'a' < 'b'", "'a' == 'b'", "'a'.val", "'a'.toUpper", "'a'.isDigit", "Char.ofNat 97", "Char.ofNatAux 97 (by decide)", "'a'.toString", "toString 'a'", "'a' ≤ 'b'", "'a' ≠ 'b'",
    "[1, 2, 3][1]", "[1, 2, 3][5]?", "[1, 2, 3][5]!", "#[1, 2, 3][1]", "#[1, 2, 3][5]?", "#[1, 2, 3][5]!", "#[1, 2, 3].size", "#[1, 2].push 3", "[1, 2, 3].length", "List.replicate 3 x", "List.range 3", "#[1, 2, 3].getD 5 0",
    "if 1 = 1 then x else y", "if h : 1 = 2 then x else y", "if x = x then 1 else 2", "true && false", "!true", "true = false", "(true : Prop)", "decide True", "(True ∧ p)", "(p ↔ p)", "(p → p)", "x = x", "HEq x x", "¬ True", "True → p",
    "∃ a, a = 3 ∧ p", "∃ a, a + 1 = 5", "∃ a b, a = b ∧ b = 3", "∀ a, a = 3 → p", "fun a => a + (2 + 3)", "Option.some 3 = none", "(1, 2) = (1, 3)", "(1, 2).2", "Sum.inl 3 = (Sum.inr 4 : Nat ⊕ Nat)",
    "Nat.gcd 12 18", "Nat.lcm 4 6", "Nat.log2 300", "Nat.sqrt 300", "2 ^ 10", "2 ^ 100000", "Int.emod (-7) 2", "Int.ediv (-7) 2", "Int.toNat (-7)", "Int.natAbs (-7)", "Int.sign (-7)", "Int.negSucc 3", "Int.ofNat 3", "Int.pow (-2) 5",
    "Fin.val (3 : Fin 5)", "Fin.last 4", "Fin.castSucc (3 : Fin 5)", "Fin.succ (3 : Fin 5)", "Fin.rev (3 : Fin 5)", "Fin.castLE (by decide) (3 : Fin 5) = (3 : Fin 7)", "Fin.natAdd 2 (3 : Fin 5)", "Fin.addNat (3 : Fin 5) 2",
    "Fin.subNat 2 (3 : Fin 5) (by decide)", "Fin.pred (3 : Fin 5) (by decide)", "Fin.xor (3 : Fin 5) 4", "Fin.ofNat 5 12", "Fin.mk 3 (by decide : 3 < 5)", "(3 : Fin 5) = 4", "x ∣ 0", "3 ∣ 9", "3 ∣ 10", "(3 : Int) ∣ -9"]

/-- Text by syntax category. -/
def syntaxes : List (Name × String) := ["x + 1", "fun a => a", "h.symm", "by simp", "⟨x, h⟩", "(x : Nat)", "[x, 2]", "f x", "if x = 1 then 2 else 3",
    "match x with | 0 => 1 | n + 1 => n", "s!\"{x}\"", "_", "?_", "let y := 3; y + x", "@Nat.add 1", "x.succ", "∀ a : Nat, a = a", "{ fst := 1, snd := x }",
    "Nat → Prop", "by exact h", "f (a := x)", "xs.map fun a => a + 1", "(· + 1)", "x = y", "do let a ← some x; return a", "Type u", "1.5", "nomatch h",
    "show x = y from h", "x |>.succ", "#[1, x]", "¬p", "f ?m", "sorry"].map (`term, ·)
  ++ ["simp", "simp only [h, Nat.add_comm] at *", "omega", "intro a", "cases h", "exact h", "constructor", "rw [h]", "first | assumption | rfl", "skip",
    "induction x with | zero => rfl | succ n ih => exact ih", "refine ⟨?_, ?_⟩", "all_goals (try simp)", "have : x = x := rfl", "unfold f", "grind",
    "exact?", "conv => lhs; rfl", "split", "subst h", "decide", "apply Or.inl", "rename_i a", "next => done", "contradiction"].map (`tactic, ·)
  ++ ["def a := 1", "#check 1", "theorem t : 1 = 1 := rfl", "open Nat", "section", "end", "variable (n : Nat)", "set_option pp.all true",
    "inductive T | a | b", "structure S where (x : Nat := 1)", "instance : Inhabited Nat := ⟨1⟩", "#eval 1 + 1", "namespace N", "example : 1 = 2 := by simp",
    "attribute [simp] Nat.add_comm", "notation \"zz\" => 1", "#print Nat", "mutual end", "opaque o : Nat"].map (`command, ·)
  ++ [(`level, "u + 1"), (`level, "max 1 u"), (`prio, "high"), (`doElem, "return 1"), (`attr, "simp"), (`stx, "term")]

/-- Values by type, as terms: the ones where a machine number, an index or a decoder ends. -/
def table : List (String × List String) := [
  ("Nat", ["0", "1", "2", "3", "7", "8", "9", "31", "32", "33", "63", "64", "65", "255", "256", "257", "65535", "65536", "65537", "55295", "55296",
    "57343", "57344", "1114111", "1114112", "2147483647", "2147483648", "2147483649", "4294967295", "4294967296", "4294967297",
    "9223372036854775807", "9223372036854775808", "9223372036854775809", "18446744073709551615", "18446744073709551616", "18446744073709551617",
    "340282366920938463463374607431768211457"]),
  ("Int", ["0", "1", "-1", "2", "-2", "7", "-7", "64", "-64", "2147483647", "2147483648", "-2147483648", "-2147483649",
    "4294967296", "4611686018427387904", "9223372036854775807", "9223372036854775808", "-9223372036854775808",
    "-9223372036854775809", "18446744073709551616", "-18446744073709551617", "-4294967296", "-4611686018427387905", "20000", "-20000", "60", "86400000000000", "170141183460469231731687303715884105728", "-170141183460469231731687303715884105729", "340282366920938463463374607431768211456", "-340282366920938463463374607431768211457", "680564733841876926926749214863536422912"]),
  ("Char", ["'a'", "'Z'", "'0'", "' '", "'\\n'", "'\\x00'", "'é'", "'∀'", "'😀'", "Char.ofNat 1114111", "Char.ofNat 57344"]),
  ("String", ["\"\"", "\"a\"", "\"abc\"", "\"  a b\\n\"", "\"0\"", "\"123\"", "\"-5\"", "\"1_000\"", "\"99999999999999999999999\"",
    "\"1e10\"", "\"0x1F\"", "\"héé∀😀b\"", "\"a,b,,c\"", "\"\\x00\"", "\"/a/b.c\"", "\"nan\"", "\"aXbXaXb\""]),
  ("UInt8", ["0", "1", "7", "8", "9", "127", "128", "255"]),
  ("UInt16", ["0", "1", "15", "16", "17", "32767", "32768", "65535"]),
  ("UInt32", ["0", "1", "31", "32", "33", "55295", "55296", "57343", "57344", "1114111", "1114112", "2147483647", "2147483648", "4294967295"]),
  ("UInt64", ["0", "1", "63", "64", "65", "2147483648", "4294967296", "9223372036854775807", "9223372036854775808",
    "18446744073709551615"]),
  ("USize", ["0", "1", "2", "63", "64", "65", "4294967296", "9223372036854775808", "18446744073709551615"]),
  ("Int8", ["0", "1", "-1", "7", "8", "127", "-128"]),
  ("Int16", ["0", "1", "-1", "15", "16", "32767", "-32768"]),
  ("Int32", ["0", "1", "-1", "31", "32", "2147483647", "-2147483648"]),
  ("Int64", ["0", "1", "-1", "63", "64", "9223372036854775807", "-9223372036854775808"]),
  ("ISize", ["0", "1", "-1", "63", "64", "9223372036854775807", "-9223372036854775808"]),
  ("Float", ["0.0", "-0.0", "1.0", "-1.5", "0.1", "1e22", "1e100", "1e308", "5e-324", "4503599627370497.5",
    "9007199254740993.0", "9223372036854775808.0", "18446744073709551616.0", "0.0/0.0", "1.0/0.0", "-1.0/0.0", "2.5", "-2.5",
    "123456789.125"]),
  ("Float32", ["0.0", "-0.0", "1.0", "-1.5", "0.1", "1e10", "3e38", "1e-45", "16777217.0", "4294967296.0", "0.0/0.0", "1.0/0.0",
    "-1.0/0.0", "2.5"]),
  ("ByteArray", ["⟨#[]⟩", "⟨#[1, 2, 3]⟩", "⟨#[255, 254, 0, 128, 1, 2, 3, 4, 5]⟩", "⟨#[97, 195, 169, 98]⟩", "⟨#[240, 159, 152, 128]⟩",
    "⟨#[97, 240, 159]⟩"]),
  ("FloatArray", ["⟨#[]⟩", "⟨#[1.5, -2.0, 0.1]⟩"]),
  ("String.Pos.Raw", ["⟨0⟩", "⟨1⟩", "⟨2⟩", "⟨3⟩", "⟨4⟩", "⟨5⟩", "⟨6⟩", "⟨7⟩", "⟨8⟩", "⟨9⟩", "⟨10⟩", "⟨11⟩", "⟨12⟩", "⟨13⟩", "⟨14⟩", "⟨100⟩", "⟨2147483648⟩", "⟨4294967296⟩", "⟨9223372036854775807⟩",
    "⟨9223372036854775808⟩", "⟨18446744073709551615⟩", "⟨18446744073709551616⟩", "⟨18446744073709551617⟩"]),
  ("Lean.Parser.ParserFn", ["Lean.Parser.identFn", "Lean.Parser.numLitFn", "Lean.Parser.whitespace", "Lean.Parser.errorFn \"no\"",
    "(Lean.Parser.termParser).fn",
    -- (ones that no parser is made of: they go back, empty the stack, push two or forget what was there, end before an error that is none)
    "fun _ s => { s with pos := ⟨s.pos.byteIdx - 2⟩ }", "fun _ s => { s with stxStack := .empty, pos := ⟨s.pos.byteIdx + 1⟩ }", "fun _ _ => Lean.Parser.mkParserState \"abc\"",
    "fun _ s => (s.pushSyntax (mkIdent `q)).pushSyntax .missing", "fun _ s => { s with errorMsg := some {} }", "fun _ s => { s.pushSyntax (.atom .none \"z\") with pos := ⟨1000⟩ }",
    "fun _ s => { s with lhsPrec := 0, stxStack := s.stxStack.pop }"]),
  ("Lean.Parser.Parser", ["Lean.Parser.ident", "Lean.Parser.numLit", "Lean.Parser.termParser", "Lean.Parser.symbol \"+\"", "Lean.Parser.many Lean.Parser.ident",
    "Lean.Parser.optional Lean.Parser.strLit", "Lean.Parser.Tactic.tacticSeq"]),
  ("Lean.MVarId", ["⟨`g⟩", "⟨`g2⟩", "⟨`g3⟩", "⟨`g4⟩", "⟨`g5⟩", "⟨`g6⟩", "⟨`m⟩", "⟨`none⟩"]),
  ("Lean.FVarId", ["⟨`h⟩", "⟨`x⟩", "⟨`xs⟩", "⟨`hp⟩", "⟨`z⟩", "⟨`none⟩"]),
  ("Lean.LocalContext", ["Calls.variables", "{}"]),
  ("Lean.Name", ["`Nat.add", "`Nat", "`List.map", "`Nat.rec", "`Eq", "`Nat.add_comm", "`Prod", "`instAddNat", "`propext", "`Nat.succ", "`x", "`simp",
    "`Lean.Parser.Term.app", "`Acc", "`List.length_append", "`Nat.lt_irrefl", "`Monad", "Name.anonymous", "`a", "`a.b", "Name.num `a 5", "Name.num `a 18446744073709551616",
    "Name.str Name.anonymous \"\"", "Name.num Name.anonymous 4294967296", "Name.num (`a._hyg) 3", "mkPrivateNameCore `M `f", "`a.«b c»"]),
  ("Lean.Level", ["Level.zero", "Level.succ .zero", "Level.param `u", "Level.max (.param `u) (.param `v)",
    "Level.imax (.param `u) (.succ (.param `v))", "Level.mvar ⟨`m⟩", "Level.succ (.succ (.max (.succ .zero) (.param `u)))"]),
  ("Lean.Expr", ["Expr.bvar 0", "Expr.bvar 1", "Expr.bvar 70000", "Expr.fvar ⟨`x⟩", "Expr.mvar ⟨`m⟩", "Expr.sort (.param `u)",
    "Expr.const `Nat.succ []", "Expr.app (.const `f [.param `u]) (.bvar 0)",
    "Expr.app (.app (.const `Nat.add []) (.lit (.natVal 2))) (.lit (.natVal 3))",
    "Expr.lam `x (.const `Nat []) (.app (.bvar 0) (.bvar 1)) .default", "Expr.forallE `x (.const `Nat []) (.bvar 0) .implicit",
    "Expr.letE `x (.const `Nat []) (.lit (.natVal 3)) (.bvar 0) false", "Expr.lit (.natVal 18446744073709551616)",
    "Expr.lit (.strVal \"a\")", "Expr.mdata {} (.bvar 2)", "Expr.proj `Prod 1 (.bvar 0)", "Expr.app (.fvar ⟨`f⟩) (.mvar ⟨`m⟩)",
    "Expr.proj `Nat.repr 0 (.bvar 0)", "Expr.const `Nat.repr [.zero]", "Expr.mdata {} (.const `Nat.repr [])",
    "Expr.fvar ⟨`h⟩", "Expr.fvar ⟨`xs⟩", "Expr.mvar ⟨`g⟩"] ++ exprs.map fun e => s!"Calls.expr {e.quote}"),
  ("Lean.Syntax", ["Syntax.missing", "Syntax.atom .none \"a\"", "(mkIdent `a.b : Syntax)", "Syntax.node .none `k #[.missing, .atom .none \"x\"]",
    "(Syntax.mkNumLit \"0x1F\" : Syntax)", "(Syntax.mkNumLit \"99999999999999999999\" : Syntax)", "(Syntax.mkStrLit \"a\\nb\" : Syntax)",
    "(Syntax.mkScientificLit \"1.5e400\" : Syntax)", "(Syntax.mkCharLit 'x' : Syntax)", "(Syntax.mkNameLit \"`a.b\" : Syntax)"]
    ++ syntaxes.map fun (cat, s) => s!"Calls.parse `{cat} {s.quote}"),
  ("Lean.Json", ["Json.null", "Json.num 5", "Json.num ⟨15, 1⟩", "Json.num ⟨-3, 70⟩", "Json.str \"a\\n\"", "Json.arr #[.null, .bool true]",
    "Json.mkObj [(\"a\", .null), (\"b\", 1)]"]),
  ("Std.Format", ["Format.nest 18446744073709551616 (.nest (-18446744073709551614) (.text \"x\" ++ .line ++ .text \"y\"))",
    "Format.nest (-9223372036854775809) (.nest 9223372036854775812 (.group (.text \"x\" ++ .line ++ .text \"y\")))",
    "Format.nest (-18446744073709551612) (.text \"x\" ++ .line ++ .text \"y\")", "Format.align true", "Format.tag 18446744073709551616 (.text \"x\")",
    "Format.nil", "Format.text \"a\\nb\"", "Format.nest 2 (.text \"x\" ++ .line ++ .text \"y\")",
    "Format.group (.text \"x\" ++ .line ++ .text \"y\")"]),
  ("Std.Time.PlainDate", ["Std.Time.PlainDate.ofYearMonthDayClip 2024 2 29", "Std.Time.PlainDate.ofYearMonthDayClip 1969 12 31",
    "Std.Time.PlainDate.ofYearMonthDayClip (-5) 1 1", "Std.Time.PlainDate.ofYearMonthDayClip 18446744073709553640 2 30",
    "Std.Time.PlainDate.ofYearMonthDayClip 9223372036854775807 12 31", "Std.Time.PlainDate.ofYearMonthDayClip (-9223372036854775809) 6 15",
    "Std.Time.PlainDate.ofYearMonthDayClip 25252734927768524 7 27", "Std.Time.PlainDate.ofYearMonthDayClip 0 1 1",
    "Std.Time.PlainDate.ofYearMonthDayClip 1361129467683753853853498429727072845824 2 30", "Std.Time.PlainDate.ofYearMonthDayClip (-1361129467683753853853498429727072845825) 11 5"]),
  ("Std.Time.PlainTime", ["⟨0, 0, 0, 0⟩", "⟨23, 59, 59, 999999999⟩", "⟨1, 2, 3, 4⟩", "⟨12, 0, 60, 500000000⟩"]),
  ("Std.HashMap Nat Nat", ["{}", "Std.HashMap.ofList [(1, 2), (3, 4), (18446744073709551616, 5)]",
    "Std.HashMap.ofList ((List.range 100).map fun i => (i * 4611686018427387904, i))"]),
  ("Std.HashSet Nat", ["{}", "Std.HashSet.ofList [1, 3, 18446744073709551616]"]),
  ("Nat → Nat", ["(· + 1)", "(· % 3)", "fun n => n * 4294967296", "fun _ => 18446744073709551616", "Nat.pred"]),
  ("Nat → Bool", ["fun n => n % 2 == 0", "(· > 32)", "fun _ => true", "fun _ => false"]),
  ("Nat → Option Nat", ["fun n => if n % 2 == 0 then some (n / 2) else none", "some", "fun _ => none"]),
  ("Nat → List Nat", ["fun n => [n, n + 1]", "fun _ => []"]),
  ("Nat → Nat → Nat", ["(· + ·)", "(· - ·)", "fun a _ => a", "fun _ b => b", "fun a b => a * 2 + b % 7"]),
  ("Nat → Nat → Bool", ["(· < ·)", "(· ≤ ·)", "(· == ·)", "(· > ·)"]),
  -- the last ones are no orders
  ("Nat → Nat → Ordering", ["compare", "compare", "compare", "fun a b => compare b a", "fun a b => compare (a % 3) (b % 5)", "fun _ _ => .lt",
    "fun _ _ => .gt", "fun _ _ => .eq"]),
  ("String → String → Ordering", ["compare", "compare", "compare", "fun a b => compare b a", "fun a b => compare a.length b.length",
    "fun _ _ => .lt", "fun _ _ => .gt", "fun _ _ => .eq"]),
  ("String → String", ["(· ++ \"é\")", "String.toUpper", "id"]),
  ("String → Bool", ["String.isEmpty", "fun s => s.length > 2"]),
  ("Char → Char", ["Char.toUpper", "fun _ => 'é'", "id"]),
  ("Char → Bool", ["Char.isDigit", "Char.isWhitespace", "(· == 'a')", "(· != 'X')", "fun _ => true", "fun _ => false"]),
  ("Std.Time.DateFormatSymbols", ["Std.Time.DateFormatSymbols.enUS"]),
  ("Std.Time.DateTime", ["Std.Time.DateTime.ofTimestampWithZone (Std.Time.Timestamp.ofSecondsSinceUnixEpoch ⟨1709164800⟩) .UTC",
    "Std.Time.DateTime.ofTimestampWithZone (Std.Time.Timestamp.ofSecondsSinceUnixEpoch ⟨-1⟩) .UTC",
    "Std.Time.DateTime.ofTimestampWithZone (Std.Time.Timestamp.ofSecondsSinceUnixEpoch ⟨9223372036854775808⟩) .UTC",
    "Std.Time.DateTime.ofTimestampWithZone (Std.Time.Timestamp.ofSecondsSinceUnixEpoch ⟨-582103845710023200000000⟩) .UTC"]),
  ("Std.Sat.AIG Nat", ["Std.Sat.AIG.empty", "(Std.Sat.AIG.empty.mkAtomCached 3).aig",
    "((Std.Sat.AIG.empty.mkAtomCached 3).aig.mkAtomCached 18446744073709551616).aig"]),
  ("Std.Http.Config", ["{}"]),
  -- in the monad that keeps no law
  ("Calls.Log Nat", ["⟨\"x\", some 1⟩", "⟨\"y\", some 0⟩", "⟨\"n\", none⟩", "pure 5"]),
  ("Calls.Log Unit", ["⟨\"u\", some ()⟩", "⟨\"n\", none⟩"]),
  ("Calls.Log Bool", ["⟨\"t\", some true⟩", "⟨\"f\", some false⟩", "⟨\"n\", none⟩"]),
  ("Nat → Calls.Log Nat", ["fun n => ⟨s!\"f{n}\", some (n + 1)⟩", "fun n => ⟨s!\"g{n}\", if n % 3 == 0 then none else some n⟩"]),
  ("Nat → Calls.Log Unit", ["fun n => ⟨s!\"u{n}\", some ()⟩", "fun n => ⟨s!\"v{n}\", if n == 2 then none else some ()⟩"]),
  ("Nat → Calls.Log Bool", ["fun n => ⟨s!\"e{n}\", some (n % 2 == 0)⟩", "fun n => ⟨s!\"o{n}\", some (n % 2 == 1)⟩", "fun n => ⟨s!\"q{n}\", if n == 3 then none else some (n > 1)⟩"]),
  ("Nat → Calls.Log (Option Nat)", ["fun n => ⟨s!\"h{n}\", some (if n % 2 == 0 then some (n + 1) else none)⟩", "fun n => ⟨s!\"i{n}\", if n == 3 then none else some none⟩"]),
  ("Nat → Calls.Log (List Nat)", ["fun n => ⟨s!\"l{n}\", some [n, n + 1]⟩"]),
  ("Nat → Calls.Log (Array Nat)", ["fun n => ⟨s!\"a{n}\", some #[n, n + 1]⟩"]),
  ("Nat → Nat → Calls.Log Nat", ["fun a b => ⟨s!\"f{a},{b}\", some (a * 2 + b)⟩", "fun a b => ⟨s!\"g{a},{b}\", if b == 3 then none else some b⟩"]),
  ("Nat → Nat → Calls.Log Unit", ["fun a b => ⟨s!\"u{a},{b}\", some ()⟩"]),
  ("Nat → Nat → Calls.Log Bool", ["fun a b => ⟨s!\"b{a},{b}\", some (a < b)⟩", "fun a b => ⟨s!\"c{a},{b}\", if a == 3 then none else some (a ≤ b)⟩"]),
  ("Nat → Nat → Calls.Log (ForInStep Nat)", ["fun a b => ⟨s!\"y{a},{b}\", some (.yield (a + b))⟩", "fun a b => ⟨s!\"d{a},{b}\", some (if a == 2 then .done b else .yield (a + b))⟩"]),
  ("StateRefT' Nat Nat Calls.Log Nat", ["fun _ => ⟨\"x\", some 1⟩", "fun r => ⟨\"r\", Calls.Log.ran (r.modifyGet (m := ST Nat) fun n => (n, n + 1))⟩", "fun _ => ⟨\"n\", none⟩"]),
  ("StateT Nat Calls.Log Nat", ["fun s => ⟨s!\"a{s}\", some (s, s + 1)⟩", "fun s => ⟨s!\"b{s}\", none⟩"]),
  ("ReaderT Nat Calls.Log Nat", ["fun r => ⟨s!\"r{r}\", some (r + 1)⟩", "fun r => ⟨s!\"n{r}\", none⟩"]),
  ("ExceptT Nat Calls.Log Nat", ["ExceptT.mk ⟨\"k\", some (.ok 3)⟩", "ExceptT.mk ⟨\"e\", some (.error 4)⟩", "ExceptT.mk ⟨\"n\", none⟩"]),
  ("OptionT Calls.Log Nat", ["OptionT.mk ⟨\"k\", some (some 3)⟩", "OptionT.mk ⟨\"o\", some none⟩", "OptionT.mk ⟨\"n\", none⟩"]),
  ("Lean.Environment", ["Calls.env ()", "Calls.emptyEnv ()", "Calls.bareEnv ()", "Calls.oddEnv 0", "Calls.oddEnv 1"]),
  ("Lean.Kernel.Environment", ["(Calls.env ()).toKernelEnv", "(Calls.emptyEnv ()).toKernelEnv", "(Calls.oddEnv 0).toKernelEnv", "(Calls.oddEnv 1).toKernelEnv"]),
  ("Lean.EnvExtension Nat", ["Calls.numbers", "Calls.numbersLocal", "Calls.numbersSync", "Calls.lackedMain", "Calls.lackedLocal", "Calls.lackedSync"]),
  ("Lean.PersistentEnvExtension Nat Nat Nat", ["Calls.kept", "Calls.lackedKept"]),
  ("Lean.SimplePersistentEnvExtension Nat Nat", ["Calls.simple"]),
  ("Lean.MapDeclarationExtension Nat", ["Calls.decls"]),
  ("Lean.Macro.Context", ["Calls.macroAt 0 512", "Calls.macroAt 0 0", "Calls.macroAt 7 0", "Calls.macroAt 512 512", "Calls.macroAt 511 512", "Calls.macroAt 0 18446744073709551616 18446744073709551616",
    "Calls.macroAt 18446744073709551616 0", "Calls.macroAt 18446744073709551615 18446744073709551616"]),
  ("Lean.Core.Context", ["{ fileName := \"a\", fileMap := default }", "{ fileName := \"\", fileMap := default, maxRecDepth := 0, maxHeartbeats := 0 }",
    "{ fileName := \"é\", fileMap := default, currRecDepth := 18446744073709551616, maxRecDepth := 18446744073709551616, currMacroScope := 18446744073709551616, initHeartbeats := 18446744073709551616 }"]),
  ("Lean.NameTrie Nat", ["NameTrie.empty", "((NameTrie.empty : NameTrie Nat).insert `a 1).insert `a.b 2 |>.insert (.num `a 18446744073709551616) 3 |>.insert .anonymous 4"]),
  ("Lean.SyntaxNode", ["⟨.node .none `k #[], .mk _ _ _⟩", "⟨.node .none `null #[.missing, .atom .none \"x\"], .mk _ _ _⟩"]),
  ("Std.Tactic.BVDecide.BVPred", [".bin (.var 0 : Std.Tactic.BVDecide.BVExpr 8) .eq (.const 3#8)", ".getLsbD (.const 3#8) 18446744073709551616", ".getLsbD (.var 18446744073709551616 : Std.Tactic.BVDecide.BVExpr 1) 0"]),
  ("Float.Model", ["(0.0 : Float).toModel", "(-0.0 : Float).toModel", "(1.5 : Float).toModel", "(0.0 / 0.0 : Float).toModel", "(1.0 / 0.0 : Float).toModel", "(-5e-324 : Float).toModel", "(1e308 : Float).toModel"]),
  ("Float32.Model", ["(0.0 : Float32).toModel", "(-0.0 : Float32).toModel", "(1.5 : Float32).toModel", "(0.0 / 0.0 : Float32).toModel", "(-1.0 / 0.0 : Float32).toModel", "(1e-45 : Float32).toModel", "(3e38 : Float32).toModel"]),
  ("Std.TreeMap Nat Nat compare", ["{}", "Std.TreeMap.ofList [(1, 2), (3, 4), (18446744073709551616, 5)] compare"]),
  ("Std.TreeSet Nat compare", ["{}", "Std.TreeSet.ofList [1, 3, 18446744073709551616] compare"]),
  ("Lean.PersistentArray Nat", ["{}", "(List.range 40).toPArray'", "(List.range 1100).toPArray'"]),
  ("Lean.PersistentHashMap Nat Nat", ["{}", "(List.range 100).foldl (fun m i => m.insert (i * 4611686018427387904) i) {}"]),
  ("Lean.NameSet", ["{}", "NameSet.empty.insert `a |>.insert `b.c"]),
  ("Lean.Options", ["{}", "({} : Options).insert `a true"])]

/-- Values written by hand for types that no rule makes a value of. An entry that this version doesn't have, or has with another type, is left out. -/
def handMade : List (String × List String) := [
  ("Lean.Meta.SimpExtension", ["Lean.Meta.simpExtension"]),
  ("Lean.Meta.Simp.SimprocExtension", ["Lean.Meta.Simp.simprocExtension"]),
  ("Lean.Meta.Sym.Simp.SymSimpExtension", ["Lean.Meta.Sym.Simp.symSimpExtension"]),
  ("Lean.Meta.Grind.Extension", ["Lean.Meta.Grind.grindExt"]),
  ("Lean.Cadical.Solver", ["Calls.Log.io Lean.Cadical.Solver.new"]),
  ("Lean.ScopedEnvExtension Nat Nat Nat", ["Calls.inScopes"]),
  ("Dynamic", ["Dynamic.mk (⟨`Lean.Parser.Term.app⟩ : Lean.Doc.PostponedKind)", "Dynamic.mk (⟨`nowhere⟩ : Lean.Doc.PostponedKind)",
    "Dynamic.mk (⟨`Nat.add⟩ : Lean.Doc.PostponedName)", "Dynamic.mk (⟨`nowhere⟩ : Lean.Doc.PostponedName)"]),
  ("Lean.Elab.Term.SavedState", ["Calls.saved ()"]),
  ("Lean.Meta.SavedState", ["(Calls.saved ()).meta"]),
  ("Lean.Elab.Tactic.SavedState", ["{ term := Calls.saved (), tactic := { goals := [⟨`g⟩] } }"]),
  ("Lean.Elab.Do.SavedState", ["{ term := Calls.saved () }"]),
  ("Lean.Elab.WF.GuessLex.SavedLocalContext", ["{ savedLocalContext := Calls.variables, savedLocalInstances := #[], savedState := (Calls.saved ()).meta }"]),
  ("Lean.Elab.WF.GuessLex.RecCallWithContext", [
    "{ ref := .missing, caller := 0, params := #[Calls.expr \"x\", Calls.expr \"y\"], callee := 1, args := #[Calls.expr \"x + 1\", Calls.expr \"z\"], ctxt := { savedLocalContext := Calls.variables, savedLocalInstances := #[], savedState := (Calls.saved ()).meta } }",
    "{ ref := .atom (.synthetic ⟨3⟩ ⟨18446744073709551616⟩) \"r\", caller := 18446744073709551616, params := #[], callee := 0, args := #[.bvar 0], ctxt := { savedLocalContext := {}, savedLocalInstances := #[], savedState := (Calls.saved ()).meta } }"]),
  ("Lean.Elab.Level.LevelElabM Nat", ["pure 3", "throw default", "do modify ({ · with mctx := {} }); pure 4"]),
  ("Lean.Elab.Term.TermElabResult Nat", [".ok 3 (Calls.saved ())", ".error default (Calls.saved ())"]),
  ("Lean.Elab.Term.TermElabResult Lean.Expr", [".ok (Calls.expr \"x\") (Calls.saved ())", ".error default (Calls.saved ())"]),
  ("Lean.Meta.SolveByElim.SolveByElimConfig", ["{}", "{ maxDepth := 0, backtracking := false, symm := false }", "{ maxDepth := 18446744073709551616, intro := false, constructor := false, exfalso := false }"]),
  ("Lean.Meta.Tactic.BVDecide.CegarM.Context", [
    "{ goal := ⟨`g⟩, unusedHypotheses := {}, tacticContext := { exprDef := `a, certDef := `b, reflectionDef := `c, solver := \"s\", lratPath := \"l\", config := { uf := true } } }",
    "{ goal := ⟨`g4⟩, unusedHypotheses := {}, tacticContext := { exprDef := `x, certDef := `y, reflectionDef := .anonymous, solver := \"\", lratPath := \"\", config := { cegarRounds := 18446744073709551616, maxSteps := 5 }, restrictedTypes := some #[`x] } }"]),
  ("Lean.Meta.Tactic.BVDecide.CegarM.State", [
    "{ satExpr := { bvExpr := .literal (.bin (.var 0 : Std.Tactic.BVDecide.BVExpr 8) .eq (.const 3#8)), satAtAtoms := pure (Calls.expr \"h\"), expr := Calls.expr \"x\" }, theoryState := { satSolver := Calls.Log.io Lean.Cadical.Solver.new }, solverTimeBudgetMs := 5000, roundBudget := 3 }"]),
  ("Lean.Meta.Tactic.BVDecide.ReifiedBVExpr", [
    "{ width := 8, bvExpr := .var 0, originalExpr := Calls.expr \"x\", evalsAtAtoms' := pure none, expr := Calls.expr \"y\" }",
    "{ width := 8, bvExpr := .const 3#8, originalExpr := Calls.expr \"z\", evalsAtAtoms' := pure (some (Calls.expr \"h\")), expr := Calls.expr \"x + 1\" }",
    "{ width := 1, bvExpr := .const 1#1, originalExpr := Calls.expr \"p\", evalsAtAtoms' := pure (some (Calls.expr \"hp\")), expr := Calls.expr \"True\" }"]),
  ("Lean.Elab.InlayHint", ["{ position := ⟨3⟩, label := .name \"h\", lctx := Calls.variables }",
    "{ position := ⟨18446744073709551616⟩, label := .name \"\", lctx := {}, deferredResolution := fun i => pure { i with tooltip? := some \"t\" } }"]),
  ("StateM Lean.Server.RpcObjectStore Lean.Json", ["pure (.num 3)", "fun s => (.str \"a\", { s with nextRef := s.nextRef + 1 })"]),
  ("Lean.Elab.Do.ControlStack", ["Lean.Elab.Do.ControlStack.base { m := .const `Id [.zero], u := .zero, v := .zero }",
    "Lean.Elab.Do.ControlStack.base { m := Calls.expr \"List\", u := .succ .zero, v := .zero }"]),
  ("Lean.Elab.Do.DoElemCont", ["{ resultName := `r, resultType := Calls.expr \"Nat\", k := pure (Calls.expr \"x\") }",
    "{ resultName := .anonymous, resultType := Calls.expr \"Prop\", k := pure (Calls.expr \"p\"), kind := .duplicable }"]),
  ("Lean.Elab.Do.EffectForwarder", ["{ origCont := { resultName := `r, resultType := Calls.expr \"Nat\", k := pure (Calls.expr \"x\") }, returnBase? := none, breakBase? := none, continueBase? := none, liftedStack := Lean.Elab.Do.ControlStack.base { m := .const `Id [.zero], u := .zero, v := .zero }, liftedDoBlockResultType := Calls.expr \"Nat\" }"]),
  ("Lean.Elab.Tactic.VCGen.FrameProc", ["{ prog := `a, opHead := `b, mkOpAppM := fun _ => pure (Calls.expr \"x\"), mkResourceTy := fun _ => pure (Calls.expr \"Nat\"), proc := fun _ => failure }"]),
  ("Lean.Expr → Nat → Lean.Meta.Sym.Internal.AlphaShareBuilderM (Option Lean.Expr)", ["fun _ _ => pure none", "fun e i => pure (if i == 1 then some e else none)", "fun e _ => pure (if e.isBVar then some (.sort .zero) else none)"]),
  ("Lean.ParserCompiler.Context Lean.PrettyPrinter.Formatter", ["{ varName := `formatter, categoryAttr := Lean.PrettyPrinter.formatterAttribute, combinatorAttr := Lean.PrettyPrinter.combinatorFormatterAttribute }"])]

/-- Texts whose characters have one to four bytes, one after the other: each function of a text or a part of one is called for each of them,
at every place, inside a character too, and one past its end (`inText`). -/
def texts : Array String := #["", "a", "é", "€", "𝔸", "aé", "éa", "a€b", "𝔸€é", "ab cd", " é ", "\x00", "é\x00a", "-/", "€-/", "a.b.é", "/é/a.€", "\\n\\u20ac",
  "12_3", "0x€", "\n€\n", "e\u0301x", "«é».a", "%C3%A9%2", "'é'", "\"€\\n\""]

/-- How many calls a function gets for each of `texts`: every place in it, or some of the pairs. -/
def perText : Nat := 64

/-- The text from its `i`th character on, `n` of them. -/
def slice (s : String) (i n : Nat) : String.Slice := (s.toSlice.drop i).take n

/-- `e` put into itself sixty times by `f`: sixty objects and, written out, 2^60 of them. A function that goes through it without a note of
what it has seen never comes back, and nothing else tells of it. -/
def doubled {α : Type} (f : α → α → α) (e : α) : α := (List.range 60).foldl (fun e _ => f e e) e

def deepExprs : Array Expr :=
  let nat := mkConst ``Nat
  let x := Expr.fvar ⟨`x⟩
  let p := Expr.fvar ⟨`p⟩
  let add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
  #[doubled add x, doubled add (.mvar ⟨`m⟩), doubled (mkApp2 (mkConst ``And)) p, doubled (fun a b => .forallE `h a b .default) p,
    doubled (fun a b => .lam `a nat (add (.app a (.bvar 0)) (.app b (.bvar 0))) .default) (.lam `a nat (add (.bvar 0) x) .default),
    doubled (fun a b => .letE `a nat a (add b (.bvar 0)) false) x, doubled (fun a b => .mdata {} (add a b)) (mkNatLit 2),
    doubled (mkApp2 (mkConst ``Prod [0, 0])) nat, doubled (fun a b => .proj ``Prod 0 (mkApp4 (mkConst ``Prod.mk [0, 0]) nat nat a b)) x,
    doubled add (.app (.const `c [.param `u]) x), doubled add (.bvar 0)]

def deepExpr (i : Nat) : Expr := deepExprs[i]!

/-- Those values by type. (The last term has a variable that nothing binds: an action gets it too.) -/
def deep : List (String × List String) := [
  ("Lean.Expr", (List.range deepExprs.size).map fun i => s!"Calls.deepExpr {i}"),
  ("Lean.Level", ["Calls.doubled .max (.param `u)", "Calls.doubled .imax (.succ (.mvar ⟨`m⟩))"]),
  ("Std.Tactic.BVDecide.BVLogicalExpr", ["Calls.doubled (.gate .and) (.literal (.bin (.var 0 : Std.Tactic.BVDecide.BVExpr 8) .eq (.const 3#8)))",
    "Calls.doubled (fun a b => .not (.ite a b a)) (.literal (.bin (.var 1 : Std.Tactic.BVDecide.BVExpr 8) .ult (.var 2)))"]),
  ("Std.Tactic.BVDecide.BVExpr 8", ["Calls.doubled (fun a b => .bin a .add b) (.var 3 : Std.Tactic.BVDecide.BVExpr 8)"])]

/-- How long the values of the last calls are: where Rust's formatter takes no more digits (2^16 - 1) and its parser of decimal
numbers cuts an exponent (2^16, and with one digit more). -/
def sizes : List Nat := [65535, 65536, 655360]

/-- Values of about `k` digits, letters or elements. In a call of one size they cancel each other: `10 ^ k` and its
exponent, a text and its length. -/
def sized : List (String × List String) := [
  ("Nat", ["k", "10 ^ k", "k + 1", "2 ^ k", "3 * 10 ^ k - 1"]),
  ("Int", ["k", "-(10 ^ k : Int)", "-k", "2 ^ k + 1", "10 ^ k"]),
  -- (`10 ^ k` by its digits: Lean's own way there takes seconds)
  ("String", ["\"1\".pushn '0' k", "\"\".pushn 'a' k", "s!\"1{\"\".pushn '0' k}e-{k}\"", "\"\".pushn '∀' k", "s!\"-0.{\"\".pushn '0' k}1\""]),
  ("Lean.JsonNumber", ["⟨10 ^ k, k⟩", "⟨-(3 * 10 ^ k), k + 1⟩", "⟨7, k⟩"]),
  ("Lean.Json", [".num ⟨10 ^ k, k⟩", ".str (\"\".pushn 'a' k)", ".arr (.replicate (k % 65500) .null)"]),
  ("Rat", ["mkRat (10 ^ k) (10 ^ k + 1)", "mkRat (-1) (2 ^ k)"]),
  ("Std.Format", [".text (\"\".pushn 'a' k)", ".nest k (.text \"a\" ++ .line ++ .text \"b\")"]),
  -- (a few elements: many take memory, and slean's more than stock Lean's)
  ("List Nat", ["[k, 10 ^ k, 2 ^ k]", "[]"]),
  ("Array Nat", ["#[k, 10 ^ k, 2 ^ k]", "#[]"]),
  ("ByteArray", ["⟨.replicate k 97⟩"])]

/-- The numbers and positions of a run where all are about `2 ^ bits`, or small. One that is cut to fit a word shows only beside
another: two are equal then, or as far apart as they aren't. -/
def near (bits : Nat) : List (String × List String) :=
  let b := 2 ^ bits
  let ns := [0, 1, 2, 3, 7, b / 2 - 1, b / 2, b - 1, b, b + 1, b + 2, b + 7, 2 * b, 2 * b + 1]
  [("Nat", ns.map toString), ("Int", ns.map toString ++ ns.map (s!"-{·}")), ("String.Pos.Raw", ns.map (s!"⟨{·}⟩"))]

/-- The types a type parameter may be where the run's lacks an instance. -/
def others : List String := ["Char", "String", "Char → Bool", "String.Slice", "Std.Iterators.Types.ListIterator Nat", "Int", "UInt8",
  "BitVec 8", "List Nat", "Array Nat", "List (Nat × Nat)", "List ((_ : Nat) × Nat)", "Nat"]

def functors : List String := ["Option", "Id", "StateM Nat", "Except String", "List", "Array", "MetaM", "Elab.Command.CommandElabM"]

/-! 4.37's Markdown parser: the types of what its functions take speak of the text that it's in, and hold places of that text and conditions on
them. So these are made for the text at hand; the numbers say which. -/
namespace Markdown
def texts : Array String := #["a *b* `c`\n[é](u \"t\") <b x=1>\n> $x$ &amp; ![i][r]\n", "[r]: /u 'é\nt'\n[R]: <v>\n", "**a*b**c* _d__e_", "``a`b`` $$x$$ $y",
  "<!-- a --> <?p?> <![CDATA[x]]> </b > <a@b.c> <http://é/a>", "[a[b](c)](d) ![x][] [r] [é]", "\\*a\\ &#65; &#x1F600; &nope; &copy;b", "a  \nb\\\nc\r\nd\re",
  "[r][a\n b] ![r][é]\n[r][\n] [\na\nb\n]\n", "", "é", "\n", " \t x \t \n  y  ", "[a](<b\\>c> (t(u)))", "[a](b \"c\nd\")", "*é*é*", "a*\"b\"*c", "~~x~~ __ y__", "<a b='c' d=\"e\nf\" g=h />", "[", "](", "`", "\\"]
/-- A text of these, or a part of one that isn't at its start. -/
def text (n : Nat) : String.Slice :=
  let s := texts[n % texts.size]!
  if n / texts.size == 1 then (s.toSlice.drop 1).dropEnd 1 else s.toSlice
/-- The `n`th place of the text, or from 30 on the one before its `n - 30`th character that begins or ends something. -/
def place (s : String.Slice) (n : Nat) : s.Pos := Id.run do
  let mut p := s.startPos
  if n ≥ 30 then
    let mut at_ := #[]
    for _ in [0:s.utf8ByteSize] do if h : p = s.endPos then break else
      if "[]()<>`*_&!\\\n$".contains (p.get h) then at_ := at_.push p
      p := p.next h
    if h : at_.size > 0 then return at_[(n - 30) % at_.size]'(Nat.mod_lt _ h) else return s.startPos
  for _ in [0:n % (s.utf8ByteSize + 1)] do if h : p = s.endPos then break else p := p.next h
  return p
where_there def part (s : String.Slice) (a b : Nat) : s.Subslice := Lean.Markdown.subsliceClamped (place s a) (place s b)
-- The text's lines without their ends, from `a` on; now and then none of its own, in the wrong order, or one twice.
where_there def lines (s : String.Slice) (a b : Nat) : Lean.Markdown.Lines s := Id.run do
  let mut out : Array s.Subslice := #[]
  let mut start := s.startPos
  let mut p := s.startPos
  for _ in [0:s.utf8ByteSize + 1] do
    if h : p = s.endPos then break
    else
      let q := p.next h
      if p.get h == '\n' then
        out := out.push (Lean.Markdown.subsliceClamped start p)
        start := q
      p := q
  out := out.push (Lean.Markdown.subsliceClamped start s.endPos)
  let some_ := (out.toList.drop (if a % 4 == 3 then a / 4 else 0)).take (1 + b % 5)
  match if b % 7 == 6 then some_.reverse else if b % 7 == 5 then some_ ++ some_ else some_ with
  | l :: ls => ls.foldl (·.push ·) (.singleton l)
  | [] => .singleton (part s a b)
where_there def source (s : String.Slice) (a b : Nat) : Lean.Markdown.InlineSource s := .ofLines (lines s a b)
-- At a place of the text, with the line that it's in; now and then with another one.
where_there def cursor (s : String.Slice) (a b c d : Nat) : Lean.Markdown.InlineCursor s :=
  let it := (source s a b).cursor (place s (if c % 3 == 0 then 0 else c)) (place s (if d % 3 != 2 then s.utf8ByteSize else d))
  if c % 11 == 10 then { it with line := d % 4 } else it
where_there def refs (s : String.Slice) (a : Nat) : Lean.Markdown.RefTable s :=
  if a % 3 == 0 then {} else .ofList (["r", "é", "a b"].map fun l => (Lean.Markdown.LinkLabel.ofString l, default))
where_there def context (s : String.Slice) (a b c : Nat) : Lean.Markdown.InlineContext s :=
  { refs := refs s c, src := source s a b, extensions := { latexMath := c % 2 == 0 } }
end Markdown

/-- Types whose parameter is a text: what makes a value of each, and how many numbers it takes. -/
def ofTheText : List (Name × Name × Nat) := [(`String.Slice.Pos, `Calls.Markdown.place, 1), (`String.Slice.Subslice, `Calls.Markdown.part, 2),
  (`Lean.Markdown.Lines, `Calls.Markdown.lines, 2), (`Lean.Markdown.InlineSource, `Calls.Markdown.source, 2),
  (`Lean.Markdown.InlineCursor, `Calls.Markdown.cursor, 4), (`Lean.Markdown.InlineContext, `Calls.Markdown.context, 3)]

/-- Instances that keep no law: an equality that is none, a hash that does not agree with it, an order that is none. -/
def lawless : List (String × List String) := [
  ("BEq Nat", ["⟨fun a b => a % 3 == b % 3⟩", "⟨fun _ _ => true⟩", "⟨fun _ _ => false⟩", "⟨fun a b => a ≤ b⟩"]),
  ("Hashable Nat", ["⟨fun n => (n % 2).toUInt64⟩", "⟨fun _ => 0⟩", "⟨fun n => n.toUInt64 <<< 57⟩", "⟨fun n => n.toUInt64 * 11400714819323198485⟩"]),
  ("Ord Nat", ["⟨fun a b => compare b a⟩", "⟨fun _ _ => .lt⟩", "⟨fun _ _ => .gt⟩", "⟨fun a b => compare (a % 3) (b % 5)⟩"]),
  ("BEq String", ["⟨fun a b => a.length == b.length⟩", "⟨fun _ _ => true⟩", "⟨fun _ _ => false⟩"]),
  ("Hashable String", ["⟨fun s => s.length.toUInt64⟩", "⟨fun _ => 0⟩"]),
  ("Ord String", ["⟨fun a b => compare b a⟩", "⟨fun _ _ => .lt⟩", "⟨fun a b => compare a.length b.length⟩"]),
  -- (not the type's own)
  ("Inhabited Nat", ["⟨7⟩"]), ("Inhabited String", ["⟨\"own\"⟩"]),
  ("ToString Nat", ["⟨fun n => s!\"own{n}\"⟩"]), ("ToString String", ["⟨fun s => s!\"own{s}\"⟩"]), ("Repr Nat", ["⟨fun n p => s!\"own{n},{p}\"⟩"]),
  ("ToFormat Nat", ["⟨fun n => .group (.line ++ s!\"own{n}\")⟩"]), ("ToMessageData Nat", ["⟨fun n => .ofFormat s!\"own{n}\"⟩"]),
  ("ToJson Nat", ["⟨fun n => .str s!\"own{n}\"⟩"]), ("FromJson Nat", ["⟨fun j => .error s!\"own {j.compress}\"⟩", "⟨fun _ => .ok 3⟩"]),
  ("ToExpr Nat", ["⟨fun n => .lit (.natVal (n + 1)), .const `Own []⟩"]), ("KVMap.Value Nat", ["⟨fun n => .ofNat (n + 1), fun _ => some 4⟩"]),
  ("Add Nat", ["⟨fun a b => a * 2 + b⟩"]), ("Mul Nat", ["⟨fun a b => a + b * 3⟩"]), ("Sub Nat", ["⟨fun a b => b - a⟩"]), ("Zero Nat", ["⟨9⟩"]), ("One Nat", ["⟨8⟩"]),
  ("Max Nat", ["⟨fun a _ => a⟩"]), ("Min Nat", ["⟨fun _ b => b⟩"]), ("Append (Array Nat)", ["⟨fun a b => b.push a.size⟩"]), ("Append (List Nat)", ["⟨fun a b => b ++ a⟩"]),
  ("Append String", ["⟨fun a b => String.append b a⟩"]), ("EmptyCollection (Array Nat)", ["⟨#[6]⟩"]),
  ("RandomGen Nat", ["⟨fun _ => (0, 10), fun n => (n * 7 % 11, n + 1), fun n => (n, n + 2)⟩"]),
  ("Lsp.FileSource Nat", ["⟨fun n => s!\"file:///{n}\"⟩"]),
  ("Data.AC.ContextInformation Nat", ["⟨fun n i => (n + i) % 2 == 0, fun n => n % 3 == 0, fun n => n % 3 == 1⟩"]),
  ("Data.AC.EvalInformation Nat Nat", ["⟨fun n => n, fun n a b => n + a * 2 + b, fun n i => n * i⟩"]),
  ("Compiler.LCNF.MonadFVarSubst Calls.Log .pure false", ["⟨⟨\"subst\", some {}⟩⟩"]), ("Compiler.LCNF.MonadFVarSubst Calls.Log .impure false", ["⟨⟨\"subst\", some {}⟩⟩"]),
  ("Compiler.LCNF.MonadFVarSubst Calls.Log .pure true", ["⟨⟨\"subst\", some {}⟩⟩"]), ("Compiler.LCNF.MonadFVarSubst Calls.Log .impure true", ["⟨⟨\"subst\", some {}⟩⟩"]),
  ("Compiler.LCNF.MonadFVarSubstState Calls.Log .pure", ["⟨fun f => ⟨s!\"Subst{(f {}).size}\", some ()⟩⟩"]),
  ("Compiler.LCNF.MonadFVarSubstState Calls.Log .impure", ["⟨fun f => ⟨s!\"Subst{(f {}).size}\", some ()⟩⟩"])]

/-- Structures whose fields nothing holds to one another: a program can write any value of them, sizes that are not
the sizes, keys in no order, elements in the wrong bucket. -/
def bare : List Name := [``Std.DHashMap.Raw, ``Std.HashMap.Raw, ``Std.HashSet.Raw, ``Std.DHashMap.Internal.AssocList, ``Std.DTreeMap.Raw,
  ``Std.TreeMap.Raw, ``Std.TreeSet.Raw, ``Std.DTreeMap.Internal.Impl, ``PersistentArray, ``PersistentArrayNode, ``PersistentHashMap,
  ``PersistentHashMap.Node, ``PersistentHashMap.Entry, ``PersistentHashSet]

/-- What a decoder gets: what the encoder of its result makes, whole and damaged. -/
def damage : List (String × List String) := [
  ("Json → Json", ["id", "id", "id",
    "fun j => match j with | .obj m => .mkObj (m.toList.drop 1) | .arr a => .arr a.pop | .str s => .str (s ++ \"x\") | j => .arr #[j]",
    "fun j => match j with | .obj m => .mkObj m.toList.dropLast | .str _ => .null | .num n => .str (toString n) | j => j",
    "fun j => match j with | .obj m => .mkObj ((\"unknown\", .null) :: m.toList) | .arr a => .arr (a.push .null) | j => .mkObj [(\"x\", j)]",
    "fun j => match j with | .obj m => .mkObj (m.toList.map fun (k, _) => (k, .null)) | .arr a => .arr (a.map fun _ => .null) | _ => .null",
    "fun j => match j with | .obj m => .mkObj (m.toList.map fun (k, v) => (k, .arr #[v])) | .arr a => .arr (a.map fun v => .arr #[v]) | j => j",
    "fun j => match j with | .obj m => .mkObj (m.toList.map fun (k, _) => (k, .num ⟨-15, 1⟩)) | .num n => .num ⟨n.mantissa, n.exponent + 1⟩ | j => j"]),
  ("String → String", ["id", "id", "(· ++ \"x\")", "(\" \" ++ ·)", "(\"-\" ++ ·)", "(\"0\" ++ ·)", "fun s => String.ofList (s.toList.drop 1)",
    "fun s => s ++ s", "fun s => String.ofList s.toList.dropLast"])]

/-- What a field of a constructor is to one who shows it. -/
inductive Field where
  /-- A proof or a type: there is nothing when the program runs. -/
  | nothing
  /-- A value of `type`, the object `at_`. Where the type speaks of fields before it, it has `field`s in their place;
  `needs`: each one's place, and which object it is. -/
  | value (type : Expr) (at_ : Nat) (needs : Array (Nat × Nat))
  | notShown (what : String)
  deriving Inhabited

/-- What takes a value of a type apart (its constructor's index, and the fields that are objects), and each constructor's
fields. -/
abbrev Viewer := (Any → Nat × Array Any) × Array (Name × Array Field)

/-- How a term's value is made, each time anew: a number or a text is one already, `code` is what a term compiled to as a whole, and `app` is a
function's closure on such values, so that no more than one compilation is needed for all terms that begin with that function. -/
inductive Made where
  | value (x : Any)
  | code (f : Unit → Any)
  | app (f : Any) (args : Array Made)
  deriving Inhabited

/-- What's found once and used again: whatever happens in a call, and whatever an action changes, it stays. -/
structure Found where
  /-- what a decoder gets, by its argument's type and its result's -/
  encoded : Std.HashMap (ExprStructEq × ExprStructEq) (Array Expr) := {}
  /-- what gives the elements of an iterator, by its type, and their list's type -/
  lists : Std.HashMap Expr (Option ((Any → Any) × Expr)) := {}
  /-- those of `operations` that are terms, once a simproc is called -/
  operations? : Option (Array Expr) := none
  /-- a type's values, by how deep their constructors go: another order of calls finds the same ones -/
  values : Std.HashMap (ExprStructEq × Nat × Bool) (Array Expr) := {}
  made : Std.HashMap Expr Made := {}
  /-- functions of the values among a function's arguments, compiled -/
  heads : Std.HashMap Expr Any := {}
  /-- a type's normal form, whether it's a proposition, its instance, and its constructors with their types -/
  norms : Std.HashMap Expr Expr := {}
  props : Std.HashMap Expr Bool := {}
  insts : Std.HashMap Expr (Option Expr) := {}
  ctors : Std.HashMap Expr (Array (Expr × Expr)) := {}
  /-- whether it's a class, and what kind of action it is -/
  classes : Std.HashMap Expr Bool := {}
  actions : Std.HashMap Expr (Option Expr) := {}
  /-- which entry of a list of types with their values is that of a type -/
  entries : Std.HashMap (Nat × Expr) (Option Nat) := {}
  -- (by its variables' names too)
  texts : Std.HashMap ExprStructEq String := {}
  shows : Std.HashMap Expr (Option (Any → String)) := {}
  views : Std.HashMap Expr (Option Viewer) := {}
  /-- which types hold something whose instance says less than it's made of (`saysLess`, `bare`) -/
  hidden : Std.HashMap Name Bool := {}
  truths : Std.HashMap Expr (Option Bool) := {}
  deriving Inhabited

initialize found : IO.Ref Found ← IO.mkRef {}

structure State where
  /-- whether the function's result is an action: a bound variable outside its binder is no term to act on -/
  acts : Bool := false
  /-- whether it's a function of the compiler for impure code, which runs in that phase alone -/
  impure : Bool := false
  /-- whether every number of a value written by hand is 0 -/
  zeros : Bool := false
  /-- whether the call's terms are deep (`deep`): then no instance shows what has terms in it -/
  deep : Bool := false
  /-- whether the function is one of 4.37's Markdown parser: then a text is one of `Markdown.texts` -/
  markdown : Bool := false
  /-- the number whose neighbours the numbers of this call are (`close`) -/
  limit : Nat := 0
  /-- how many parts the arguments of this call have so far -/
  parts : Nat := 0
  /-- the keys of the maps among them, by their types -/
  keys : Std.HashMap Expr (Array Expr) := {}
  /-- structures that couldn't be written by hand, as a condition among their fields failed -/
  given : Std.HashMap Name Nat := {}
  /-- what of this function's answers isn't shown, as far as it has been said -/
  inPart : Array String := #[]
  /-- why functions were left out -/
  missing : Std.HashMap String Nat := {}

structure Ctx where
  /-- What a type parameter may be: the run's type, and others for a function whose instances it lacks. -/
  types : Array Expr
  /-- What a parameter that takes a type to a type may be. -/
  functors : Array Expr
  table : Array (Expr × Array Expr)
  /-- `sized`: functions of the size -/
  sized : Array (Expr × Array Expr)
  deep : Array (Expr × Array Expr)
  damage : Array (Expr × Array Expr)
  lawless : Array (Expr × Array Expr)
  /-- how a function is called of which its type says too little (`waysOf`) -/
  ways : NameMap (Array Expr × String)
  /-- whether the functions were called for another type before -/
  again : Bool
  /-- whether every number is `near` one limit: then there are no other kinds of calls -/
  near : Bool
  /-- whether every call has values written by hand, small and of all lengths: then there are no other kinds of calls -/
  hand : Bool
  /-- whether the numbers of a call are neighbours: what a port cuts to fit a word shows where two that are cut alike meet in one call -/
  close : Bool
  /-- whether each call is made twice, by the port and by Lean's code of it (see `CALLS`) -/
  byCode : Bool
  /-- whether both answers are written where they are the same, too -/
  whole : Bool
  /-- whether Lean's code is asked in the function's place, too -/
  alone : Bool
  /-- whether a number that a later argument's type speaks of (a bound, a width) is `near` the limit too, and near the number before it -/
  wide : Bool

abbrev M := ReaderT Ctx (StateRefT State MetaM)

/-- The monads whose actions this program runs: Lean's own, whose steps are no input or output. -/
def monads : List Name := [``CoreM, ``MetaM, ``Term.TermElabM, ``Tactic.TacticM, ``Command.CommandElabM, ``MacroM, ``Meta.Simp.SimpM, ``Meta.Sym.SymM,
  ``Meta.Sym.Simp.SimpM, ``Meta.Sym.DSimp.DSimpM, ``Meta.Grind.GrindM, ``Meta.Grind.GoalM, ``Tactic.Grind.GrindTacticM, ``Elab.Do.DoElabM,
  ``PrettyPrinter.Delaborator.DelabM, ``PrettyPrinter.FormatterM, ``PrettyPrinter.ParenthesizerM]

/-- `t`, unfolded until it is an action of one of `monads`, or of one with a context or a state above it; `none`: it
is none. -/
partial def action? (t : Expr) (fuel : Nat := 16) : MetaM (Option Expr) := do
  let t := t.consumeMData
  let some c := t.getAppFn.constName? | return none
  let args := t.getAppArgs
  if monads.contains c && args.size == 1 then return some t
  match c, args with
  | ``ReaderT, #[_, m, a] | ``StateRefT', #[_, _, m, a] => return (← action? (.app m a) fuel).map fun _ => t
  | _, _ =>
    if fuel == 0 then return none
    if t.hasMVar || t.hasFVar then unfolded t else
    if let some a? := (← found.get).actions[t]? then return a?
    let a? ← unfolded t
    found.modify fun s => { s with actions := s.actions.insert t a? }
    return a?
where
  unfolded (t : Expr) : MetaM (Option Expr) := do
    let some t ← withTransparency .default (unfoldDefinition? t) | return none
    action? t.headBeta (fuel - 1)

/-- How many parameters a function of type `t` has: the context and the state of an action are none. -/
partial def arity (t : Expr) : MetaM Nat := do
  if (← action? t).isSome then return 0
  let .forallE n d b bi ← whnfForall t | return 0
  withLocalDecl n bi d fun x => return (← arity (b.instantiate1 x)) + 1

/-- `s` with the numbers of generated names counted from the first one in it: another way to the same term may
have made more names. -/
def renumber (s : String) : String := Id.run do
  let mut s := s
  for mark in ["_uniq ", "_uniq.", "?m.", "?u.", "_fvar.", "_hyg.", "_mvar.", "_lctx.", "tid := ", "_hygCtx."] do
    let first :: rest := s.splitOn mark | continue
    let mut out := first
    let mut seen : Std.HashMap String Nat := {}
    for part in rest do
      let n := (part.takeWhile fun c => c.isDigit || c == '.').toString
      if n.isEmpty then out := out ++ mark ++ part else
        unless seen.contains n do seen := seen.insert n seen.size
        out := out ++ mark ++ toString (seen.getD n 0) ++ (part.drop n.length).toString
    s := out
  return s

/-- `act` among `variables`, with `goals`, from a state that nothing done before has a part in: which names, macro
scopes and metavariables this program took by then is not what is compared. -/
def among {α : Type} (act : MetaM α) : MetaM α := do
  let { exprs, start?, .. } ← (given.get : BaseIO _)
  if let some (env, auxDeclNGen) := start? then modifyThe Core.State ({ · with env, auxDeclNGen })
  modifyThe Core.State fun s => { s with ngen := {}, auxDeclNGen := { s.auxDeclNGen with idx := 1 }, nextMacroScope := 1000, infoState := {}, traceState := {}, messages := {}, cache := {} }
  let empty := (({} : MetavarContext).addExprMVarDecl ⟨`m⟩ .anonymous variables #[] (mkConst ``Nat)).addLevelMVarDecl ⟨`m⟩
  let mctx := goals.foldl (init := empty) fun m (n, t) => m.addExprMVarDecl ⟨n⟩ n variables #[] (exprs.getD t default) .syntheticOpaque
  set ({ mctx } : Meta.State)
  withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with currMacroScope := 999 }) <| withLCtx variables #[] act

/-- The directory of the Lean that runs this. -/
def toolchain : MetaM String := do
  let lean ← (IO.appPath : IO _)
  return ((lean.parent.bind (·.parent)).getD lean).toString

/-- `value`, compiled and run. -/
unsafe def eval (value : Expr) : M Any :=
  withOptions (fun o => (o.setBool `compiler.extract_closed false).setBool `linter.all false) do
    evalExprCore Any value (fun _ => pure ()) (safety := .unsafe) (checkMeta := false)

def closed (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let e := e.replaceLevel fun | .mvar _ => some .zero | _ => none
  return e

/-- Whether a type without variables is a proposition. -/
def isProp' (t : Expr) : MetaM Bool := do
  if t.hasMVar || t.hasFVar then return ← isProp t
  if let some b := (← found.get).props[t]? then return b
  let b ← isProp t
  found.modify fun s => { s with props := s.props.insert t b }
  return b

/-- The instance of the class `t`, if there is one. -/
def instance? (t : Expr) : MetaM (Option Expr) := do
  let make := return match ← trySynthInstance t with | .some i => some i | _ => none
  if t.hasMVar || t.hasFVar then return ← make
  if let some i := (← found.get).insts[t]? then return i
  let i ← make
  found.modify fun s => { s with insts := s.insts.insert t i }
  return i

/-- Whether `t` is a class. -/
def isClass' (t : Expr) : MetaM Bool := do
  if t.hasMVar || t.hasFVar then return (← isClass? t).isSome
  if let some b := (← found.get).classes[t]? then return b
  let b := (← isClass? t).isSome
  found.modify fun s => { s with classes := s.classes.insert t b }
  return b

/-- The values that the list `l` has for the type `t`; `which`: the list's number. -/
def entry? (which : Nat) (l : Array (Expr × Array Expr)) (t : Expr) : MetaM (Option (Array Expr)) := do
  let find := l.findIdxM? fun (ty, _) => withReducible (isDefEq ty t)
  let i? ← if t.hasMVar || t.hasFVar then find else match (← found.get).entries[(which, t)]? with
    | some i? => pure i?
    | none => do
      let i? ← find
      found.modify fun s => { s with entries := s.entries.insert (which, t) i? }
      pure i?
  return i?.map fun i => l[i]!.2

/-- `whnfR t`. -/
def norm (t : Expr) : MetaM Expr := do
  if t.hasMVar || t.hasFVar then return ← whnfR t
  if let some n := (← found.get).norms[t]? then return n
  let n ← whnfR t
  found.modify fun s => { s with norms := s.norms.insert t n }
  return n

/-- `f x₁ … xₖ` as a function of those of its arguments that are values, and which they are; none where one stands in another's type that is
no value, or where there is none. -/
def abstracted (f : Expr) (args : Array Expr) : MetaM (Option (Expr × Array Nat)) := do
  let rec go (i : Nat) (ty : Expr) (stand xs : Array Expr) (of : Array Nat) : MetaM (Option (Expr × Array Nat)) := do
    if h : i < args.size then
      let ty ← if ty.isForall then pure ty else whnf ty
      unless ty.isForall do return none
      let a := ty.bindingDomain!.headBeta
      let next (s : Expr) := ty.bindingBody!.instantiate1 s
      if ← isProp' a then
        let s := mkApp (mkConst ``proof) a
        return ← go (i + 1) (next s) (stand.push s) xs of
      if ty.bindingInfo!.isInstImplicit || (← isClass' a) || (← isTypeFormerType a) then
        if a.hasFVar then return none
        return ← go (i + 1) (next args[i]) (stand.push args[i]) xs of
      withLocalDeclD (.num `x i) a fun x => go (i + 1) (next x) (stand.push x) (xs.push x) (of.push i)
    else
      if xs.isEmpty then return none
      return some (← mkLambdaFVars xs (mkAppN f stand), of)
  go 0 (← inferType f) #[] #[] #[]

unsafe def made (e : Expr) : M Made := do
  match e with
  | .lit (.natVal n) => return .value (unsafeCast n)
  | .lit (.strVal s) => return .value (unsafeCast s)
  | _ => pure ()
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let (.const ``Nat _, .lit (.natVal n)) := (e.getArg! 0, e.getArg! 1) then return .value (unsafeCast n)
  if let some m := (← found.get).made[e]? then return m
  let parts ← if e.isApp && e.getAppFn.isConst then try abstracted e.getAppFn e.getAppArgs catch _ => pure none else pure none
  let m ← match parts with
    | some (f, of) => do
      let f ← match (← found.get).heads[f]? with
        | some v => pure v
        | none => do
          let v ← eval f
          found.modify fun s => { s with heads := s.heads.insert f v }
          pure v
      let args := e.getAppArgs
      pure (.app f (← of.mapM fun i => made args[i]!))
    | none => pure (.code (unsafeCast (← eval (.lam `u (mkConst ``Unit) e .default))))
  found.modify fun s => { s with made := s.made.insert e m }
  return m

/-- The value, made now. With `same`, what one term makes at two places is one object, as compiled code has it. -/
unsafe def Made.make (m : Made) (same? : Option (IO.Ref (Std.HashMap USize Any)) := none) : IO Any := do
  match m with
  | .value x => return x
  | .code f => return f ()
  | .app f args =>
    if let some same := same? then
      if let some x := (← same.get)[ptrAddrUnsafe m]? then return x
    let mut r := f
    for a in args do
      let x ← a.make same?
      r := (unsafeCast r : Any → Any) x
    if let some same := same? then same.modify (·.insert (ptrAddrUnsafe m) r)
    return r

/-- A function that makes `e` anew at each call. -/
unsafe def thunk (e : Expr) : M (Unit → Any) := do
  let m ← made e
  return fun _ => match unsafeIO (m.make) with | .ok x => x | .error _ => default

def text (e : Expr) : M String := do
  if let some t := (← found.get).texts[ExprStructEq.mk e]? then return t
  let t := (toString (← ppExpr e)).replace "\n" " "
  found.modify fun s => { s with texts := s.texts.insert ⟨e⟩ t }
  return t

/-- Whether `p` holds, where Lean can decide it. -/
unsafe def holds (p : Expr) : M (Option Bool) := do
  if let some r := (← found.get).truths[p]? then return r
  let r ← try
      match ← trySynthInstance (← mkAppM ``Decidable #[p]) with
      | .some i =>
        let v ← closed (mkApp2 (mkConst ``Decidable.decide) p i)
        let f : Unit → Bool := unsafeCast (← eval (.lam `u (mkConst ``Unit) v .default))
        pure (some (f ()))
      | _ => pure none
    catch _ => pure none
  found.modify fun s => { s with truths := s.truths.insert p r }
  return r


/-- Whether `e`, written out, has more than `n` parts. -/
def big (e : Expr) (n : Nat := 5000) : Bool := ((go e).run n).isNone
where
  go (e : Expr) : StateT Nat Option Unit := do
    let n ← get
    if n == 0 then failure
    set (n - 1)
    match e with
    | .app f a => go f; go a
    | .lam _ d b _ | .forallE _ d b _ => go d; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()

/-- `e` with each of its parts written once, by number (a part that is another object, but equal, its variables' names too, is the same one). -/
def parts (e : Expr) : String :=
  let (last, (_, out)) := (go e).run ({}, #[])
  s!"⟪{"; ".intercalate out.toList}: {last}⟫"
where
  go (e : Expr) : StateM (Std.HashMap ExprStructEq Nat × Array String) String := do
    let own (s : String) : StateM (Std.HashMap ExprStructEq Nat × Array String) String := do
      let n := (← get).2.size
      modify fun (known, out) => (known.insert ⟨e⟩ n, out.push s!"{n} = {s}")
      return s!"#{n}"
    if let some n := (← get).1[ExprStructEq.mk e]? then return s!"#{n}"
    match e with
    | .app f a => own s!"{← go f} {← go a}"
    | .lam n d b i => own s!"fun {n} {repr i} {← go d}, {← go b}"
    | .forallE n d b i => own s!"∀ {n} {repr i} {← go d}, {← go b}"
    | .letE n t v b nondep => own s!"let {n} {nondep} {← go t} {← go v}, {← go b}"
    | .mdata d b => own s!"mdata {raw d} {← go b}"
    | .proj s i b => own s!"{s}.{i} {← go b}"
    | e => own s!"{e.ctorName} {e}"

def bigLevel (l : Level) (n : Nat := 1000) : Bool := ((go l).run n).isNone
where
  go (l : Level) : StateT Nat Option Unit := do
    let n ← get
    if n == 0 then failure
    set (n - 1)
    match l with
    | .succ l => go l
    | .max a b | .imax a b => go a; go b
    | _ => pure ()

/-- A number as text: a long one by its size and what it leaves modulo two primes, since Lean's digits of it take seconds. -/
def shortNat (n : Nat) : String :=
  if n.log2 < 4096 then toString n else s!"⟨{n.log2 + 1} bits, {n % 18446744073709551557}, {n % 618970019642690137449562111}⟩"

def shortInt : Int → String
  | .ofNat n => shortNat n
  | .negSucc n => s!"-{shortNat (n + 1)}"

def shortReprNat : Repr Nat := ⟨fun n _ => .text (shortNat n)⟩
def shortReprInt : Repr Int := ⟨fun i p => if i < 0 then Repr.addAppParen (.text (shortInt i)) p else .text (shortInt i)⟩
def shortToStringNat : ToString Nat := ⟨shortNat⟩
def shortToStringInt : ToString Int := ⟨shortInt⟩

/-- `i` with these in place of the library's instances. -/
def shortened (i : Expr) : MetaM Expr := do
  let mut i := i
  for (cls, t, own) in [(``Repr, ``Nat, ``shortReprNat), (``Repr, ``Int, ``shortReprInt), (``ToString, ``Nat, ``shortToStringNat), (``ToString, ``Int, ``shortToStringInt)] do
    let .some lib ← trySynthInstance (← mkAppM cls #[mkConst t]) | continue
    i := i.replace fun e => if e == lib then some (mkConst own) else none
  return i

/-- What shows a value of `type` through an instance. -/
unsafe def instShower (type : Expr) : M (Option (Any → String)) := do
  let make (cls : Name) (body : Expr → Expr → MetaM Expr) : MetaM (Option Expr) := do
    try
      let c ← mkAppM cls #[type]
      match ← trySynthInstance c with
      | .some i =>
        let i ← shortened i
        withLocalDeclD `x type fun x => do return some (← closed (← mkLambdaFVars #[x] (← body i x)))
      | _ => return none
    catch _ => return none
  try
    let fn ← if type.isConstOf ``Float then
        some <$> withLocalDeclD `x type fun x => do
          mkLambdaFVars #[x] (← mkAppM ``String.append #[← mkAppM ``Float.toString #[x], ← mkAppM ``Nat.repr #[← mkAppM ``UInt64.toNat #[← mkAppM ``Float.toBits #[x]]]])
      else if type.isConstOf ``Float32 then
        some <$> withLocalDeclD `x type fun x => do
          mkLambdaFVars #[x] (← mkAppM ``String.append #[← mkAppM ``Float32.toString #[x], ← mkAppM ``Nat.repr #[← mkAppM ``UInt32.toNat #[← mkAppM ``Float32.toBits #[x]]]])
      else match ← make ``Repr fun i x => do mkAppOptM ``reprStr #[none, some i, some x] with
        | some f => pure (some f)
        | none => match ← make ``ToString fun i x => do mkAppOptM ``toString #[none, some i, some x] with
          | some f => pure (some f)
          | none => make ``ToFormat fun i x => do mkAppM ``Std.Format.pretty #[← mkAppOptM ``format #[none, some i, some x], mkNatLit 100, mkNatLit 0, mkNatLit 0]
    match fn with
    | some f => pure (some (unsafeCast (← eval f) : Any → String))
    | none => pure none
  catch _ => pure none

/-- What runs an iterator of type `t` to its end, and the type of the list that gives. -/
unsafe def lister (t : Expr) : M (Option ((Any → Any) × Expr)) := do
  if let some r := (← found.get).lists[t]? then return r
  let r ← try
      let f ← withLocalDeclD `x t fun x => do mkLambdaFVars #[x] (← mkAppM ``Std.Iter.toList #[x])
      let f ← closed f
      pure (some (unsafeCast (← eval f), (← inferType f).bindingBody!))
    catch _ => pure none
  found.modify fun s => { s with lists := s.lists.insert t r }
  return r

/-- What shows a value of the inductive type `t` by its constructors. -/
unsafe def viewer (t : Expr) : M (Option Viewer) := do
  let some n := t.getAppFn.constName? | return none
  let some (.inductInfo info) := (← getEnv).find? n | return none
  if info.numIndices != 0 || info.isUnsafe then return none
  try
    let params := t.getAppArgs
    let us := t.getAppFn.constLevels!
    let mut ctors := #[]
    let mut minors := #[]
    for c in info.ctors do
      let cty ← whnf (← inferType (mkAppN (mkConst c us) params))
      let (fields, minor) ← forallTelescopeReducing cty fun xs _ => do
        let mut fields := #[]
        let mut parts := #[]
        -- what stands for each field in the types after it, and where the objects among them are
        let mut stand := #[]
        let mut needs := #[]
        for x in xs do
          let own ← inferType x
          let before := xs.extract 0 stand.size
          let speaks := before.any fun y => own.containsFVar y.fvarId!
          let ty := own.replaceFVars before stand
          let after ← (xs.extract (stand.size + 1) xs.size).anyM fun y => return (← inferType y).containsFVar x.fvarId!
          if ← isProp ty then
            fields := fields.push .nothing
            stand := stand.push (.app (mkConst ``proof) ty)
          else if ← isType x then
            fields := fields.push .nothing
            stand := stand.push x
          else if ty.hasFVar then
            -- (the type is a field itself, or made of one)
            fields := fields.push (.notShown "a value whose type is a field")
            stand := stand.push x
          else
            let instance? := (← isClass? ty).isSome
            fields := fields.push (if instance? then .notShown "an instance" else .value ty parts.size (if speaks then needs else #[]))
            if after then
              let place ← fieldValues.modifyGet fun vs => (vs.size, vs.push 0)
              let some' := .app (mkConst ``proof) (.app (mkConst ``Nonempty [.succ .zero]) ty)
              needs := needs.push (place, parts.size)
              stand := stand.push (mkApp3 (mkConst ``field) ty some' (mkRawNatLit place))
            else stand := stand.push x
            if after || !instance? then
              parts := parts.push (mkApp3 (mkConst ``unsafeCast [.succ .zero, .succ .zero]) own (mkConst ``Nat) x)
        let arr ← mkListLit (mkConst ``Nat) parts.toList
        let v := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkApp (mkConst ``Array [.zero]) (mkConst ``Nat)) (mkRawNatLit ctors.size) (mkApp2 (mkConst ``List.toArray [.zero]) (mkConst ``Nat) arr)
        return (fields, ← mkLambdaFVars xs v)
      ctors := ctors.push (c, fields)
      minors := minors.push minor
    let f ← withLocalDeclD `x t fun x => do
      let motive ← mkLambdaFVars #[x] (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkApp (mkConst ``Array [.zero]) (mkConst ``Nat)))
      mkLambdaFVars #[x] (mkAppN (mkConst (mkCasesOnName n) ((.succ .zero) :: us)) (params ++ #[motive, x] ++ minors))
    let g : Any → Nat × Array Any := unsafeCast (← eval (← closed f))
    return some (g, ctors)
  catch _ => return none

/-- Types whose `Repr` or `ToString` says less than a value is made of: a layout as its text, a piece of a text or of an array without its
place, a listing of a program, an error's sentence. -/
def saysLess : List Name := [`Std.Format, `Substring.Raw, `String.Slice, `Subarray, `ListSlice, `Std.Slice, `Std.Slice.Internal.SubarrayData, `String.Legacy.Iterator, `IO.Error,
  `Lean.Import, `Lean.JsonNumber, `Lean.IR.Decl, `Lean.IR.FnBody, `Lean.IR.Expr, `Lean.IR.Arg, `Lean.IR.IRType, `Lean.IR.Param, `Lean.IR.CtorInfo, `Lean.IR.LitVal,
  `Lean.Parser.FirstTokens, `Lean.Parser.Error, `Lean.DataValue, `Lean.KVMap]

/-- Does a type hold one of those, at any depth? (A term has its own way to be shown, and an environment and the like none.) -/
partial def hidesConst (c : Name) : M Bool := do
  if saysLess.contains c || bare.contains c then return true
  if [``Expr, ``Level, ``Name, ``Environment, ``LocalContext, ``MetavarContext, ``MessageData].contains c then return false
  if let some b := (← found.get).hidden[c]? then return b
  found.modify fun s => { s with hidden := s.hidden.insert c false }
  let env ← getEnv
  let b ← match env.find? c with
    | some (.inductInfo v) => v.ctors.anyM fun k => do
      let some k := env.find? k | return false
      k.type.getUsedConstants.anyM hidesConst
    | some (.defnInfo d) => if d.type.getForallBody.isSort then d.value.getUsedConstants.anyM hidesConst else pure false
    | _ => pure false
  found.modify fun s => { s with hidden := s.hidden.insert c b }
  return b

/-- A message without the contexts in it (an environment, the known metavariables). -/
partial def plain : MessageData → MessageData
  | .withContext _ m | .withNamingContext _ m => plain m
  | .nest n m => .nest n (plain m)
  | .group m => .group (plain m)
  | .compose a b => .compose (plain a) (plain b)
  | .tagged n m => .tagged n (plain m)
  | .trace d m ms => .trace d (plain m) (ms.map plain)
  | m => m

/-- Where `s` stands, and what it is. -/
def placeText (s : Syntax) : String :=
  s!"{(s.getPos?.map (·.byteIdx), s.getTailPos?.map (·.byteIdx))} {s}"

/-- A local context as text. -/
def contextText (mctx : MetavarContext) (l : LocalContext) : String := Id.run do
  let shown (e : Expr) := let e := (instantiateMVarsCore mctx e).1; if big e then parts e else toString e
  let mut out := #[]
  for d in l do
    out := out.push s!"{d.fvarId.name} {d.userName} {repr d.binderInfo} {repr d.kind} : {shown d.type}{if d.isLet (allowNondep := true) then s!" := {shown (d.value (allowNondep := true))}" else ""}"
  return toString out

/-- What is known of the metavariables that were there before an action, where it isn't what it was: a goal's value, type, hypotheses, kind and
name. How many others were made, and what they're called, is not said, nor what is in the caches. -/
def metaText (s : Meta.State) (old : MetavarContext) : String := Id.run do
  let mctx := s.mctx
  let shown (e : Expr) := let e := (instantiateMVarsCore mctx e).1; if big e then parts e else toString e
  let mut out := #[]
  if mctx.depth != old.depth then out := out.push s!"depth {mctx.depth}"
  for n in goals.map (·.1) ++ [`m] do
    let some d := mctx.findDecl? ⟨n⟩ | out := out.push s!"no {n}"
    let some d' := old.findDecl? ⟨n⟩ | continue
    if let some v := mctx.getExprAssignmentCore? ⟨n⟩ then out := out.push s!"{n} := {shown v}"
    if let some v := mctx.getDelayedMVarAssignmentCore? ⟨n⟩ then out := out.push s!"{n} later := {v.fvars.map shown} {shown (.mvar v.mvarIdPending)}"
    if d.userName != d'.userName then out := out.push s!"{n} is called {d.userName}"
    unless d.type == d'.type || shown d.type == toString d'.type do out := out.push s!"{n} : {shown d.type}"
    let c := contextText mctx d.lctx
    unless c == contextText old d'.lctx do out := out.push s!"{n} among {c}"
    unless d.localInstances.size == d'.localInstances.size do out := out.push s!"{n} with the instances {d.localInstances.map fun i => (i.className, shown i.fvar)}"
    unless toString (repr d.kind) == toString (repr d'.kind) do out := out.push s!"{n} is {repr d.kind}"
  if let some l := mctx.lAssignment.find? ⟨`m⟩ then out := out.push s!"level m := {l}"
  unless s.postponed.isEmpty do out := out.push s!"postponed {s.postponed.toList.map fun p => (p.lhs, p.rhs)}"
  unless s.zetaDeltaFVarIds.isEmpty do out := out.push s!"unfolded {s.zetaDeltaFVarIds.toList.map fun x => (x : FVarId).name}"
  return "; ".intercalate out.toList

/-- What the metavariables are that `said` names, of those that an action made: each one's type, hypotheses, kind and name, in the order in which it
names them, and then those that these name. -/
def madeText (mctx : MetavarContext) (said : String) : String := Id.run do
  let shown (e : Expr) := let e := (instantiateMVarsCore mctx e).1; if big e then parts e else toString e
  let named (s : String) : List Nat := (s.splitOn "_uniq").tail.filterMap fun part => ((part.drop 1).takeWhile Char.isDigit).toString.toNat?
  let mut out := ""
  let mut todo := named said
  let mut seen : Std.HashSet Nat := {}
  for _ in [:2000] do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some d := mctx.findDecl? ⟨.num `_uniq n⟩ | continue
    let text := s!"; ?_uniq.{n} {d.userName} : {shown d.type} among {contextText mctx d.lctx} {repr d.kind}"
    out := out ++ text
    if seen.size < 100 then todo := todo ++ named text
  return out

def infoText (i : Info) : String :=
  let names (gs : List MVarId) := gs.map fun g => g.name
  let shown (e : Expr) := if big e then parts e else toString e
  let what := match i with
    | .ofTermInfo i => s!"a term by {i.elaborator}: {shown i.expr} {i.isBinder}, expected: {i.expectedType?.map shown}"
    | .ofTacticInfo i => s!"a tactic by {i.elaborator}: {names i.goalsBefore} {names i.goalsAfter}"
    | .ofCommandInfo i => s!"a command by {i.elaborator}"
    | .ofMacroExpansionInfo i => s!"a macro: {i.output}"
    | .ofCompletionInfo _ => "a completion"
    | .ofFieldInfo i => s!"a field: {i.projName} {i.fieldName}"
    | .ofOptionInfo i => s!"an option: {i.optionName}"
    | .ofFVarAliasInfo i => s!"another name: {i.userName} {i.id.name} {i.baseId.name}"
    | _ => "other"
  s!"{what} {placeText i.stx}"
partial def treeText : InfoTree → String
  | .context _ t => s!"in: {treeText t}"
  | .node i cs => s!"{infoText i}[{", ".intercalate (cs.toList.map treeText)}]"
  | .hole g => s!"?{g.name}"

/-- What's in `s` that isn't in `old`: the environment, the information for an editor, traces, and which auxiliary name comes next. Which other
names come next isn't said, nor what is in the caches. (The messages are said elsewhere.) -/
unsafe def coreText (s old : Core.State) : BaseIO String := do
  let mut out := #[]
  let env ← statesOf s.env old.env
  unless env.isEmpty do out := out.push s!"the environment{env}"
  unless s.infoState.trees.isEmpty do out := out.push s!"trees {s.infoState.trees.toList.map treeText}"
  unless s.infoState.assignment.isEmpty do out := out.push s!"{s.infoState.assignment.toList.length} holes"
  unless s.infoState.enabled do out := out.push "no more trees"
  unless s.traceState.traces.isEmpty do
    out := out.push s!"traces {← s.traceState.traces.toList.mapM fun t => return s!"{← t.msg.toString} at {placeText t.ref}"}"
  unless raw s.auxDeclNGen == raw old.auxDeclNGen do out := out.push s!"the next name {raw s.auxDeclNGen}"
  unless s.snapshotTasks.size == old.snapshotTasks.size do out := out.push s!"{s.snapshotTasks.size - old.snapshotTasks.size} tasks"
  return "; ".intercalate out.toList

unsafe def termText (s : Term.State) : String := Id.run do
  let mut out := #[]
  unless s.levelNames.isEmpty do out := out.push s!"levels {s.levelNames}"
  unless s.pendingMVars.isEmpty do
    out := out.push s!"pending {s.pendingMVars.map fun g => match s.syntheticMVars.get? g with
      | some (d : Term.SyntheticMVarDecl) => s!"{g.name} {((raw d.kind).takeWhile (· != '(')).toString} {d.stx}"
      | none => s!"{g.name}"}"
  unless s.mvarErrorInfos.isEmpty do out := out.push s!"to report {s.mvarErrorInfos.map fun i => (i.mvarId.name, i.ref)}"
  unless s.levelMVarErrorInfos.isEmpty do out := out.push s!"levels to report {s.levelMVarErrorInfos.map (·.ref)}"
  unless s.letRecsToLift.isEmpty do out := out.push s!"to lift {s.letRecsToLift.map fun r => (r.declName, r.fvarId.name)}"
  return "; ".intercalate out.toList

def scopeText (s : Command.Scope) : String :=
  s!"{s.header} {s.opts} {s.currNamespace} {s.openDecls} {s.levelNames} {s.varDecls} {s.varUIds.size} {s.includedVars} {s.omittedVars} {s.isNoncomputable} {s.isPublic} {s.isMeta} {s.attrs}"

unsafe def commandText (s old : Command.State) : String := Id.run do
  let mut out := #[]
  let scopes := s.scopes.map scopeText
  unless scopes == old.scopes.map scopeText do out := out.push s!"scopes {scopes}"
  unless s.maxRecDepth == old.maxRecDepth do out := out.push s!"maxRecDepth {s.maxRecDepth}"
  unless s.usedQuotCtxts.isEmpty do out := out.push s!"quotation contexts {s.usedQuotCtxts.toList}"
  return "; ".intercalate out.toList

/-- What has a hash by its address, or by those of its parts. -/
def byAddress : List Name := [`Lean.Meta.Sym.ExprPtr, `Lean.Meta.Grind.ExprPtr, `Lean.Meta.Sym.AlphaKey, `Lean.Meta.Grind.CongrKey,
  `Lean.Meta.Grind.CongrTheoremCacheKey, `Lean.Meta.Grind.EMatchTheoremPtr, `Lean.Meta.Grind.PreInstance, `Lean.Meta.Sym.LiftLet.EnvPtr]
/-- Whether an address says where a key of type `t` stands in a table. -/
def goesByAddress (t : Expr) : Bool := (t.find? fun t => t.constName?.any fun n => byAddress.contains (privateToUserName n)).isSome
/-- `n` places without anything in them, of the type `a` of a map's node's places (`PersistentHashMap.Entry`). -/
def free (a : Expr) (n : Nat) : Array Expr := .replicate n (mkAppN (mkConst ``PersistentHashMap.Entry.null a.getAppFn.constLevels!) a.getAppArgs)

elab "solvers%" : term => do
  let all := (← getEnv).constants.map₁.fold (init := #[]) fun out n c => if c.type.isAppOfArity ``Grind.SolverExtension 1 then out.push n else out
  return toExpr (all.qsort Name.lt)
/-- `grind`'s solvers, each with a state of its own in the goal, under a number. -/
def solvers : Array Name := solvers%

/-- The fields of `new`, a structure of type `t`, and of those among them that are structures too, whose objects aren't the ones of `old`: each
one's name, type, old value and new one. -/
unsafe def newIn (t : Expr) (old new : Any) (deep : Nat := 4) : M (Array (Name × Expr × Any × Any)) := withTransparency .default do
  let whole := #[(Name.anonymous, t, old, new)]
  let some s := (← whnfR t).getAppFn.constName? | return whole
  -- (only `grind`'s own: a map's inside goes by the addresses of its keys)
  if deep == 0 || !(`Lean.Meta.Grind).isPrefixOf (privateToUserName s) || !isStructure (← getEnv) s then return whole
  let t ← whnfR t
  let some (g, ctors) := (← viewer t) | return whole
  let ((_, a), (_, b)) := (g old, g new)
  let mut out := #[]
  for (n, f) in (getStructureFields (← getEnv) s).zip ctors[0]!.2 do
    match f with
    | .value ty i needs =>
      let (x, y) := (a[i]!, b[i]!)
      if ptrAddrUnsafe x == ptrAddrUnsafe y then continue
      -- (its type speaks of fields before it: those of `new`)
      for (place, j) in needs do fieldValues.modify (·.set! place b[j]!)
      for (n', v) in ← newIn ty x y (deep - 1) do out := out.push (n ++ n', v)
    | .notShown what => notShown what
    | .nothing => pure ()
  return out

/-- How deep an answer is shown. -/
def whole : Nat := 150

/-- How many elements of a list are shown each by itself. -/
def shownEach : Nat := 3000

/-- A value of `type` as text: by its instance, else by its constructors, `fuel` deep. -/
unsafe def showIt (few : Expr → Nat → M (Array Expr)) (type : Expr) (x : Any) (fuel : Nat := whole) : M String := do
  let showIt (t : Expr) (x : Any) (fuel : Nat) := showIt few t x fuel
  let each (a : Expr) (left : String) (xs : Array Any) : M String := do
    let mut out := #[]
    for y in xs[0...shownEach] do out := out.push (← showIt a y (fuel - 1))
    if xs.size ≤ shownEach then return s!"{left}{", ".intercalate out.toList}]"
    -- (the others as they lie in memory)
    let mut rest : UInt64 := 7
    for y in xs[shownEach...200000] do rest := mixHash rest (hash (raw y))
    if xs.size > 200000 then notShown "what is behind 200000 elements"
    return s!"{left}{", ".intercalate out.toList}… {xs.size} {rest}]"
  if fuel == 0 then
    -- (from here on as it lies in memory)
    discard leftOut
    let deep := hash (raw x)
    let left ← leftOut
    if left &&& 1 != 0 then notShown s!"more than 200000 parts deeper than {whole}"
    if left &&& 2 != 0 then notShown s!"a function deeper than {whole}"
    return s!"…{deep}"
  let type ← instantiateMVars type
  if let some t ← action? type then
    -- an action: what it gives or throws and what it logs, run from the same state each time
    let a := t.appArg!
    let ctx ← read
    let state ← get
    -- (an error, by the parts of its message where one process has both sides)
    -- (what it leaves behind, each of its states by itself, whether it throws or not; read before the answer is shown, which may change it)
    let left ← IO.mkRef (#[] : Array String)
    let leave (what s : String) : BaseIO Unit := unless s.isEmpty do left.modify (·.push s!"{what}: {s}")
    let thrown (e : Exception) : MetaM String := do
      let place := placeText e.getRef
      let place := if place == placeText (← getRef) then "" else s!" at {place}"
      unless ctx.byCode do return s!"throws {← e.toMessageData.toString}{place}"
      return s!"throws {← ((showIt (mkConst ``MessageData) (unsafeCast (plain e.toMessageData)) (fuel - 1) : M String).run ctx).run' state}{place}"
    let say (act : MetaM String) : M String := do
      let core ← getThe Core.State
      let known ← getThe Meta.State
      -- (also where the answer can't be shown: the program goes on with its own environment)
      cannot.set none
      try
        let said ← tryCatchRuntimeEx (among act) (fun e => liftM (thrown e))
        if let some why := ← cannot.get then throwError why
        let logged ← (← getThe Core.State).messages.toList.mapM fun m => do
          -- (its text says a place only of an error or a warning)
          let kind := if m.data.kind.isAnonymous then "" else s!"[{m.data.kind}] "
          return s!"{kind}{m.pos}-{m.endPos} {← m.toString}"
        let said := "; ".intercalate (", logs ".intercalate (said :: logged) :: (← left.get).toList)
        return renumber (said ++ madeText (← getMCtx) said)
      finally
        set core
        set known
    let ctx ← read
    let run (act : MetaM Any) : M String := do
      let state ← get
      say do
        let core ← getThe Core.State
        let known ← getMCtx
        let v ← try act finally do
          leave "left" (metaText (← getThe Meta.State) known)
          leave "left" (← coreText (← getThe Core.State) core)
        return (← ((showIt a v (fuel - 1) : M String).run ctx).run' state)
    -- a state as text (`grind` unfolds nothing, and a type has to be unfolded to be shown); one that can't be shown is said not to be
    let seen (t : Expr) (x : Any) : MetaM String := withTransparency .default do
      try ((showIt t x (fuel - 1) : M String).run ctx).run' state catch e =>
        if (← cannot.get).isNone then throw e
        cannot.set none
        notShown s!"the state {t}"
        return ""
    let seenField (s n : Name) (v : Any) : MetaM String := do
      let some (_, t) ← fieldType? s (privateToUserName n) | return ""
      seen t v
    -- an elaborator's, with its own state
    let term (x : Term.TermElabM Any) : MetaM Any := Term.TermElabM.run' do try x finally leave "the elaborator's" (termText (← get))
    let tactic (gs : List MVarId) (x : Tactic.TacticM Any) : MetaM Any := term do
      let (v, _) ← (do try x finally leave "goals" (toString ((← Tactic.getUnsolvedGoals).map (·.name))) : Tactic.TacticM Any) { elaborator := .anonymous } |>.run { goals := gs }
      return v
    -- the same on several terms or texts
    let each {α : Type} (xs : List α) (f : α → MetaM String) : MetaM String := do
      let state ← saveState
      let mut out := #[]
      for x in xs do
        state.restore
        out := out.push (← tryCatchRuntimeEx (f x) thrown)
      return "\n; ".intercalate out.toList
    let stxs := syntaxes.map fun (cat, s) => parse cat s
    let first (t : Expr) : M Any := do
      if t.isConstOf ``Compiler.LCNF.CompilerM.Context && (← get).impure then
        return unsafeCast ({ phase := .impure, config := {} } : Compiler.LCNF.CompilerM.Context)
      -- (a listed one, since a default says little; and some defaults have no code)
      for v in ← (do return ((← entry? 0 (← read).table t).getD #[]).extract 0 1) do return (← thunk v) ()
      let own ← try some <$> (do return (← thunk (← closed (← mkDefault t))) ()) catch _ => pure none
      if let some x := own then return x
      let some v := (← few t 1)[0]? | notShowable s!"no value: {t.getAppFn.constName?.getD `other}"
      return (← thunk v) ()
    match t.getAppFn.constName!, t.getAppArgs with
    | ``MetaM, _ => return ← run (unsafeCast x)
    | ``CoreM, _ => return ← run (liftM (unsafeCast x : CoreM Any))
    | ``Term.TermElabM, _ => return ← run (term (unsafeCast x : Term.TermElabM Any))
    | ``Tactic.TacticM, _ => return ← run (tactic (goals.map fun (n, _) => ⟨n⟩) (unsafeCast x : Tactic.TacticM Any))
    | ``Command.CommandElabM, _ => return ← run do
      let ctx : Command.Context := { fileName := "calls", fileMap := ← getFileMap, snap? := none, cancelTk? := none, currMacroScope := 999 }
      let state := { Command.mkState (← getEnv) with nextMacroScope := 1000 }
      let ref ← IO.mkRef state
      let r ← liftM (m := BaseIO) ((unsafeCast x : Command.CommandElabM Any) ctx ref).toBaseIO
      let s ← ref.get
      leave "the command's" (commandText s state)
      modifyThe Core.State fun c => { c with env := s.env, messages := s.messages, infoState := s.infoState, traceState := s.traceState, snapshotTasks := s.snapshotTasks }
      match r with
      | .ok v => return v
      | .error e => throw e
    | ``MacroM, _ =>
      let mut out := #[← run <| term (liftMacroM (unsafeCast x : MacroM Any))]
      for (depth, limit) in [(0, 0), (7, 0), (0, 1), (511, 512), (512, 512), (18446744073709551616, 0), (18446744073709551615, 18446744073709551616)] do
        out := out.push (← run do
          match (unsafeCast x : MacroM Any) (macroAt depth limit 18446744073709551616) default with
          | .ok v _ => return v
          | .error (.error ref e) _ => throwErrorAt ref "macro: {e}"
          | .error .unsupportedSyntax _ => throwError "unsupported syntax")
      return "; ".intercalate out.toList
    | ``Simp.SimpM, _ => return ← run do
      let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
      let act : Simp.SimpM Any := do
        try (unsafeCast x : Simp.SimpM Any) finally
          let s ← getThe Simp.State
          leave "simp's" s!"{s.numSteps} steps, {s.usedTheorems.toArray.map (·.key)}"
      return (← Simp.SimpM.run ctx (k := act)).1
    | ``Sym.SymM, _ => return ← run <| Sym.SymM.run do
      try (unsafeCast x : Sym.SymM Any) finally
        for (n, v) in fields% (← getThe Sym.State) [issues, instanceOverrides, letValue, debug] do leave s!"sym's {n}" (← seenField ``Sym.State n v)
    | ``Sym.Simp.SimpM, _ => return ← run <| Sym.SymM.run <| Sym.Simp.SimpM.run' (unsafeCast x : Sym.Simp.SimpM Any)
    | ``Sym.DSimp.DSimpM, _ => return ← run <| Sym.SymM.run <| Sym.DSimp.DSimpM.run' (unsafeCast x : Sym.DSimp.DSimpM Any)
    | ``Grind.GrindM, _ => return ← run do
      let act : Grind.GrindM Any := do
        -- (what isn't a cache)
        try (unsafeCast x : Grind.GrindM Any) finally
          for (n, v) in fields% (← getThe Grind.State) [lastTag, counters, splitDiags, ematchDiags, instanceMap, hoistedDecls, proofInfos, numBranches] do
            leave s!"grind's {n}" (← seenField ``Grind.State n v)
      Grind.GrindM.run act (← Grind.mkDefaultParams {})
    | ``Grind.GoalM, _ => return ← run do
      let known ← IO.mkRef state
      Grind.GrindM.runAtGoal ⟨`g⟩ (← Grind.mkDefaultParams {}) fun began => do
        let (v, goal) ← (unsafeCast x : Grind.GoalM Any).run began
        -- (what isn't the very object that it began with: it holds the library's theorems, which are megabytes of text)
        let other (what : String) (t : Expr) (old new : Any) : Grind.GrindM Unit := do
          for (n, t, before, x) in ← ((newIn t old new : M _).run ctx).run' (← known.get) do
            -- (the solvers' states come by themselves, below)
            if privateToUserName n matches .str _ "sstates" then continue
            -- (the same made anew is the same)
            let text ← seen t x
            if text.length < 100000 && text == (← seen t before) then continue
            leave s!"{what} {n}" (if text.isEmpty then "other" else text)
        other "the goal's" (mkConst ``Grind.Goal) (unsafeCast began) (unsafeCast goal)
        for n in solvers do
          let some info := (← getEnv).find? n | continue
          let .ok ext := (← getEnv).evalConst (Grind.SolverExtension Any) {} n (checkMeta := false) | continue
          let (some x, some old) := (goal.sstates[private_field% ext id]?, began.sstates[private_field% ext id]?) | continue
          other s!"the goal's {n}:" info.type.appArg! (unsafeCast old) (unsafeCast x)
        return v
    | ``Tactic.Grind.GrindTacticM, _ => return ← run <| tactic [⟨`g⟩] do
      let (v, s) ← Tactic.Grind.GrindTacticM.runAtGoal ⟨`g⟩ (← Grind.mkDefaultParams {}) (unsafeCast x : Tactic.Grind.GrindTacticM Any)
      leave "grind's" s!"{s.goals.map fun g => (g.mvarId.name, g.inconsistent)}"
      return v
    | ``Elab.Do.DoElabM, _ => return ← run <| term do
      (unsafeCast x : Elab.Do.DoElabM Any).run (← Elab.Do.mkContext (some (.app (mkConst ``Option [.zero]) (mkConst ``Nat))))
    | ``PrettyPrinter.Delaborator.DelabM, _ => return ← say do
      let known := (← given.get).exprs
      let state := {}
      each exprs fun e => do
        let (v, infos) ← PrettyPrinter.delabCore (known.getD e default) {} (unsafeCast x : PrettyPrinter.Delaborator.DelabM Any)
        let said ← ((showIt a v (fuel - 1) : M String).run ctx).run' state
        return s!"{said}; at {infos.toList.map fun (p, i) => (p, infoText i)}"
    | ``PrettyPrinter.FormatterM, _ => return ← say <| each stxs fun s => do
      return (← PrettyPrinter.format (do let _ ← (unsafeCast x : PrettyPrinter.FormatterM Any)) s).pretty
    | ``PrettyPrinter.ParenthesizerM, _ => return ← say <| each stxs fun s => do
      return toString (repr (← PrettyPrinter.parenthesize (do let _ ← (unsafeCast x : PrettyPrinter.ParenthesizerM Any)) s))
    | ``ReaderT, #[r, m, a] => return ← showIt (.app m a) ((unsafeCast x : Any → Any) (← first r)) (fuel - 1)
    | _, args =>
      let ref ← IO.mkRef (← first args[1]!)
      let said ← showIt (.app args[2]! args[3]!) ((unsafeCast x : IO.Ref Any → Any) ref) (fuel - 1)
      -- (one that can't be shown is said not to be)
      let state ← try showIt args[1]! (← ref.get) (fuel - 1) catch e =>
        if (← cannot.get).isNone then throw e
        cannot.set none
        notShown "the state of an action"
        pure ""
      return s!"{said}; its state: {state}"
  if type.isConstOf ``Expr then
    let e ← instantiateMVars (unsafeCast x : Expr)
    -- (its text alone doesn't say what an arrow's variable is called, which of two variables of one name was renamed, or where a syntax in a note
    -- stands; a term that an action made has names that count on, and so no hash)
    let acts := (← get).acts
    return if big e then parts e else if acts then s!"{e} {parts e}" else s!"{e}|{e.hash}|{hash (parts e)}"
  if type.isConstOf ``Level && bigLevel (unsafeCast x) then
    let l : Level := unsafeCast x
    return s!"⟪a level: {l.hash} {l.depth}⟫"
  let sh ← if (← get).deep && (type.find? fun t => t.isConstOf ``Expr || t.isConstOf ``Level).isSome then pure none else match (← found.get).shows[type]? with
    | some s => pure s
    -- (what an instance shows of these hides what they are made of)
    | none => do
      let s ← if ← type.getUsedConstants.anyM hidesConst then pure none else instShower type
      found.modify fun s' => { s' with shows := s'.shows.insert type s }
      pure s
  if let some sh := sh then return sh x
  if type.isConstOf ``Environment then
    if type.isConstOf ``Environment then return ← envText (unsafeCast x)
    notShown "an environment"
    return "an environment"
  if type.isAppOfArity ``ShareCommon.State 1 then
    notShown "what is shared"
    return "what is shared"
  -- (their order comes from addresses: what's in them, in the order of its text)
  if [``PersistentHashMap, ``PersistentHashSet, ``Std.HashMap, ``Std.HashSet].any type.getAppFn.isConstOf && goesByAddress type.getAppArgs[0]! then
    let pairs : Array (Any × Any) := match type.getAppFn.constName! with
      | ``PersistentHashMap => (unsafeCast x : PersistentHashMap Any Any).foldl (fun out a b => out.push (a, b)) #[]
      | ``PersistentHashSet => (unsafeCast x : PersistentHashSet Any).fold (fun out a => out.push (a, 0)) #[]
      | ``Std.HashMap => (unsafeCast x : Std.HashMap Any Any).toArray
      | _ => (unsafeCast x : Std.HashSet Any).toArray.map (·, 0)
    let args := type.getAppArgs
    let isMap := type.isAppOf ``PersistentHashMap || type.isAppOf ``Std.HashMap
    let mut out := #[]
    for (a, b) in pairs[0...2000] do
      let v ← if isMap then showIt args[1]! b (fuel - 1) else pure ""
      out := out.push s!"{← showIt args[0]! a (fuel - 1)} ↦ {v}"
    return s!"by address {pairs.size} \{{", ".intercalate (out.qsort (· < ·)).toList}}"
  if type.isConstOf ``Parser.Parser then
    -- what it makes of each text
    let env ← getEnv
    let mut out := #[]
    for t in "" :: "x" :: "0x1F \"a\" 'b' `c 1.5e3" :: "-- a comment\n/- b -/ y" :: "x\n  + y" :: syntaxes.map (·.2) do
      let s := (unsafeCast x : Parser.Parser).fn.run (Parser.mkInputContext t "<input>") { env, options := {} } (Parser.getTokenTable env) (Parser.mkParserState t)
      out := out.push s!"{s.pos} {s.stxStack.toSubarray.toArray.map repr}{(s.errorMsg.map toString).getD ""}"
    return "\n; ".intercalate out.toList
  -- (the elaborator's own: what it keeps from question to question, and how many names it has made)
  if [``Core.State, ``Meta.State, ``Term.State, ``Command.State].any type.isConstOf then
    notShown "a state"
    return "a state"
  if type.isConstOf ``Dynamic then
    -- the type's name, and what's in it where that's a text or a message
    let (n, v) := (unsafeCast x : Name × Any)
    let inner ← if n == ``FormatWithInfos || n == ``MessageData then showIt (mkConst n) v (fuel - 1) else pure ""
    return s!"(Dynamic {n} {inner})"
  -- (any object, which Lean calls a number)
  if type.isConstOf ``NonScalar then
    notShown "an object"
    return "an object"
  let t ← whnf type
  if t != type then
    let s ← showIt t x (fuel - 1)
    return s
  match t.getAppFn.constName?, t.getAppArgs with
  | some ``List, #[a] => return ← each a "[" (unsafeCast x : List Any).toArray
  | some ``Array, #[a] => return ← each a "#[" (unsafeCast x : Array Any)
  -- a class of equal values is one of them
  | some ``Quot, #[a, _] => return ← showIt a x (fuel - 1)
  | some ``Thunk, #[a] => return ← showIt a (unsafeCast (unsafeCast x : Thunk Any).get) (fuel - 1)
  | some ``Task, #[a] => return ← showIt a (unsafeCast (unsafeCast x : Task Any).get) (fuel - 1)
  | some ``Std.Iter, _ => if let some (f, l) ← lister t then return ← showIt l (f x) (fuel - 1)
  -- (its number is the next one of the process)
  | some ``Server.WithRpcRef, #[a] => return s!"(a reference to {← showIt a (unsafeCast (unsafeCast x : Server.WithRpcRef Any).val) (fuel - 1)})"
  | _, _ => pure ()
  if let .forallE _ d r _ := t then
    -- a function: what it gives for some values
    if (d.consumeMData.getAppFn.constName?.map fun n => n matches .str _ "Void") == some true && !r.hasLooseBVars then
      -- what waits for a `Void` is an action: an `ST.Out` is the value itself, an `EST.Out` an `EIO`'s result
      let r ← whnfR r
      match r.getAppFn.constName?, r.getAppArgs with
      | some ``ST.Out, #[_, a] => return ← showIt (mkApp (mkConst ``BaseIO) a) x (fuel - 1)
      | some ``EST.Out, #[e, _, a] => return ← showIt (mkApp2 (mkConst ``EIO) e a) x (fuel - 1)
      | _, _ => pure ()
    if r.hasLooseBVars || (← isClass? d).isSome || (← isProp d) then notShowable "no way to show: function"
    let vs ← few d 3
    if vs.isEmpty then notShowable s!"no value: {d.getAppFn.constName?.getD `other}"
    let mut out := "{"
    for v in vs do
      let a ← thunk v
      out := out ++ s!"{← text v} ↦ {← showIt r ((unsafeCast x : Any → Any) (a ())) (fuel - 1)}; "
    return out ++ "}"
  -- (the state of one of `grind`'s solvers: its type is known by the solver, see `solvers`)
  if t.getAppFn.isProj || (t.getAppFn.constName?.any (← getEnv).isProjectionFn) then
    -- (an answer that's nothing else is shown as it lies in memory: two that aren't shown would be the same)
    if fuel == whole then return raw x
    notShown "an object of a hidden type"
    return "…"
  let v ← match (← found.get).views[t]? with
    | some v => pure v
    | none => do
      let v ← viewer t
      found.modify fun s => { s with views := s.views.insert t v }
      pure v
  let some (g, ctors) := v | do
    -- (what nobody knows a constructor of is shown as the object that it is; a number in it may be an address, which Lean's code tells the second time)
    let shown := raw x
    if (shown.splitOn "F").length > 1 || (shown.splitOn "E").length > 1 then notShown "a function in an object of a type without constructors"
    return s!"(the object {shown})"
  let (ctor, objects) := g x
  let (c, fields) := ctors[ctor]!
  let mut out := s!"({c}"
  for f in fields do
    match f with
    | .nothing => out := out ++ " _"
    | .notShown what =>
      notShown what
      out := out ++ " _"
    | .value ty i needs =>
      if needs.isEmpty then
        out := out ++ " " ++ (← showIt ty objects[i]! (fuel - 1))
      else
        -- (what a field in it shows may be a value of this type again: the places are its own while it is shown)
        let old ← needs.mapM fun (place, _) => return (place, (← fieldValues.get)[place]!)
        for (place, j) in needs do fieldValues.modify (·.set! place objects[j]!)
        let shown ← try some <$> showIt ty objects[i]! (fuel - 1) catch _ => pure none
        for (place, v) in old do fieldValues.modify (·.set! place v)
        if shown.isNone then notShown s!"a value whose type speaks of another field: {ty.getAppFn.constName?.getD `other}"
        out := out ++ " " ++ shown.getD "_"
  return out ++ ")"

def leave {α : Type} (why : String) : M α := do
  modify fun s => { s with missing := s.missing.insert why ((s.missing.getD why 0) + 1) }
  throwError why

partial def strip (t : Expr) : Expr :=
  let t := t.cleanupAnnotations
  if t.isAppOfArity ``optParam 2 || t.isAppOfArity ``autoParam 2 then strip t.appFn!.appArg! else t

/-- Why nobody calls `n` by its name: Lean made it from a type or from a `match`, and puts it into its users' code. -/
def made? (env : Environment) (n : Name) : Bool :=
  isMatcherCore env n || isAuxRecursor env n || isNoConfusion env n || isRecCore env n || match n with
    | .str p s => s == "splitter" || s == "_sizeOf_inst" || s == "_default" || s == "_inhabitedDefault" || s == "noConfusionType" || s == "ctorIdx"
      || s == "ctorElim" || s == "ctorElimType" || s == "elim" && env.isConstructor p || s.startsWith "match_" || s.startsWith "_sizeOf_" || s.startsWith "_sparseCasesOn"
      || s.startsWith "brecOn" || s.startsWith "below" || s.startsWith "casesOn" || (match p with | .str _ s => s.startsWith "brecOn" || s.startsWith "match_" | _ => false)
    | _ => false

/-- What `b` calls. -/
partial def callees (b : IR.FnBody) (out : Array Name := #[]) : Array Name :=
  match b with
  | .vdecl _ _ (.fap c _) b | .vdecl _ _ (.pap c _) b => callees b (out.push c)
  | .jdecl _ _ v b => callees b (callees v out)
  | .case _ _ _ cs => cs.foldl (init := out) fun out a => match a with
    | .ctor _ b => callees b out
    | .default b => callees b out
  | b => if b.isTerminal then out else callees b.body out

/-- Whether the function `n` is one of Lake's. -/
def isLakes (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i => (`Lake).isPrefixOf (env.header.moduleNames[i.toNat]?.getD .anonymous)

/-- Of the functions `names`, those whose code can come to change a file, start a program or end this one, whatever their types say. -/
def reachesTheWorld (env : Environment) (names : Array Name) : NameSet := Id.run do
  let outside := [`IO.FS, `IO.Process, `IO.Prim, `IO.setAccessRights, `IO.removeFile, `Std.Internal.UV, `Std.Async]
  let mut callers : NameMap (Array Name) := {}
  let mut seen : NameSet := {}
  let mut todo := names
  let mut reach := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match IR.findEnvDecl env n with
    | some (.fdecl _ _ _ b _) =>
      for c in callees b do
        callers := callers.insert c ((callers.getD c #[]).push n)
        todo := todo.push c
    | some (.extern ..) => if outside.any (·.isPrefixOf n) then reach := reach.push n
    | none => pure ()
  let mut out : NameSet := {}
  while h : reach.size > 0 do
    let n := reach.back
    reach := reach.pop
    if out.contains n then continue
    out := out.insert n
    reach := reach ++ callers.getD n #[]
  return out

/-- The definitions of the modules below `roots` to call, and how many others there are, by why. -/
def callable (roots : List Name) : MetaM (Array Name × Std.HashMap String (Array Name)) := do
  let outside := [``EIO, ``BaseIO, ``IO, ``ST, ``EST]
  -- (4.37 moved it)
  let voids := [`Void, `ST.Internal.Void]
  let env ← getEnv
  let mut out := #[]
  let mut others : Std.HashMap String (Array Name) := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless roots.any (·.isPrefixOf m) do continue
    for n in d.constNames, c in d.constants do
      unless c matches .defnInfo _ | .opaqueInfo _ do continue
      let why? ← do
        if made? env n then pure (some "made from a type or a match, and put into its users' code")
        else if n.isInternalDetail && !isPrivateName n then pure (some "a part of another definition")
        else if c.isUnsafe then pure (some "unsafe")
        else if isNoncomputable env n then pure (some "noncomputable")
        else try forallBoundedTelescope c.type (← arity c.type) fun xs r => do
          if (← action? r).isSome then return none
          if r.isSort then return some "makes a type"
          if ← isProp r then return some "a proof"
          if outside.contains (r.getAppFn.constName?.getD .anonymous) then return some "input or output"
          -- (an action's own argument)
          if ← xs.anyM fun x => return voids.any (← inferType x).isAppOf then return some "input or output"
          return none
        catch _ => pure (some "a type that is none")
      match why? with
      | some why => others := others.insert why ((others.getD why #[]).push n)
      | none => out := out.push n
  -- (Lake's do what they do on files)
  let lakes := reachesTheWorld env (out.filter (isLakes env))
  let left := out.filter lakes.contains
  unless left.isEmpty do
    others := others.insert "its code can change a file or start a program" left
    out := out.filter (!lakes.contains ·)
  return (out, others)

/-- The table's values of type `t`. -/
def listed? (t : Expr) : M (Option (Array Expr)) := do
  let some vs ← entry? 0 (← read).table t | return none
  if (← get).acts then return vs.filter fun v => (v.find? (·.isConstOf ``Expr.bvar)).isNone
  return vs

/-- The elements of `l`, `times` over, as the operations put them together (`which` from 10 on), and in forms that no operation makes, though a
proof can: another `size`, `tailOff` or `shift`, all of it in the root, in the root and in the tail. -/
def persistent {α : Type} (l : List α) (times n which : Nat) : PersistentArray α :=
  let xs := (List.replicate times l).flatten.toArray
  let a := xs.toList.toPArray'
  match which with
  | 0 => { a with size := n }
  | 1 => { a with tailOff := n }
  | 2 => { a with size := a.size + n, tailOff := a.tailOff - n }
  | 3 => { root := .node #[.leaf xs], tail := #[], size := xs.size, tailOff := xs.size }
  | 4 => { root := .node #[.leaf xs], tail := #[], size := n, tailOff := xs.size }
  | 5 => { root := .node #[.leaf xs], tail := #[], size := xs.size, tailOff := n }
  | 6 => { root := .leaf xs, tail := #[], size := xs.size, tailOff := xs.size }
  | 7 => { a with root := .node #[.leaf xs], size := 2 * xs.size, tailOff := xs.size }
  | 8 => { a with shift := 0 }
  | 9 => { root := .node #[.node #[.leaf xs, .node #[]], .leaf #[]], tail := xs, size := n, shift := 10, tailOff := 64 }
  | _ => a

/-- The map of the pairs `l`, put in one after the other. -/
def mapOf {α β : Type} [BEq α] [Hashable α] (l : List (α × β)) : PersistentHashMap α β := l.foldl (fun m (a, b) => m.insert a b) {}

def noteKey (t k : Expr) : M Unit := modify fun s => { s with keys := s.keys.insert t ((s.keys.getD t #[]).push k) }

/-- `pure x`, where that is an `r`: an action that gives back the very thing it was given. -/
def giveBack? (r x : Expr) : MetaM (Option Expr) := do
  unless r.isApp && !r.appFn!.hasFVar do return none
  unless ← withReducible (isDefEq (← inferType x) r.appArg!) do return none
  try return some (← mkAppOptM ``Pure.pure #[r.appFn!, none, none, x]) catch _ => return none

/-- Terms of type `t`, closed. `depth`: how many constructors deep. -/
unsafe def valuesOf (t : Expr) (depth : Nat := 3) : M (Array Expr) := do
  let t ← closed (strip t)
  let key := (ExprStructEq.mk t, depth, (← get).acts)
  if let some vs := (← found.get).values[key]? then return vs
  let vs ← make t
  found.modify fun s => { s with values := s.values.insert key vs }
  return vs
where
  few (t : Expr) (n : Nat) : M (Array Expr) := do
    let vs ← valuesOf t (depth - 1)
    -- spread over the list: its first, and others at even steps
    if vs.size ≤ n then return vs
    return (Array.range n).map fun i => vs[i * vs.size / n]!
  make (t : Expr) : M (Array Expr) := do
    if let some vs ← listed? t then return vs
    if let some act ← action? t then
      -- one that gives a value, and does nothing else
      let mut out := #[]
      if depth > 0 then
        for v in ← few act.appArg! 3 do out := out.push (← mkAppOptM ``pure #[some act.appFn!, none, some act.appArg!, some v])
      return out
    if t.isAppOfArity ``ShareCommon.State 1 then return #[mkApp (mkConst ``ShareCommon.State.mk t.getAppFn.constLevels!) t.appArg!]
    let t ← whnfR t
    if let some vs ← listed? t then return vs
    match t.getAppFn.constName?, t.getAppArgs with
    | some ``BaseIO, #[a] | some ``EIO, #[_, a] | some ``IO, #[a] | some ``ST, #[_, a] | some ``EST, #[_, _, a] =>
      if depth == 0 then return #[]
      return ← (← few a 3).mapM fun v => do
        -- (counted when it's done)
        match t.getAppFn.constName?, t.getAppArgs with
        | some ``BaseIO, _ => return mkApp2 (mkConst ``counted) a v
        | some ``EIO, #[e, _] => return mkApp3 (mkConst ``countedE) e a v
        | some ``IO, _ => return mkApp3 (mkConst ``countedE) (mkConst ``IO.Error) a v
        | _, _ => mkAppOptM ``pure #[some t.appFn!, none, some a, some v]
    | some ``ST.Ref, #[w, a] =>
      let some_ := mkApp (mkConst ``proof) (← mkAppM ``Nonempty #[a])
      return ← (← few a 3).mapM fun v => mkAppOptM ``Log.ref #[some w, some a, some some_, some v]
    | some ``RBMap, #[a, b, c] =>
      let pair ← mkAppM ``Prod #[a, b]
      let ps ← few pair 4
      return ← #[#[], ps, ps ++ ps.reverse].mapM fun l => do mkAppOptM ``RBMap.ofList #[some a, some b, some c, some (← mkListLit pair l.toList)]
    | some ``RBTree, #[a, c] =>
      let ps ← few a 4
      return ← #[#[], ps, ps ++ ps.reverse].mapM fun l => do mkAppOptM ``RBTree.ofList #[some a, some c, some (← mkListLit a l.toList)]
    | some ``PrefixTree, #[a, b, c] =>
      let ks ← few (← mkAppM ``List #[a]) 5
      let vs ← few b 4
      let mut m ← mkAppOptM ``PrefixTree.empty #[some a, some b, some c]
      let mut out := #[m]
      for k in ks do
        let some v := vs[out.size % max vs.size 1]? | break
        m ← mkAppOptM ``PrefixTree.insert #[some a, some b, some c, some m, some k, some v]
        out := out.push m
      return out
    | _, _ => pure ()
    if t.isSort then
      if t.isProp then return #[mkConst ``True, mkConst ``False]
      return (← read).types.extract 0 1
    if ← isProp t then return #[mkApp (mkConst ``proof) t]
    if t.isForall then
      -- a constant function, and the identity or a projection where the types allow one
      return ← forallTelescope t fun xs r => do
        let mut out := #[]
        if r.isConstOf ``Ordering && xs.size == 2 then
          try out := out.push (← mkLambdaFVars xs (← mkAppM ``compare xs)).eta catch _ => pure ()
          return out
        for x in xs do
          if ← withReducible (isDefEq (← inferType x) r) then out := out.push (← mkLambdaFVars xs x)
          if let some v ← giveBack? r x then out := out.push (← mkLambdaFVars xs v)
        if r.isConstOf ``Bool then
          for x in xs do
            try out := out.push (← mkLambdaFVars xs (← mkAppM ``BEq.beq #[x, x])) catch _ => pure ()
        if !r.hasFVar && depth > 0 then
          for v in ← few r 3 do out := out.push (← mkLambdaFVars xs v)
        return out
    let t ← whnf t
    if let some vs ← listed? t then return vs
    -- (an action of a monad that somebody has made is a function of its state)
    if t.isForall then return ← make t
    if depth == 0 then
      try return #[← closed (← mkDefault t)] catch _ => return #[]
    let some n := t.getAppFn.constName? | return #[]
    -- (the runtime's own object, of which the type says too little)
    if n == ``IO.Process.Child then return #[]
    let args := t.getAppArgs
    if let some (_, f, k) := ofTheText.find? (·.1 == n) then
      if (← getEnv).contains f then return (Array.range 6).map fun j => mkAppN (mkConst f) (args ++ (Array.range k).map fun i => mkNatLit ((7 * j + 5 * i) % 23))
    match n, args with
    | ``Std.DHashMap, #[a, b, i, j] | ``Std.DHashMap.Raw, #[a, b, i, j] | ``Std.ExtDHashMap, #[a, b, i, j] =>
      let ps ← few (← mkAppM ``Sigma #[b]) 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, some i, some j, some (← mkListLit (← mkAppM ``Sigma #[b]) l.toList)])
      return out
    | ``Std.DHashMap.Raw, #[a, b] =>
      let pair ← mkAppM ``Sigma #[b]
      let ps ← few pair 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, none, none, some (← mkListLit pair l.toList)])
      return out
    | ``Std.HashMap.Raw, #[a, b] =>
      let pair ← mkAppM ``Prod #[a, b]
      let ps ← few pair 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, none, none, some (← mkListLit pair l.toList)])
      return out
    | ``Std.HashSet.Raw, #[a] =>
      let ps ← few a 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, none, none, some (← mkListLit a l.toList)])
      return out
    | ``Std.DTreeMap, #[a, b, c] | ``Std.DTreeMap.Raw, #[a, b, c] | ``Std.ExtDTreeMap, #[a, b, c] =>
      let pair ← mkAppM ``Sigma #[b]
      let ps ← few pair 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, some (← mkListLit pair l.toList), some c])
      return out
    | ``Std.DTreeMap.Internal.Impl, #[a, b] =>
      let pair ← mkAppM ``Sigma #[b]
      let ps ← few pair 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, none, some (← mkListLit pair l.toList)])
      return out
    -- (4.37 has another one)
    | `Std.Internal.IndexMultiMap, #[a, b, i, j] =>
      let pair ← mkAppM ``Prod #[a, b]
      let ps ← few pair 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, some i, some j, none, none, some (← mkListLit pair l.toList)])
      return out
    | ``PersistentHashMap, #[a, b, i, j] =>
      let empty ← mkAppOptM ``PersistentHashMap.empty #[some a, some b, some i, some j]
      let vs ← few b 4
      let mut out := #[empty]
      let mut m := empty
      let mut n := 0
      for k in ← few a 4 do
        let some v := vs[n % vs.size]? | break
        m ← mkAppM ``PersistentHashMap.insert #[m, k, v]
        n := n + 1
      return if n == 0 then out else out.push m
    | ``PersistentArray, #[a] =>
      let vs ← few a 5
      let mut out := #[]
      for l in [#[], vs, (Array.range 40).filterMap fun i => vs[i % (max vs.size 1)]?] do
        out := out.push (← mkAppM ``List.toPArray' #[← mkListLit a l.toList])
      return out
    | ``Vector, #[a, k] =>
      let some k := (← whnf k).rawNatLit? <|> (← whnf k).nat? | return #[]
      if k > 300 then return #[]
      let vs ← few a 5
      if vs.isEmpty && k > 0 then return #[]
      let mut out := #[]
      for o in [0, 2] do
        let l := (List.range k).map fun i => vs[(i * (o + 1) + o) % vs.size]!
        let l ← mkAppM ``List.toArray #[← mkListLit a l]
        let size ← mkEq (← mkAppM ``Array.size #[l]) (mkRawNatLit k)
        out := out.push (← mkAppOptM ``Vector.mk #[some a, some (mkRawNatLit k), some l, some (mkApp (mkConst ``proof) size)])
      return out
    | ``Std.HashMap, #[a, b, i, j] | ``Std.ExtHashMap, #[a, b, i, j] =>
      let ps ← few (← mkAppM ``Prod #[a, b]) 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, some i, some j, some (← mkListLit (← mkAppM ``Prod #[a, b]) l.toList)])
      return out
    | ``Std.HashSet, #[a, i, j] | ``Std.ExtHashSet, #[a, i, j] =>
      let ps ← few a 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some i, some j, some (← mkListLit a l.toList)])
      return out
    | ``Std.TreeMap, #[a, b, c] | ``Std.TreeMap.Raw, #[a, b, c] | ``Std.ExtTreeMap, #[a, b, c] =>
      let ps ← few (← mkAppM ``Prod #[a, b]) 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some b, some (← mkListLit (← mkAppM ``Prod #[a, b]) l.toList), some c])
      return out
    | ``Std.TreeSet, #[a, c] | ``Std.TreeSet.Raw, #[a, c] | ``Std.ExtTreeSet, #[a, c] =>
      let ps ← few a 4
      let mut out := #[]
      for l in [#[], ps, ps ++ ps] do
        out := out.push (← mkAppOptM (n ++ `ofList) #[some a, some (← mkListLit a l.toList), some c])
      return out
    | ``BitVec, #[w] =>
      let mut out := #[]
      for v in ["0", "1", "2", "255", "2147483648", "18446744073709551615", "18446744073709551616", "340282366920938463463374607431768211455"] do
        out := out.push (← mkAppM ``BitVec.ofNat #[w, mkRawNatLit v.toNat!])
      return out
    | ``Fin, #[k] =>
      let some k := (← whnf k).rawNatLit? <|> (← whnf k).nat? | return #[]
      if k == 0 then return #[]
      let mut is : Array Nat := #[]
      for i in [0, 1, 2, k / 2, k - 2, k - 1] do
        if i < k && !is.contains i then is := is.push i
      return is.map fun i => mkApp3 (mkConst ``Fin.mk) (mkRawNatLit k) (mkRawNatLit i) (mkApp (mkConst ``proof) (mkNatLT (mkRawNatLit i) (mkRawNatLit k)))
    | ``TSyntax, #[ks] =>
      -- of the kinds it's of, by the parser, then one of any kind
      let kinds : List Name ← try pure (unsafeCast (← eval ks)) catch _ => return #[]
      let nodes := (← given.get).nodes
      let mut out := #[]
      for k in kinds do
        for i in [:(nodes.getD k #[]).size] do
          out := out.push (mkApp2 (mkConst ``TSyntax.mk) ks (mkApp2 (mkConst ``node) (toExpr k) (mkRawNatLit i)))
      for v in (← few (mkConst ``Syntax) (if out.isEmpty then 12 else 2)) do out := out.push (mkApp2 (mkConst ``TSyntax.mk) ks v)
      return out
    | ``Subtype, #[a, p] =>
      let mut out := #[]
      for v in ← valuesOf a (depth - 1) do
        let c ← closed (mkApp p v).headBeta
        if (← holds c) == some true then out := out.push (← closed (mkApp4 (mkConst ``Subtype.mk t.getAppFn.constLevels!) a p v (mkApp (mkConst ``proof) c)))
      return out
    | ``List, #[a] | ``Array, #[a] =>
      let vs ← few a 5
      let lists := #[#[], vs.extract 0 1, vs.extract 0 3, vs ++ vs, vs.reverse]
      let mut out := #[]
      for l in lists do
        if l.isEmpty && !out.isEmpty then continue
        let l ← mkListLit a l.toList
        out := out.push (← if n == ``List then pure l else mkAppM ``List.toArray #[l])
      return out
    | _, _ =>
      let some (.inductInfo info) := (← getEnv).find? n | return #[]
      if info.numIndices != 0 || info.isUnsafe then return #[]
      let mut out := #[]
      for c in info.ctors do
        let mut c := mkAppN (mkConst c t.getAppFn.constLevels!) args[:info.numParams]
        let cty ← whnf (← inferType c)
        -- the constructor's arguments: up to eight ways, conditions that can be decided holding
        for pick in [:24] do
          if out.size ≥ 12 then break
          let mut e := c
          let mut ty := cty
          let mut ok := true
          let mut nth := 0
          while ty.isForall do
            let a := ty.bindingDomain!
            let v ← if ← isProp a then
                match ← holds a with
                | some true => pure (some (mkApp (mkConst ``proof) a))
                | _ => pure none
              else if ty.bindingInfo!.isInstImplicit then
                match ← trySynthInstance a with
                | .some i => pure (some i)
                | _ => pure none
              else
                let vs ← valuesOf a (depth - 1)
                pure (if vs.isEmpty then none else some vs[(pick * 5 + pick * nth * 3) % vs.size]!)
            match v with
            | some v => e := mkApp e v; ty ← whnf (ty.bindingBody!.instantiate1 v)
            | none => ok := false; break
            nth := nth + 1
          if ok then
            let e' ← closed e
            if !out.contains e' then out := out.push e'
      return out
  mkNatLT (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat) (mkConst ``instLTNat) a b

/-- The bits of `x` spread over all of it: the low ones of a `mixHash` depend on the low ones of what went in, so numbers drawn by them go
together: two parts of one value had the same few pairs, however many calls were made. -/
def spread (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 33)) * 18397679294719823053
  let x := (x ^^^ (x >>> 33)) * 14181476777654086739
  x ^^^ (x >>> 33)

/-- `es`, of which two in three take one part over from another one: elements that agree in that part and in no other. What sorts by it, or
looks for the first or the last that has it, shows its steps nowhere else. -/
def withTies (es : Array Expr) (seed : UInt64) : MetaM (Array Expr) := do
  let draw (n salt : Nat) : Nat := (spread (mixHash seed (hash (salt * 7919 + 17)))).toNat % n
  let some (.ctorInfo c) := es[draw (max es.size 1) 1]?.bind (·.getAppFn.constName?) |>.bind (← getEnv).find? | return es
  -- (a part whose type names no other part, and that no other part's type names)
  let mut alone := #[]
  let mut type := c.type
  for i in [0:c.numParams + c.numFields] do
    let .forallE _ d b _ := type | return es
    if i ≥ c.numParams && !b.hasLooseBVar 0 && (List.range (i - c.numParams)).all (!d.hasLooseBVar ·) then alone := alone.push i
    type := b
  let some i := alone[draw (max alone.size 1) 2]? | return es
  if c.numFields < 2 then return es
  let ofIt (e : Expr) : Bool := e.isAppOfArity c.name (c.numParams + c.numFields)
  return es.mapIdx fun k e =>
    let other := es[draw es.size (2 * k + 10)]!
    if ofIt e && ofIt other && draw 3 (2 * k + 11) != 0 then mkAppN e.getAppFn (e.getAppArgs.set! i (other.getArg! i)) else e

/-- A value of type `t` written by hand: its constructors, each field drawn on its own, small numbers most of the time.
`none` where a condition on it fails or cannot be decided. -/
unsafe def byHand (t : Expr) (seed : UInt64) (depth : Nat := 3) (tries? : Option Nat := none) : M (Option Expr) := do
  let t ← norm (← closed (strip t))
  -- (no value has more parts than can be looked at)
  modify fun s => { s with parts := s.parts + 1 }
  let depth := if (← get).parts > 1500 then 0 else depth
  let draw (n salt : Nat) : Nat := (spread (mixHash seed (hash (salt * 7919 + 13)))).toNat % n
  let one (vs : Array Expr) : Option Expr := vs[draw (max vs.size 1) 3]?
  let head := t.getAppFn.constName?.getD .anonymous
  if t.isConstOf ``Nat && (← get).zeros then return some (mkNatLit 0)
  if (← get).markdown then
    if t.isConstOf ``String.Slice then return some (mkApp (mkConst ``Markdown.text) (mkNatLit (draw (2 * Markdown.texts.size) 90)))
    if let some (_, f, n) := ofTheText.find? (·.1 == head) then
      return some (mkAppN (mkConst f) (t.getAppArgs ++ (Array.range n).map fun i => mkNatLit (draw 60 (91 + i))))
  if let some vs := (← get).keys[t]? then if draw 4 72 != 0 then return vs[draw (max vs.size 1) 73]?
  let hand := (← read).hand
  let close := (← read).close
  let tries := tries?.getD (if close then 5 else 0)
  let limit := (← get).limit
  if close && t.isConstOf ``Nat then return some (mkNatLit (if draw 4 1 != 0 then limit - 1 + draw 4 2 else draw 4 2))
  if t.isConstOf ``Nat && draw (if hand then 16 else 8) 1 != 0 then return some (mkNatLit (draw (if hand then 5 else 10) 2))
  if t.isConstOf ``USize && draw 4 1 != 0 then return some (← mkAppM ``USize.ofNat #[mkNatLit (5 * draw 3 2)])
  -- a function: half of the time one whose answer is written by hand, and another one for one of its arguments: an answer that has nothing to do
  -- with what the function was given is one that no caller of it may take for granted
  if hand && t.isForall && !(← isProp t) && draw 2 11 == 0 then
    let made ← forallTelescope t fun xs r => do
      if draw 3 24 == 0 then
        for x in xs do
          if let some v ← giveBack? r x then return some (← closed (← mkLambdaFVars xs v))
      if r.hasFVar || r.isSort || (← isClass? r).isSome || (← action? r).isSome then return none
      let some a ← byHand r (mixHash seed 21) (depth - 1) | return none
      if draw 3 12 != 0 then
        if let some x := xs[draw (max xs.size 1) 13]? then
          let some b ← byHand r (mixHash seed 22) (depth - 1) | return none
          let some v ← byHand (← inferType x) (mixHash seed 23) (depth - 1) | return none
          try
            let c ← mkAppM ``BEq.beq #[x, v]
            return some (← closed (← mkLambdaFVars xs (← mkAppM ``cond #[c, a, b])))
          catch _ => pure ()
      return some (← closed (← mkLambdaFVars xs a))
    if made.isSome then return made
  let some' := close && draw 4 14 != 0
  if some' then
    -- few names and texts, so that equal ones meet
    if t.isConstOf ``Name then
      return some (toExpr (#[`a, `b, `a.b, .anonymous, .num `a 1, `x, `Nat.add][draw 7 15]!))
    if t.isConstOf ``String then return some (mkStrLit (#["a", "b", "ab", "", "a.b", "x"][draw 6 15]!))
  if some' || hand && draw 2 61 == 0 then
    -- maps and sets of what's drawn: a key twice, in no order; what's asked for later in the call is one of the keys, half of the time
    let t' ← if [``NameMap, ``NameSet, ``FVarIdMap, ``FVarIdSet, ``MVarIdMap, ``MVarIdSet].contains head then
        pure ((← unfoldDefinition? t).getD t) else pure t
    let list (a : Expr) : M (Option Expr) := do byHand (← mkAppM ``List #[a]) (mixHash seed 31) depth
    let pairs (a b : Expr) : M (Option Expr) := do
      let mut es := #[]
      for i in [:draw 5 62 + (if close then 5 else 0)] do
        let some k ← byHand a (mixHash seed (hash (i + 300))) (depth - 1) | break
        let some v ← byHand b (mixHash seed (hash (i + 400))) (depth - 1) | break
        noteKey (← norm a) k
        if k.isApp && k.getAppFn.isConst && k.appArg!.getAppNumArgs < 99 then
          -- (a key that is a structure of one field, too)
          if let some c := k.getAppFn.constName? then if let some (.ctorInfo c) := (← getEnv).find? c then
            if c.numFields == 1 then noteKey (← norm (← inferType k.appArg!)) k.appArg!
        es := es.push (← mkAppM ``Prod.mk #[k, v])
      return some (← mkListLit (← mkAppM ``Prod #[a, b]) es.toList)
    let made ← try
        match t'.getAppFn.constName?.getD .anonymous, t'.getAppArgs with
        | ``PersistentHashMap, #[a, b, i, j] => (← pairs a b).mapM fun l => mkAppOptM ``mapOf #[some a, some b, some i, some j, some l]
        | ``Std.TreeMap, #[a, b, c] => (← pairs a b).mapM fun l => mkAppOptM ``Std.TreeMap.ofList #[some a, some b, some l, some c]
        | ``Std.TreeSet, #[a, c] => (← list a).mapM fun l => mkAppOptM ``Std.TreeSet.ofList #[some a, some l, some c]
        | ``Std.HashMap, #[a, b, i, j] => (← pairs a b).mapM fun l => mkAppOptM ``Std.HashMap.ofList #[some a, some b, some i, some j, some l]
        | ``Std.HashSet, #[a, i, j] => (← list a).mapM fun l => mkAppOptM ``Std.HashSet.ofList #[some a, some i, some j, some l]
        | _, _ => pure none
      catch _ => pure none
    if let some m := made then return some (← closed m)
  -- (half of the terms by their constructors, too)
  if !bare.contains head && !(close && [``Int, ``String.Pos.Raw].contains head) && !(hand && draw 2 5 == 0 && [``Expr, ``Syntax, ``Level, ``Name].contains head) then
    if let some vs ← listed? t then return one vs
  match head, t.getAppArgs with
  | ``List, #[a] | ``Array, #[a] =>
    -- (a node of a persistent map has 32 places. Lean's code prints "index out of bounds" where a key comes to one that the node doesn't have; if
    -- it's an address that says which place, that's now so and now so, and such a map's nodes have all of them)
    let node := a.getAppFn.isConstOf ``PersistentHashMap.Entry
    let whole := node && goesByAddress a.getAppArgs[0]!
    -- (and a search among pairs shows its steps only where there are more than a few, in no order)
    let n := if depth == 0 then 0 else if whole || node && draw 4 1 != 0 then 32 else if close && a.isAppOfArity ``Prod 2 then draw 10 2 else draw 5 2
    let mut es := #[]
    for i in [:n] do
      let some e ← byHand a (mixHash seed (hash (i + 100))) (depth - 1) | break
      es := es.push e
    if draw 2 105 == 0 then es ← withTies es seed
    if whole then es := es ++ free a (32 - es.size)
    let l ← mkListLit a es.toList
    return some (← if head == ``List then pure l else mkAppM ``List.toArray #[l])
  | ``Option, #[_] => if depth == 0 then return some (← mkAppOptM ``none #[some t.appArg!])
  | ``PersistentArray, #[a] =>
    -- (its constructor takes any numbers: half of them from there)
    if draw 2 50 == 0 then
      let some l ← byHand (← mkAppM ``List #[a]) (mixHash seed 51) depth | return none
      return some (← mkAppM ``persistent #[l, mkNatLit (if draw 6 52 == 0 then 12 else 1), mkNatLit (draw 5 53), mkNatLit (draw 13 54)])
  | _, _ => pure ()
  let some (.inductInfo info) := (← getEnv).find? head | return one (← valuesOf t)
  if head == ``IO.Process.Child || t.isSort || t.isForall || info.numIndices != 0 || info.isUnsafe || !(← isType t) then return one (← valuesOf t)
  if ← isProp' t then return none
  let us := t.getAppFn.constLevels!
  let params := t.getAppArgs
  let all ← match (← found.get).ctors[t]? with
    | some all => pure all
    | none => do
      let all ← info.ctors.toArray.mapM fun c => do
        let c := mkAppN (mkConst c us) params
        return (c, ← whnf (← inferType c))
      found.modify fun s => { s with ctors := s.ctors.insert t all }
      pure all
  -- (a type with one constructor asks the others of its family for an end)
  let family := if all.size == 1 then [head] else info.all
  let ctors := all.filter fun (_, ty) => depth > 0 || !usedBefore family ty
  let some (c, cty) := ctors[draw (max ctors.size 1) 4]? | return none
  let mut e := c
  let mut ty := cty
  let mut i := 0
  while ty.isForall do
    let a ← closed (strip ty.bindingDomain!)
    let v ← if ← isProp' a then
        let h ← holds a
        if h == some true then pure (some (mkApp (mkConst ``proof) a)) else
        if h == some false && tries > 0 then return ← byHand t (mixHash seed (hash (tries + 1000))) depth (some (tries - 1))
        modify fun s => { s with given := s.given.insert head (s.given.getD head 0 + 1) }
        pure none
      else if ty.bindingInfo!.isInstImplicit then
        instance? a
      -- (Lean ends with "too many bound variables" from 2 ^ 20 on)
      else if c.isConstOf ``Expr.bvar then pure (some (mkNatLit (if draw 8 40 == 0 then 70000 else draw 4 41)))
      -- (a type that's no part of itself ends by itself)
      else byHand a (mixHash seed (hash (i + 1))) (if info.isRec || info.numNested > 0 || info.all.length > 1 then depth - 1 else depth)
    let some v := v | return none
    e := mkApp e v
    ty := ty.bindingBody!.instantiate1 v
    unless ty.isForall || ty.getAppFn.isConstOf head do ty ← whnf ty
    i := i + 1
  return some (← closed e)
where
  /-- whether an argument of the constructor type `ty` needs a value of one of the inductive types `ns` -/
  usedBefore (ns : List Name) (ty : Expr) : Bool :=
    match ty with
    | .forallE _ d b _ =>
      let empty := [``List, ``Array, ``Option].any d.getAppFn.isConstOf
      (!empty && (d.find? fun e => ns.any e.isConstOf).isSome) || usedBefore ns b
    | _ => false

/-- What the encoder of a decoder's result makes, whole and damaged: `source` is `Json` or `String`, `rest` the
decoder's type after that argument. -/
unsafe def encoded (source rest : Expr) : M (Array Expr) := do
  let some (_, damages) := (← read).damage.find? (·.1.bindingDomain! == source) | return #[]
  let target? ← forallTelescopeReducing rest fun _ r => do
    let r ← whnfR r
    let t := match r.getAppFnArgs with
      | (``Except, #[_, t]) | (``Option, #[t]) => t
      | _ => r
    return if t.hasFVar || t.hasLooseBVars || t.hasExprMVar then none else some t
  let some target := target? | return #[]
  if target == source || target.isConstOf ``Bool || target.isConstOf ``String then return #[]
  if let some vs := (← found.get).encoded[(ExprStructEq.mk source, ExprStructEq.mk target)]? then return vs
  let vs ← try
      let mut out := #[]
      for v in ← valuesOf target do
        let e ← closed (← mkAppM (if source.isConstOf ``Json then ``toJson else ``toString) #[v])
        for d in damages do
          let e := (mkApp d e).headBeta
          unless out.contains e do out := out.push e
      pure out
    catch _ => pure #[]
  found.modify fun s => { s with encoded := s.encoded.insert (⟨source⟩, ⟨target⟩) vs }
  return vs

/-- Whether the bound variable 0 occurs in the types of the arguments that follow: a width, a length, a bound. -/
def usedInDomains (e : Expr) (i : Nat := 0) : Bool :=
  match e with
  | .forallE _ d b bi => (bi.isExplicit && d.hasLooseBVar i) || usedInDomains b (i + 1)
  | _ => false

/-- What a parameter that is a type, a family of types or a predicate may be; empty for any other parameter. -/
def families (a : Expr) : M (Array Expr) := do
  let ctx ← read
  if a.isSort then return if a.isProp then #[mkConst ``True] else ctx.types
  unless a.isForall do return #[]
  forallTelescopeReducing a fun xs r => do
    unless r.isSort do return #[]
    if r.isProp then return #[← mkLambdaFVars xs (mkConst ``True)]
    if xs.size == 1 && (← inferType xs[0]!).isSort then return ctx.functors
    return #[← mkLambdaFVars xs (mkConst ``Nat)]

/-- A parameter of a function. -/
structure Place where
  /-- how many types it may be; 0 for one that is no type -/
  types : Nat := 0
  /-- an instance gives it -/
  out : Bool := false
  /-- the parameters before it that are types and that its own type names -/
  uses : Array Nat := #[]
  deriving Inhabited

def places (type : Expr) : M (Array Place) := do
  forallBoundedTelescope type (← arity type) fun xs _ => do
    let ds ← xs.mapM fun x => do whnfR (strip (← inferType x))
    let mut ps : Array Place := #[]
    for d in ds do
      let mut uses := #[]
      for h : i in [:ps.size] do
        if ps[i].types > 0 && d.containsFVar xs[i]!.fvarId! then uses := uses.push i
      ps := ps.push { types := (← families d).size, uses }
      if let some cls ← isClass? d then
        for k in (getOutParamPositions? (← getEnv) cls).getD #[] do
          let some v := (← forallTelescopeReducing d fun _ r => pure r).getAppArgs[k]? | continue
          for i in [:ps.size] do
            if v == xs[i]! then ps := ps.modify i fun p => { p with out := true }
    return ps

/-- Why a call cannot be made, and the parameters that another type may help. -/
structure Lack where
  why : String
  types : Array Nat := #[]

/-- The next choice of types for the parameters `of`: the last one, which is about the others, goes first. -/
def next (ps : Array Place) (choice : Array Nat) (of : Array Nat) : Option (Array Nat) := Id.run do
  let mut choice := choice
  for i in of.qsort (· > ·) do
    if ps[i]!.out then continue
    if choice[i]! + 1 < ps[i]!.types then return some (choice.set! i (choice[i]! + 1))
    choice := choice.set! i 0
  return none

/-- What a simproc of type `type` is called with, beside the usual terms; `none`: it is no simproc. -/
unsafe def simprocTerms? (type : Expr) : M (Option (Array Expr)) := do
  let .forallE _ d r _ ← whnfForall type | return none
  unless d.isConstOf ``Expr && [``Simp.SimpM, ``Sym.Simp.SimpM, ``Sym.DSimp.DSimpM].any r.isAppOf do return none
  if let some es := (← found.get).operations? then return some es
  let mut out := #[]
  for o in operations do
    let .ok stx := Parser.runParserCategory (← getEnv) `term o | continue
    let e ← try withLCtx variables #[] do some <$> (Term.elabTermAndSynthesize stx none).run' catch _ => pure none
    let some e := e | continue
    let e ← instantiateMVars e
    if e.hasSorry || e.hasMVar then continue
    given.modify fun g => { g with exprs := g.exprs.insert o e }
    out := out.push (mkApp (mkConst ``expr) (mkStrLit o))
  modifyThe Core.State fun s => { s with messages := {} }
  found.modify ({ · with operations? := some out })
  return some out

/-- The values for a parameter of type `t` that belong to the text `s`: every place in it, and one past its end; each part of it. `first`: the
first text of the call. -/
def inText (s : String) (first : Bool) (t : Expr) : Array Expr :=
  let nats (ns : Array Nat) (f : Expr → Expr) : Array Expr := ns.map fun n => f (mkRawNatLit n)
  let places := Array.range (s.utf8ByteSize + 2)
  let pos (i : Nat) := mkApp (mkConst ``String.Pos.Raw.mk) (mkRawNatLit i)
  match t with
  | .const ``String _ => if first then #[mkStrLit s] else #[s, "a", "é", "", "€b"].map mkStrLit
  | .const ``String.Pos.Raw _ => places.map pos
  | .const ``Substring.Raw _ => places.flatMap fun a => places.map fun b => mkApp3 (mkConst ``Substring.Raw.mk) (mkStrLit s) (pos a) (pos b)
  | .const ``String.Slice _ => (Array.range (s.length + 1)).flatMap fun i => (Array.range (s.length + 1 - i)).map fun n =>
      mkApp3 (mkConst ``slice) (mkStrLit s) (mkRawNatLit i) (mkRawNatLit n)
  | .const ``Nat _ => nats (#[0, 1, 2, 3, 7] ++ (if s.utf8ByteSize > 7 then #[s.utf8ByteSize, s.utf8ByteSize + 1] else #[])) id
  | .const ``Char _ => nats #[97, 233, 8364, 120120, 46, 0] fun n => mkApp (mkConst ``Char.ofNat) n
  | .const ``Bool _ => #[mkConst ``true, mkConst ``false]
  | .const ``ByteArray _ => #[mkApp (mkConst ``String.toUTF8) (mkStrLit s)]
  | .app (.const ``List _) (.const ``Char _) => #[mkApp (mkConst ``String.toList) (mkStrLit s)]
  | _ => #[]

/-- What the values of a call have in common. -/
inductive Alike where
  | nothing
  /-- One of `sizes`, and which of the choices among the values that have one. -/
  | size (k turn : Nat)
  /-- One of `texts`, and which of the choices among its places and parts. -/
  | text (s : String) (turn : Nat)
  /-- The deep value number `turn` for every parameter that can be one, then for the first one alone. -/
  | deep (turn : Nat)

/-- The arguments of one call, and its type. `odd`: values written by hand, and instances that keep no law. `alike`: a call whose values
belong together. -/
unsafe def pick (type : Expr) (ps : Array Place) (choice : Array Nat) (seed : UInt64) (call : Nat) (odd : Bool := false)
    (alike : Alike := .nothing) : M (Except Lack (Array Expr × Expr)) := do
  modify ({ · with parts := 0, keys := {} })
  let mut turn := match alike with | .nothing => 0 | .size _ n | .text _ n | .deep n => n
  let mut asked := alike matches .nothing
  let mut texted := false
  let next (t : Expr) : MetaM Expr := do if (← action? t).isSome then return t else whnfForall t
  let mut ty ← next type
  let mut args := #[]
  let mut later := #[]
  let mut i := 0
  let mut before? : Option Nat := none
  let lacking (a : Expr) (place : Place) : M Lack := do
    let cls ← forallTelescopeReducing a fun _ r => pure (r.getAppFn.constName?.getD `other)
    return { why := s!"no instance: {cls}", types := place.uses }
  while ty.isForall do
    let a ← closed (strip ty.bindingDomain!)
    let place := ps[i]?.getD {}
    let own ← match alike with
      | .nothing => pure none
      | .size k _ => do
        let some vs ← entry? 1 (← read).sized a | pure none
        let v := vs[turn % vs.size]!.beta #[mkRawNatLit k]
        turn := turn / vs.size
        asked := true
        pure (some v)
      | .text s _ => do
        let vs := inText s (!texted) (← whnfR a)
        if vs.isEmpty then pure none else
        if a.isConstOf ``String then texted := true
        let v := vs[turn % vs.size]!
        turn := turn / vs.size
        asked := true
        pure (some v)
      | .deep _ => do
        let some vs ← entry? 2 (← read).deep a | pure none
        if asked && turn ≥ vs.size then pure none else
        asked := true
        pure vs[turn % vs.size]?
    let v ← if let some v := own then pure v else do
      if place.types > 0 then
        if place.out then mkFreshExprMVar a else
        let fs ← families (← whnfR a)
        let some f := fs[choice[i]!]? | return .error { why := "no type" }
        pure f
      else if ty.bindingInfo!.isInstImplicit || (← isClass' a) then
        let own ← if odd && call % 2 == 1 then
            entry? 3 (← read).lawless a
          else pure none
        if let some vs := own then pure vs[(spread (mixHash seed (hash (call * 31 + i)))).toNat % vs.size]! else
        match ← instance? a with
        | some e => closed e
        | none =>
          if let some vs ← entry? 3 (← read).lawless a then pure vs[(spread (mixHash seed (hash (call * 31 + i)))).toNat % vs.size]! else
          -- a type in it that a later instance gives
          if a.hasExprMVar then
            let v ← mkFreshExprMVar a .syntheticOpaque
            later := later.push (v, place)
            pure v
          else return .error (← lacking a place)
      else if ← isProp' a then
        match ← holds a with
        | some true => pure ()
        | some false => return .error { why := "a condition that does not hold" }
        | none => return .error { why := s!"a condition nothing decides: {a.getAppFn.constName?.getD `other}" }
        pure (mkApp (mkConst ``proof) a)
      -- (what's listed comes in turn, too, so that each value is asked for)
      else if let some vs ← if odd && call % 2 == 0 && !a.isConstOf ``Nat then listed? a else pure none then
        if vs.isEmpty then return .error { why := s!"no value: {a.getAppFn.constName?.getD `other}", types := place.uses }
        pure vs[(call / 2 + 7 * i + (if (← read).close then 50 else 0)) % vs.size]!
      else if let some v ← if odd && !(a.isConstOf ``Nat && usedInDomains ty.bindingBody!) then
          byHand a (mixHash seed (hash (call * 7919 + i))) else pure none then pure v
      else
        let vs ← valuesOf a
        -- a width, a length or a bound of later arguments' types: small, most of the time
        let sizes := if a.isConstOf ``Nat && call % 8 != 7 && usedInDomains ty.bindingBody! then
            vs.filter fun v => (v.nat?.getD 0) ≤ 256 else if a.isConstOf ``Nat && usedInDomains ty.bindingBody! then
            vs.filter fun v => (v.nat?.getD 0) ≤ 65536 else vs
        let wide := (← read).wide && a.isConstOf ``Nat
        let vs := if sizes.isEmpty || wide then vs else sizes
        let made ← if ty.bindingBody!.hasLooseBVars then pure #[] else encoded a ty.bindingBody!
        let vs := if made.isEmpty || call % 4 == 3 then vs else made
        if vs.isEmpty then
          return .error { why := s!"no value: {a.getAppFn.constName?.getD (if a.isForall then `function else `other)}", types := place.uses }
        let h := spread (mixHash (mixHash seed (hash i)) (hash (call * 7919 + i)))
        let vs := match before? with
          | some k => if wide && h.toNat / 1024 % 4 != 0 then #[k, k + 1, k + 1, k + 2, k - 1].map mkRawNatLit |>.map (fun n => mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) n (mkApp (mkConst ``instOfNatNat) n)) else vs
          | none => vs
        -- the first calls go through the longest list in order
        pure (if call < vs.size && (i % 2 == call % 2 || ps.size == 1) then vs[(call + i) % vs.size]! else vs[h.toNat % vs.size]!)
    if a.isConstOf ``Nat then before? := v.nat?
    args := args.push v
    ty ← next (ty.bindingBody!.instantiate1 v)
    i := i + 1
  while !later.isEmpty do
    let mut rest := #[]
    for (v, place) in later do
      match ← trySynthInstance (← instantiateMVars (← inferType v)) with
      | .some e => v.mvarId!.assign e
      | _ => rest := rest.push (v, place)
    if h : rest.size = later.size ∧ 0 < rest.size then
      let l ← lacking (← inferType rest[0].1) rest[0].2
      return .error { l with types := rest.foldl (fun of (_, p) => of ++ p.uses) #[] }
    later := rest
  if !asked || (!(alike matches .deep _) && turn != 0) then return .error { why := "every call of this kind is made" }
  return .ok (← args.mapM (closed ·), ← closed ty)

/-- `b` with each function that it calls named anew. -/
partial def renamed (f : Name → Name) (b : IR.FnBody) : IR.FnBody :=
  match b with
  | .vdecl x t (.fap c ys) b => .vdecl x t (.fap (f c) ys) (renamed f b)
  | .vdecl x t (.pap c ys) b => .vdecl x t (.pap (f c) ys) (renamed f b)
  | .jdecl j xs v b => .jdecl j xs (renamed f v) (renamed f b)
  | .case tid x t cs => .case tid x t (cs.map fun | .ctor i b => .ctor i (renamed f b) | .default b => .default (renamed f b))
  | b => if b.isTerminal then b else b.setBody (renamed f b.body)

/-- An environment with a copy of the code that Lean compiled `n` to, and of the helpers that it made for it (`n._lam_0`, `n._redArg`), under
another name. What else the code calls stays as it is. -/
def withCopy (env : Environment) (n : Name) : Option (Name × Environment) := Id.run do
  let new (m : Name) : Name := if n.isPrefixOf m then m.replacePrefix n (`Calls.copy ++ n) else m
  let some (.fdecl ..) := IR.findEnvDecl env n | return none
  let mut out := env
  let mut todo := #[n, .str n "_boxed"]
  let mut seen : NameSet := {}
  while h : todo.size > 0 do
    let m := todo.back
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some (.fdecl f xs t b i) := IR.findEnvDecl env m then
      out := IR.declMapExt.addEntry out (.fdecl (new f) xs t (renamed new b) i)
      for c in callees b do if n.isPrefixOf c then todo := todo.push c |>.push (.str c "_boxed")
  return some (new n, out)

/-! Functions that are wrong on purpose, each beside the code it should have (`…Code`): a run that doesn't find them has compared nothing. One is
wrong at a few numbers, one as an instance's method, one by a step too few in a monad; the others below by what a comparison can overlook. -/
namespace Planted
@[noinline] def number (n : Nat) : Nat := if n == 4 || n > 2 ^ 64 then 0 else n
@[noinline] def numberCode (n : Nat) : Nat := n
def inst : Repr Nat := ⟨fun n _ => .text (n.repr ++ "")⟩
def instCode : Repr Nat := ⟨fun n _ => .text n.repr ++ .text ""⟩
def steps {m : Type → Type} [Monad m] (x : m Nat) : m Nat := x
def stepsCode {m : Type → Type} [Monad m] (x : m Nat) : m Nat := Bind.bind x fun n => Pure.pure n
/-- Another order of two that are equal in what's sorted by, and that's a number which two hardly ever have alike. -/
@[noinline] def ties (xs : Array (Nat × Nat)) : Array (Nat × Nat) := xs.insertionSort fun a b => key a.1 < key b.1
where key (n : Nat) : Nat := if n < 100 then 0 else n
@[noinline] def tiesCode (xs : Array (Nat × Nat)) : Array (Nat × Nat) := xs.qsort fun a b => ties.key a.1 < ties.key b.1
/-! Functions that leave out what they're for, one for each thing that an action or an environment keeps: what isn't looked at shows as one
that isn't found. -/
def assigns (_ : Expr) : MetaM Unit := discard getMCtx
def assignsCode (e : Expr) : MetaM Unit := do for (n, _) in goals do (⟨n⟩ : MVarId).assign e
def notes (_ : Nat) : CoreM Unit := discard getEnv
def notesCode (n : Nat) : CoreM Unit := modifyEnv fun env => kept.addEntry env n
def closes (_ : Nat) : Tactic.TacticM Unit := discard Tactic.getGoals
def closesCode (_ : Nat) : Tactic.TacticM Unit := Tactic.setGoals []
def sets (_ : Nat) : Command.CommandElabM Unit := discard getEnv
def setsCode (n : Nat) : Command.CommandElabM Unit := Command.modifyScope fun s => { s with opts := s.opts.set `maxRecDepth n }
def opens (_ : Nat) : Command.CommandElabM Unit := discard getEnv
def opensCode (n : Nat) : Command.CommandElabM Unit := modify fun s => { s with scopes := { s.scopes.head! with currNamespace := .num `N n } :: s.scopes }
def informs (_ : Nat) : CoreM Unit := discard getEnv
def informsCode (n : Nat) : CoreM Unit := pushInfoTree (.hole ⟨.num `h n⟩)
def says (_ : Nat) : CoreM Unit := discard getEnv
def saysCode (n : Nat) : CoreM Unit := logInfo m!"{n}"
def declares (_ : Nat) : CoreM Unit := discard getEnv
def declaresCode (n : Nat) : CoreM Unit := addDecl (.axiomDecl { name := .num `declared n, levelParams := [], type := .const ``True [], isUnsafe := false })
def names (_ : Nat) : Term.TermElabM Unit := discard getEnv
def namesCode (n : Nat) : Term.TermElabM Unit := Term.setLevelNames [.num `u n]
def ticks (_ : Nat) : Simp.SimpM Unit := discard getEnv
def ticksCode (n : Nat) : Simp.SimpM Unit := modifyThe Simp.State fun s => { s with numSteps := s.numSteps + n }
def reports (_ : Nat) : Sym.SymM Unit := discard getEnv
def reportsCode (n : Nat) : Sym.SymM Unit := Sym.reportIssue m!"{n}"
def splits (_ : Nat) : Grind.GrindM Unit := discard getEnv
def splitsCode (n : Nat) : Grind.GrindM Unit := modifyThe Grind.State fun s => { s with lastTag := .num `t n }
def solves (_ : Nat) : Grind.GoalM Unit := discard getEnv
def solvesCode (n : Nat) : Grind.GoalM Unit := Grind.Arith.Cutsat.cutsatExt.modifyState fun s => { s with steps := s.steps + n }
def breaks (_ : Nat) : Grind.GoalM Unit := discard getEnv
def breaksCode (n : Nat) : Grind.GoalM Unit := modify fun s => { s with nextDeclIdx := s.nextDeclIdx + n, inconsistent := true }
/-! A goal of another type, an error, a message and a trace that stand elsewhere, a message without its tag, another expected type, and no panic. -/
def asks (_ : Nat) : MetaM Expr := mkFreshExprMVar (mkConst ``Nat)
def asksCode (n : Nat) : MetaM Expr := mkFreshExprMVar (mkConst (if n > 1 then ``Int else ``Nat))
def standing (n : Nat) : Syntax := .atom (.synthetic ⟨n⟩ ⟨n + 1⟩ true) "x"
def errs (_ : Nat) : CoreM Unit := throwErrorAt (standing 5) "x"
def errsCode (n : Nat) : CoreM Unit := throwErrorAt (standing n) "x"
def points (_ : Nat) : CoreM Unit := logInfoAt (standing 5) "x"
def pointsCode (n : Nat) : CoreM Unit := logInfoAt (standing n) "x"
def tags (_ : Nat) : CoreM Unit := logInfo "x"
def tagsCode (n : Nat) : CoreM Unit := logInfo (.tagged (.num `t n) "x")
def traces (_ : Nat) : CoreM Unit := addTrace `t "x"
def tracesCode (n : Nat) : CoreM Unit := addTrace `t m!"{n}"
def expects (_ : Nat) : Term.TermElabM Unit := discard <| Term.addTermInfo (standing 5) (mkConst ``True) (some (.sort .zero))
def expectsCode (n : Nat) : Term.TermElabM Unit := discard <| Term.addTermInfo (standing 5) (mkConst ``True) (some (.sort (.ofNat (n % 3))))
@[noinline] def fails (n : Nat) : Nat := n
@[noinline] def failsCode (n : Nat) : Nat := if n > 3 then dbgTraceVal (panic! "no") + n else n
/-- What's done before an error. -/
def throws (n : Nat) : MetaM Unit := throwError "{n}"
def throwsCode (n : Nat) : MetaM Unit := do assignsCode (.const ``True []); throwError "{n}"
/-! Environments without what was to be written into them: an extension's state with the modules' entries, one without, the state that the kernel's
environment has of one, that of the public view, and whether it's what other modules see. -/
@[noinline] def writes (env : Environment) (_ : Nat) : Environment := env
@[noinline] def writesCode (env : Environment) (n : Nat) : Environment := kept.addEntry env n
@[noinline] def counts (env : Environment) (_ : Nat) : Environment := env
@[noinline] def countsCode (env : Environment) (n : Nat) : Environment := numbers.modifyState env fun m => m + n
@[noinline] def syncs (env : Environment) (n : Nat) : Environment := numbersSync.modifyState (asyncMode := .local) env fun m => m + n
@[noinline] def syncsCode (env : Environment) (n : Nat) : Environment := numbersSync.modifyState env fun m => m + n
@[noinline] def shows (env : Environment) (_ : Nat) : Environment := env
@[noinline] def showsCode (env : Environment) (n : Nat) : Environment :=
  let base := private_field% env base
  private_with% env base (private_with% base «public» (private_field% (private_field% (countsCode env n) base) «private»))
@[noinline] def exports (env : Environment) (_ : Nat) : Environment := env
@[noinline] def exportsCode (env : Environment) (n : Nat) : Environment := env.setExporting (n > 1)
@[extern "abort"] opaque theEnd (n : Nat) : Nat
partial def forever (n : Nat) : Nat := forever (n + 1)
/-- Never comes back from some calls, in Lean's code neither; ends the process in a later one, itself alone. -/
@[noinline] def lost (n : Nat) : Nat := if n == 3 then forever n else if n == 4 then theEnd n else n
@[noinline] def lostCode (n : Nat) : Nat := if n == 3 then forever n else n
/-! Lean's code of these answers only in a program that has threads, as code that waits for a task does: so each is asked in a program of its own. There
the function itself says something else; ends the process; ends it behind right answers; never comes back; or leaves something broken, so that the process
ends in the next call, which is of Lean's code. -/
@[extern "calls_by_itself"] opaque byItself (n : @& Nat) : Bool
@[noinline] def waits (n : Nat) : Nat := if byItself n then (Task.spawn fun _ => n).get else theEnd n
@[noinline] def errsAlone (n : Nat) : Nat := n + 1
@[noinline] def errsAloneCode (n : Nat) : Nat := waits n
@[noinline] def ends (n : Nat) : Nat := theEnd n
@[noinline] def endsCode (n : Nat) : Nat := waits n
@[noinline] def endsLater (n : Nat) : Nat := if n > 2 then theEnd n else n
@[noinline] def endsLaterCode (n : Nat) : Nat := waits n
@[extern "calls_hangs"] opaque hangs (n : @& Nat) : Nat
@[noinline] def hangsCode (n : Nat) : Nat := waits n
@[extern "calls_breaks"] opaque breaksAlone (n : @& Nat) : Nat
@[noinline] def breaksAloneCode (n : Nat) : Nat := waits n
/-- Ends the process as if all was well. -/
@[extern "calls_leaves"] opaque leaves (n : @& Nat) : Nat
@[noinline] def leavesCode (n : Nat) : Nat := n
/-- Another answer than Lean's, whose code says the time beside it. -/
unsafe def timedNow (n : Nat) : Nat × Nat := unsafeBaseIO do return (n, ← IO.monoNanosNow)
@[implemented_by timedNow, noinline] opaque timed (n : Nat) : Nat × Nat
@[noinline] def strays (n : Nat) : Nat × Nat := timed (n + 1)
@[noinline] def straysCode (n : Nat) : Nat × Nat := timed n
/-- Lean's code says one thing and the next time the other, in all calls: that's no comparison. -/
@[extern "calls_tossed"] opaque tossed (n : @& Nat) : Nat
@[noinline] def tosses (n : Nat) : Nat := n + 1
@[noinline] def tossesCode (n : Nat) : Nat := tossed n
/-- The same, and the function says something beside its answer, which is one that Lean's code gives another time. -/
@[noinline] def tossesAloud (n : Nat) : Nat := dbgTrace "aloud" fun _ => n + 1
@[noinline] def tossesAloudCode (n : Nat) : Nat := tossed n
/-- Found by its name in C, as Lake's are. -/
@[noinline] def named (n : Nat) : Nat := n + 1
@[noinline] def namedCode (n : Nat) : Nat := n
/-! Wrong for a number that only a way asks for that's written down; and one whose way is no term, which isn't called. -/
@[noinline] def byWay (n : Nat) : Nat := if n == 1234567890123 then 0 else n
@[noinline] def byWayCode (n : Nat) : Nat := n
@[noinline] def lostWay (n : Nat) : Nat := n + 1
@[noinline] def lostWayCode (n : Nat) : Nat := n
def ways : List (String × List String) :=
  [("Calls.Planted.byWay", ["fun n : Nat => F (1234567890120 + n % 7)"]), ("Calls.Planted.lostWay", ["fun n : Nat => F n n"])]
/-- Ends the process the first time alone, and is right when it's asked again: as code does that has written where it shouldn't. -/
@[extern "calls_once"] opaque once (n : @& Nat) : Nat
@[noinline] def onceCode (n : Nat) : Nat := n
/-! Where Lean's code says something else each time: in the first run alone, an answer that it never gives; and an end of the process behind one that it does
give, when the function is asked for it once more. -/
@[extern "calls_astray"] opaque astray (n : @& Nat) : Nat
@[noinline] def astrayCode (n : Nat) : Nat := tossed n
@[extern "calls_turned"] opaque turned (n : @& Nat) : Nat
@[extern "calls_ends_beside"] opaque endsBeside (n : @& Nat) : Nat
@[noinline] def endsBesideCode (n : Nat) : Nat := turned n
/-- Answers right and leaves something broken: the process ends behind its last call, before the next function is made. -/
@[extern "calls_breaks_behind"] opaque breaksBehind (n : @& Nat) : Nat
@[noinline] def breaksBehindCode (n : Nat) : Nat := n
/-! Right, and late with one number the first time, among many and in a program of its own: a slow machine, and no difference. -/
@[extern "calls_slow"] opaque slow (n : @& Nat) : Nat
@[noinline] def slowCode (n : Nat) : Nat := n
@[extern "calls_slow"] opaque slowAlone (n : @& Nat) : Nat
@[noinline] def slowAloneCode (n : Nat) : Nat := waits n
/-- Answers right and leaves something broken: the process ends in the next call, which is of Lean's code. -/
@[extern "calls_breaks"] opaque behind (n : @& Nat) : Nat
@[noinline] def behindCode (n : Nat) : Nat := n
/-! What lies far inside an answer: 60 levels down, behind 3000 elements of a list, behind 1500 parts of an object and 1000 bytes of a text that are
shown as they lie in memory. -/
def down : Nat → Nat → Json | 0, last => .num last | n + 1, last => .arr #[down n last]
@[noinline] def deep (_ : Nat) : Json := down 60 1
@[noinline] def deepCode (_ : Nat) : Json := down 60 2
@[noinline] def far (_ : Nat) : List Nat := (List.range 3500).set 3400 0
@[noinline] def farCode (_ : Nat) : List Nat := List.range 3500
/-- As text, an object with 2500 parts whose last one is another. -/
@[noinline] def inside (_ : Nat) : String := raw (((Array.range 2500).map fun n => #[n]).push #[1])
@[noinline] def insideCode (_ : Nat) : String := raw (((Array.range 2500).map fun n => #[n]).push #[2])
/-! Terms that are printed alike: by what an arrow's variable is called, and by where a syntax in a note stands. -/
@[noinline] def arrow (_ : Nat) : Expr := .forallE `a (mkConst ``Nat) (mkConst ``Nat) .default
@[noinline] def arrowCode (_ : Nat) : Expr := .forallE `b (mkConst ``Nat) (mkConst ``Nat) .default
@[noinline] def note (_ : Nat) : Expr := .mdata (({} : MData).insert `a (.ofSyntax (.atom (.synthetic ⟨3⟩ ⟨5⟩) "z"))) (mkNatLit 1)
@[noinline] def noteCode (_ : Nat) : Expr := .mdata (({} : MData).insert `a (.ofSyntax (.atom (.synthetic ⟨4⟩ ⟨5⟩) "z"))) (mkNatLit 1)
@[noinline] def text (_ : Nat) : String := raw ("".pushn 'a' 3000 ++ "b")
@[noinline] def textCode (_ : Nat) : String := raw ("".pushn 'a' 3000 ++ "c")
end Planted

/-- The object that this program has under the name `symbol` in C (ports-helpers.c): a function of `params` parameters, or, with none, a constant's
value, `bits` wide (0: an object). -/
@[extern "calls_by_name"] opaque byName? (symbol : @& String) (params bits : @& Nat) : Option Any

/-- The Rust function for `n`, one of Lake's: `lean` has these for `lake`, and hides them from the files that it runs. So it's got by its name in C. -/
unsafe def lakes (env : Environment) (n : Name) : M Any := do
  let some (.fdecl _ xs t ..) := IR.findEnvDecl env n | leave "no code"
  let n := if (IR.findEnvDecl env (.str n "_boxed")).isSome then .str n "_boxed" else n
  let bits := match t with
    | .uint8 => 8 | .uint16 => 16 | .uint32 => 32 | .uint64 => 64 | .usize => 65 | .float => 66 | .float32 => 67
    | _ => 0
  let some f := byName? (n.mangle "l_") xs.size bits | leave "no Rust function of its name in C"
  return f

/-- Lean's code of `name` and the function itself, as objects; `whole`: the method that is called, of the instance `name`. -/
unsafe def twice (name : Name) (whole : Option Expr) : M (Any × Any) := do
  -- (of the imported environment: this file's own waits for tasks)
  let env := (← getEnv).importEnv?.getD (← getEnv)
  let of := if `Calls.Planted |>.isPrefixOf name then name.appendAfter "Code" else name
  let some (copy, env) := withCopy env of | leave "no code"
  let get (n : Name) : M Any := do
    match env.evalConst Any (← getOptions) n (checkMeta := false) with
    | .ok f => return f
    | .error e => leave e
  let the (f : Any) : M Any := do
    match whole with
    | some m => return (unsafeCast (← eval m) : Any → Any) f
    | none => return f
  return (← the (← get copy), ← the (← if isLakes env name || name == ``Planted.named then lakes env name else get name))

/-- `f` applied to `args`, objects as compiled code passes them. -/
unsafe def applyAll (f : Any) (args : Array Any) : Any := Id.run do
  let mut f := f
  for a in args do f := (unsafeCast f : Any → Any) a
  return f

/-- `whole`: `f` is a method of the instance `name`, and `whole` makes it of the instance. -/
unsafe def callOne (name : Name) (seed : UInt64) (out : IO.FS.Stream) (calls from_ base : Nat) (skip : Nat → Bool) (f type : Expr)
    (whole : Option Expr := none) : M Unit := do
  let (acts, why?) ← forallBoundedTelescope type (← arity type) fun _ r => do
    if (← action? r).isSome then return (true, none)
    if r.isSort then return (false, some "makes a type")
    if ← isProp r then return (false, some "a proof")
    return (false, if [``EIO, ``BaseIO, ``IO, ``ST, ``EST].any r.getAppFn.isConstOf then some "input or output" else none)
  if let some why := why? then leave why
  modify ({ · with acts, inPart := #[], impure := (type.find? (·.isConstOf ``Compiler.LCNF.Purity.impure)).isSome,
                   markdown := (type.find? fun e => e.isConst && (`Lean.Markdown).isPrefixOf e.constName!).isSome })
  let ps ← places type
  if (← read).again && ps.all (·.types == 0) then leave "the same calls as for the type before"
  if (← read).wide then
    let mut t := type
    let mut any := false
    while t.isForall do
      if (strip t.bindingDomain!).isConstOf ``Nat && usedInDomains t.bindingBody! then any := true
      t := t.bindingBody!
    unless any do leave "no number that a later argument's type speaks of"
  let seed := mixHash name.hash seed
  -- the types the calls take in turn: the run's own; where an instance or a value is missing, up to four others
  let mut choices := #[]
  let mut why := "no call's conditions hold"
  let mut choice := ps.map fun _ => 0
  let mut probe := 0
  let mut of := #[]
  for _ in [:400] do
    match ← pick type ps choice seed probe with
    | .ok _ =>
      choices := choices.push choice
      if of.isEmpty || choices.size == 4 then break
    | .error l =>
      if l.types.isEmpty then
        -- another call's arguments
        why := l.why
        probe := probe + 1
        if probe < 24 then continue
        if choices.isEmpty then leave why else break
      if choices.isEmpty then why := l.why
      of := l.types.foldl (fun of i => if of.contains i then of else of.push i) of
    let some c := next ps choice of | break
    choice := c
  if choices.isEmpty then leave why
  let fn ← eval (← closed f)
  -- code that calls it by its name, with its arguments as they are passed there
  let caller ← forallBoundedTelescope type (← arity type) fun xs _ => do closed (← mkLambdaFVars xs (mkAppN f xs))
  let caller ← if ps.isEmpty then pure fn else try eval caller catch _ => pure fn
  -- the function's own code: the compiler puts an `@[inline]` one's definition in the place of a call, and in the place of its name
  let raw ← match f with
    -- (of the imported environment: this file's own waits for tasks, and a forked program has no threads that would run them)
    | .const n _ => match ((← getEnv).importEnv?.getD (← getEnv)).evalConst Any (← getOptions) n (checkMeta := false) with
      | .ok v => pure (if ps.isEmpty then fn else v)
      | .error _ => pure fn
    | _ => pure fn
  let both ← if (← read).byCode then some <$> twice name whole else pure none
  let terms := (← simprocTerms? type).getD #[]
  -- (without a parameter, the same again and again)
  let calls := if ps.isEmpty then min calls 2 else calls + terms.size
  unless ps.isEmpty do out.putStrLn s!"@ {calls}\t{name}"
  let byHandOnly := (← read).hand
  let close := (← read).close
  let near := (← read).near || byHandOnly
  let terms := if byHandOnly then #[] else terms
  let long := if ps.isEmpty || near then 0 else sizes.length * 25
  -- which of the parameters have values in a text, and whether one can be deep
  let deepTypes := (← read).deep.map (·.1)
  let (kinds, deep) ← forallBoundedTelescope type (← arity type) fun xs _ => do
    let kinds ← xs.mapM fun x => do whnfR (strip (← inferType x))
    let deep ← kinds.anyM fun a => deepTypes.anyM fun t => withReducible (isDefEq t a)
    return (kinds, deep)
  let texts := if !near && kinds.any fun t => [``String, ``String.Pos.Raw, ``Substring.Raw, ``String.Slice].any t.isConstOf then texts else #[]
  let deep := if deep && !near then 2 * deepExprs.size else 0
  let first := calls + long
  let last := first + texts.size * perText
  let mut bad := ""
  let mut good := false
  for n in [from_ - base:last + deep] do
    if ← enough (← read).byCode then
      out.putStrLn "! 0\tgiven up after half a minute, or a whole one in a program of its own"
      break
    let call := base + n
    if skip call then continue
    -- (what the arguments take is this call's)
    atCall (2 * call)
    let types := choices[n % choices.size]!
    let hand ← if (byHandOnly || n % 3 == 1) && n < calls then
        do
          modify ({ · with zeros := !close && if byHandOnly then n % 16 == 3 else n % 12 == 4, limit := if n % 8 < 5 then 2 ^ 64 else if n % 8 < 7 then 2 ^ 63 else 2 ^ 32 })
          try pick type ps types seed n (odd := true) catch _ => pure (.error { why := "" })
      else pure (.error { why := "" })
    let own ← match terms[n]? with
      | some e => pure (.ok (#[e], (← whnfForall type).bindingBody!.instantiate1 e))
      | none =>
        if last ≤ n then pick type ps types seed n (alike := .deep (n - last))
        else if first ≤ n then
          let (s, turn) := (texts[(n - first) / perText]!, (n - first) % perText)
          -- all choices where they are few, else some from everywhere among them
          let all := (kinds.foldl (init := (1, true)) fun (k, first) t => (k * max 1 (inText s first t).size, first && !t.isConstOf ``String)).1
          if all ≤ perText && turn ≥ all then continue
          pick type ps types seed n (alike := .text s (if all ≤ perText then turn else turn * 2654435761 % all))
        else if calls ≤ n then pick type ps types seed n (alike := .size sizes[(n - calls) % sizes.length]! ((n - calls) / sizes.length))
        else if hand matches .ok _ then pure hand else pick type ps types seed n
    let .ok (args, ty) := own | continue
    let line : M String := return s!"{name} #{call} {" ".intercalate (← args.toList.mapM fun a => do return s!"({← text a})")}"
    let quiet := both.isSome && !(← read).whole
    let alone := (← read).alone
    let mut answers : Array String := #[]
    let mut elsewhere : Array Any := #[]
    let asked := match both with
      | some (code, port) => [(":", code), ("<", if alone then code else port)]
      | none => [("<", if byHandOnly && n % 2 == 1 || n % 4 == 1 then raw else if n % 4 < 2 then fn else caller)]
    -- Where the two differ, both are asked again, three times, with everything at another address, and Lean's code 40 times more: what it says
    -- otherwise then goes by an address, or by the time (in a table with eight slots an address comes to the same one four times in a row now and
    -- then). There's nothing to compare if one of its answers is what the function said, and only then. If the function says another time what
    -- Lean's code said, that may be something that seldom happens, and Lean's code gets up to 200 times and two seconds more to say what the
    -- function said. The difference is written before all that: the program can end in it.
    let more := if both.isSome then (List.replicate 3 asked).flatten ++ List.replicate 200 asked[0]! else []
    let mut varies := false
    let mut agreed := false
    let mut others : Array String := #[] -- what Lean's code said otherwise, 30 at most
    -- What's compared from the third time on. Where the two gave two answers, what a call prints isn't part of one: Lean's code gives the function's answer
    -- another time with words of its own. (Where they gave one, and only the prints differ, these are all there is to compare.)
    let answerOf (a : String) : String := (a.splitOn "; it prints: ")[0]!
    let mut compared : String → String := id
    let mut tries := 0
    let begun ← IO.monoMsNow
    for ((mark, f), k) in (asked ++ more).zipIdx do
      if k == 2 then
        if answers[0]? == answers[1]? then break
        if answers[0]?.map answerOf != answers[1]?.map answerOf then compared := answerOf
        if quiet then out.putStrLn s!"> {call}\t{← line}\n: {call}\t{answers[0]!}\n< {call}\t{answers[1]!}"; out.flush
      if varies || k ≥ 8 && (!agreed && k ≥ 48 || (← IO.monoMsNow) > begun + 2000) then break
      atCall (2 * call + if k < 8 then k % 2 else 0)
      let same ← IO.mkRef {}
      let makes ← try some <$> args.mapM fun a => do if ← isTypeFormer a <||> isProof a then pure (.value (hide 0)) else made a catch e => do
        bad := (← e.toMessageData.toString)
        pure none
      let some makes := makes | break
      good := true
      if k ≥ 2 then for _ in [:min k 5] do for m in makes do elsewhere := elsewhere.push (← m.make none)
      let mut objs := #[]
      for m in makes do objs := objs.push (← m.make (if n % 4 != 3 then some same else none))
      same.set {}
      unless quiet || k > 0 do out.putStrLn s!"> {call}\t{← line}"; out.flush
      let kept := if n % 2 == 1 then objs else #[]
      unseen.set #[]
      discard leftOut
      let before ← done.get
      modify ({ · with deep := last ≤ n })
      let (printed, answer) ← IO.FS.withIsolatedStreams do
        -- (the call is made in here, once this has been done)
        let _ ← IO.getNumHeartbeats
        let few := fun t n => return (← valuesOf t).extract 0 n
        let mut said ← showIt few ty (applyAll f objs)
        for (a, i) in args.zipIdx do
          if a.isAppOfArity ``Log.ref 4 then
            said := said ++ s!"; the reference: {← showIt few a.getAppArgs[1]! (← (unsafeCast objs[i]! : IO.Ref Any).get)}"
        return said
      let ran := (← done.get) - before
      let answer := if ran == 0 then answer else s!"{answer}; {ran} of the actions it was given are done"
      -- (which assertions failed)
      let mut failed := #[]
      for l in (printed.splitOn "\n") do
        if l.startsWith "PANIC at " then
          let w := " ".intercalate (((l.drop 9).toString.splitOn " ").take 2)
          unless failed.contains w || failed.size > 7 do failed := failed.push w
      unless failed.isEmpty || both.isSome do out.putStrLn s!"~ {call}\t{"; ".intercalate failed.toList}"
      let answer := answer.replace (← toolchain) "<toolchain>"
      let cut (most : Nat) (s : String) := if s.length > most then s!"{s.take most}… {s.length} {hash s}" else s
      let answer := cut 4000 answer
      -- (what a call prints is seen, too: a panic most of all)
      let answer := if printed.isEmpty || both.isNone then answer else s!"{answer}; it prints: {cut 1500 (renumber printed)}"
      if (← leftOut) &&& 1 != 0 then notShown "the rest of an object of more than 200000 parts"
      let answer := match ← unseen.get with
        | #[] => answer
        | what => s!"{answer}⟪not shown: {"; ".intercalate what.toList}⟫"
      let answer := (answer.replace "\\" "\\\\").replace "\n" "\\n"
      if k ≥ 2 then
        if k < 8 && k % 2 == 1 then agreed := agreed || some (compared answer) == answers[0]?.map compared
        else
          tries := tries + 1
          varies := varies || some (compared answer) == answers[1]?.map compared
          if some (compared answer) != answers[0]?.map compared && others.size < 30 && !others.contains answer then others := others.push answer
      else
        answers := answers.push answer
        if quiet then
          for what in ← unseen.get do
            unless (← get).inPart.contains what do
              modify fun s => { s with inPart := s.inPart.push what }
              out.putStrLn s!"? {call}\t{what}"
        else out.putStrLn s!"{mark} {call}\t{answer}"; out.flush
      if (hide kept).size > 1000 || (hide elsewhere).size > 1000000 then out.putStrLn "never"
    if quiet && answers.size == 2 && answers[0]? == answers[1]? then out.putStrLn s!"+ {call}\t"; out.flush
    if varies then out.putStrLn s!"* {call}\t{← line}"; out.flush
    else if !others.isEmpty then
      out.putStrLn s!"< {call}\t(Lean's code gives {others.size + 1} answers in {tries + 1} tries, and never this) {answers[1]!}"; out.flush
    else if agreed then out.putStrLn s!"< {call}\t(another time as Lean's code) {answers[1]!}"; out.flush
  unless good || bad.isEmpty do leave bad

/-- The name that is printed as `s`, one that a macro made too. -/
def nameOf (s : String) : Name := Id.run do
  let mut n := Name.anonymous
  let mut part := ""
  let mut quoted := false
  let mut plain := true
  for c in s.toList ++ ['.'] do
    if c == '«' then quoted := true; plain := false
    else if c == '»' then quoted := false
    else if c == '.' && !quoted then
      n := if plain && !part.isEmpty && part.all Char.isDigit then .num n part.toNat! else .str n part
      part := ""
      plain := true
    else part := part.push c
  return n

/-- `f` with its levels as this program calls it, and its type: a parameter that is itself a type's sort is `Type`, not `Prop`. -/
def leveled (name : Name) : MetaM (Expr × Expr) := do
  let info ← getConstInfo name
  let us := info.levelParams.map fun u =>
    if (info.type.find? (· == .sort (.param u))).isSome then Level.succ .zero else .zero
  return (mkConst name us, ← instantiateTypeLevelParams info.toConstantVal us)

/-- `ways` (ports-ways.lean) for the functions `names`, each a function of the function: `fun F a b => …`; and why one of them is no term, if one isn't:
then the function isn't called at all, and the run fails. -/
unsafe def waysOf (ways : List (String × List String)) (names : Array Name) : Elab.TermElabM (NameMap (Array Expr × String)) := do
  let mut out := {}
  for (n, ws) in ways do
    let name := nameOf n
    unless names.contains name && (← getEnv).contains name do continue
    let (_, type) ← leveled name
    let mut es := #[]
    let mut no := ""
    for w in ws do
      let messages := (← getThe Core.State).messages
      try
        let .ok stx := Parser.runParserCategory (← getEnv) `term w | throwError "no term"
        let whole ← withLocalDeclD `F type fun x => do
          let e ← Term.withSynthesize (Term.elabTerm stx none)
          closed (← mkLambdaFVars #[x] (← instantiateMVars e))
        if whole.hasSorry || whole.hasMVar then throwError "{(← getThe Core.State).messages.toList.map (·.data)}"
        es := es.push whole
      catch e => no := s!"a way that is written down for it is no term: {((← e.toMessageData.toString).replace "\n" " ").take 300}"
      modifyThe Core.State ({ · with messages })
    out := out.insert name (es, no)
  return out

unsafe def numberNow {α : Sort u} (a : α) : Any := unsafeCast (PLift.up a)
@[implemented_by numberNow, noinline] opaque number {α : Sort u} (a : α) : Any
/-- An object as text, whatever its type says of it. -/
@[noinline] def objectOf {α : Sort u} (a : α) : String := raw (number a)

/-- The calls of `name`, or of the methods of the class it makes, or those that there are ways for. -/
unsafe def callAll (name : Name) (seed : UInt64) (out : IO.FS.Stream) (calls from_ : Nat) (skip : Nat → Bool) : M Unit := do
  let (f, type) ← leveled name
  if let some (ways, no) := (← read).ways.find? name then
    unless no.isEmpty do leave no
    out.putStrLn "$ 0\t"
    for (whole, k) in ways.zipIdx do
      let f := whole.beta #[f]
      callOne name seed out calls from_ (k * 100000) skip f (← closed (← inferType f)) (some whole)
    return
  let methods ← forallTelescopeReducing type fun xs r => do
    let some cls ← isClass? r | return #[]
    let some info := getStructureInfo? (← getEnv) cls | return #[]
    -- (the instance as an object: its own closures, not its methods' definitions put in place of them)
    let e ← mkAppM ``hide #[mkAppN f xs]
    let mut out := #[]
    -- (a parent class is a field that has methods)
    let mut todo := #[(e, info)]
    for k in [:40] do
      let some (e, info) := todo[k]? | break
      for field in info.fieldNames do
        try
          let m ← mkProjection e field
          if ← isProof m then continue
          if ← isType m then continue
          if let some cls ← isClass? (← inferType m) then
            if let some info := getStructureInfo? (← getEnv) cls then
              todo := todo.push (m, info)
              continue
          let e ← mkLambdaFVars xs m
          let whole ← withLocalDeclD `whole type fun w => do mkLambdaFVars #[w] (e.replace fun x => if x == f then some w else none)
          out := out.push (← closed e, ← closed whole)
        catch _ => pure ()
    return out
  if !methods.isEmpty then
    let mut whys := #[]
    for ((m, whole), k) in methods.zipIdx do
      let why? : Option String ← tryCatchRuntimeEx
        (do callOne name seed out calls from_ (k * 100000) skip m (← closed (← inferType m)) (some whole); return none)
        (fun e => do return some (← e.toMessageData.toString))
      if let some why := why? then whys := whys.push why
    if whys.size < methods.size then return
    -- (one that only names a proposition or a type, `LE Nat`, is an object all the same)
    if let some why := whys.find? fun w => w != "makes a type" && w != "a proof" then throwError why
    let whole ← withLocalDeclD `F type fun x => do
      forallBoundedTelescope type (← arity type) fun xs _ => do
        mkLambdaFVars #[x] (← mkLambdaFVars xs (← mkAppOptM ``objectOf #[none, some (mkAppN x xs)]))
    let f := whole.beta #[f]
    callOne name seed out calls from_ 0 skip f (← closed (← inferType f)) (some whole)
    return
  callOne name seed out calls from_ 0 skip f type

/-- Types and their values, as terms; `of`: what the values are of, where it isn't the type itself. -/
unsafe def terms (l : List (String × List String)) (of : Expr → MetaM Expr := pure) : Elab.TermElabM (Array (Expr × Array Expr)) := do
  let mut out := #[]
  for (ty, vs) in l do
    let parse (s : String) : Elab.TermElabM Syntax := do
      match Parser.runParserCategory (← getEnv) `term s with
      | .ok s => return s
      | .error e => throwError "{s}: {e}"
    let t ← Elab.Term.elabType (← parse ty)
    let mut es := #[]
    for v in vs do
      let e ← Elab.Term.elabTermEnsuringType (← parse v) (← of t)
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let e ← closed e
      if e.hasSorry then throwError "{ty}: {v}: {(← getThe Core.State).messages.toList.map (·.data)}"
      es := es.push e
    out := out.push (← closed t, es)
  return out

/-- `terms`, each value by itself: one that this version doesn't take is left out, and said to be. -/
unsafe def termsLoose (l : List (String × List String)) : Elab.TermElabM (Array (Expr × Array Expr) × Array String) := do
  let mut out := #[]
  let mut left := #[]
  for (ty, vs) in l do
    for v in vs do
      let messages := (← getThe Core.State).messages
      let r ← try terms [(ty, [v])] catch e =>
        left := left.push s!"{ty}: {v.take 60}: {((← e.toMessageData.toString).replace "\n" " ").take 200}"
        pure #[]
      modifyThe Core.State ({ · with messages })
      for (t, es) in r do
        match out.findIdx? (·.1 == t) with
        | some i => out := out.modify i fun (t, old) => (t, old ++ es)
        | none => out := out.push (t, es)
  return (out, left)


/-! Many programs out of one (ports-helpers.c). -/
@[extern "calls_crowd"] opaque crowd (jobs seconds megabytes ends : @& Nat) (dir : @& String) : BaseIO Nat
@[extern "calls_next"] opaque nextName (size : @& Nat) : BaseIO Nat
@[extern "calls_from"] opaque fromCall : BaseIO Nat
@[extern "calls_leave"] opaque leaveNow : BaseIO Unit

/-- What the environment variable `CALLS` says (see above), in the environment of the file that asks for it; `one`: what is done with each name;
`values`: that file's own, as `handMade`. -/
unsafe def runWith (one : String → UInt64 → IO.FS.Stream → Nat → Nat → (Nat → Bool) → M Unit) (more : List String → Command.CommandElabM Bool)
    (values ways : List (String × List String)) : Command.CommandElabM Unit := do
  -- (a command's own standard output becomes a message)
  let out := IO.FS.Stream.ofHandle (← IO.FS.Handle.mk "/dev/stdout" .write)
  let args := ((← IO.getEnv "CALLS").getD "").splitOn "\t"
  if let ["list", roots] := args then
    let (names, others) ← Command.liftTermElabM (callable ((roots.splitOn ",").map String.toName))
    for n in names do out.putStrLn (toString n)
    for (why, ns) in others do
      out.putStrLn s!"# {ns.size}\t{why}"
      for n in ns do out.putStrLn s!"- {n}\t{why}"
    out.flush
    return
  if ← more args then return
  let (crowd?, args) := match args with
    | "crowd" :: jobs :: seconds :: megabytes :: ends :: dir :: args =>
      (some (jobs.toNat!, seconds.toNat!, megabytes.toNat!, ends.toNat!, dir), args)
    | args => (none, args)
  let alone := args.head? == some "alone"
  threads.set crowd?.isNone
  let (byCode, whole, args) := match args with
    | "code" :: args => (true, false, "run" :: args)
    | "whole" :: args | "alone" :: args => (true, true, "run" :: args)
    | args => (false, true, args)
  let ["run", list, param, calls, seed, first, from_, skip] := args | throwError "CALLS: {args}"
  let again := param.startsWith "again "
  let wide := param.startsWith "wide "
  let close := param.startsWith "close "
  let hand := param.startsWith "hand " || close
  let bits? := if close then some 64 else if wide || param.startsWith "near " then (param.drop 5).toNat? else none
  let param := if close then "Nat" else if hand then (param.drop 5).toString else if bits?.isSome then "Nat" else if again then (param.drop 6).toString else param
  let numbers := (bits?.map near).getD []
  let table := numbers ++ table.filter fun (t, _) => !numbers.any (·.1 == t)
  let names ← IO.FS.lines list
  -- the calls not to make, by the function's index; and where some are named `only`, those alone
  let mut skips : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut onlys : Std.HashMap Nat (Std.HashSet Nat) := {}
  for l in ← IO.FS.lines skip do
    match l.splitOn " " with
    | [i, c] => skips := skips.insert i.toNat! ((skips.getD i.toNat! {}).insert c.toNat!)
    | ["only", i, c] => onlys := onlys.insert i.toNat! ((onlys.getD i.toNat! {}).insert c.toNat!)
    | _ => continue
  let skip (i call : Nat) : Bool := (skips.getD i {}).contains call || onlys[i]?.any (!·.contains call)
  let go : Elab.TermElabM Unit := do
    let env ← getEnv
    let mut es := {}
    for e in exprs do
      let .ok stx := Parser.runParserCategory env `term e | throwError "{e}: no term"
      let e' ← withLCtx variables #[] do instantiateMVars (← Term.elabTermAndSynthesize stx none)
      if e'.hasSorry || e'.hasMVar then throwError "{e}: {e'}"
      es := es.insert e e'
    let mut nodes : Std.HashMap Name (Array Syntax) := {}
    for (cat, s) in syntaxes do
      let .ok stx := Parser.runParserCategory env cat s | continue
      nodes := nodes.insert cat ((nodes.getD cat #[]).push stx)
      for part in stx.topDown do
        let known := nodes.getD part.getKind #[]
        if known.size < 6 && part.getKind != cat && !known.any (· == part) then nodes := nodes.insert part.getKind (known.push part)
    let empty ← mkEmptyEnvironment
    given.set { env? := some env, empty? := some empty, exprs := es, nodes }
    -- (slean's have other parts)
    unless rawSkip env == "" && rawSkip empty == "" do throwError "no room"
    let (hands, left) ← termsLoose (handMade ++ values)
    let table := (← terms table) ++ hands
    for l in left do out.putStrLn s!"# {l}"
    let deep ← terms deep
    let sized ← terms (sized.map fun (t, vs) => (t, vs.map fun v => s!"fun k : Nat => ({v} : {t})")) (fun t => mkArrow (mkConst ``Nat) t)
    let types := (← terms [("Type", param :: others)])[0]!.2
    let functors := (← terms [("Type → Type", if hand then "Calls.Log" :: functors else functors)])[0]!.2
    let damage ← terms damage
    let lawless := (← lawless.mapM fun l => do try terms [l] catch _ => return #[]).toArray.flatten
    let start := ((← getEnv), (← getThe Core.State).auxDeclNGen)
    given.modify ({ · with start? := some start })
    -- (behind that, since which ways are asked for differs from one run to the next, and what an action says of its environment mustn't)
    let ways ← waysOf (Planted.ways ++ ways) (names.map nameOf)
    let mut st : State := {}
    let own ← getEnv
    if let some (jobs, seconds, megabytes, ends, dir) := crowd? then
      let k ← crowd jobs seconds megabytes ends dir
      let out := IO.FS.Stream.ofHandle (← IO.FS.Handle.mk s!"{dir}/out.{k}" .append)
      -- (its forerunner may have ended in the middle of a line)
      out.putStrLn ""
      repeat
        let i ← nextName names.size
        let some n := names[i]? | break
        out.putStrLn s!"= {i}\t{n}"; out.flush
        let from_ ← fromCall
        setEnv own
        modifyThe Core.State fun s => { s with messages := {} }
        let act : M (Option String) := tryCatchRuntimeEx
          (do one n seed.toNat!.toUInt64 out calls.toNat! from_ (skip i); pure none)
          (fun e => do return some (← e.toMessageData.toString))
        let (r, st') ← act.run { types, functors, table, sized, deep, damage, lawless, ways, again, near := bits?.isSome, wide, hand, close, byCode, whole, alone } |>.run st
        st := st'
        if let some e := r then out.putStrLn s!"! {i}\t{(e.replace "\n" " ").take 200}"
      out.flush
      leaveNow
    for h : i in [first.toNat!:names.size] do
      let n := names[i]
      out.putStrLn s!"= {i}\t{n}"; out.flush
      let from_ := if i == first.toNat! then from_.toNat! else 0
      -- an error logged for the function before would make the interpreter refuse this one's code
      modifyThe Core.State fun s => { s with messages := {} }
      let act : M (Option String) := tryCatchRuntimeEx
        (do one n seed.toNat!.toUInt64 out calls.toNat! from_ (skip i); pure none)
        (fun e => do return some (← e.toMessageData.toString))
      let (r, st') ← act.run { types, functors, table, sized, deep, damage, lawless, ways, again, near := bits?.isSome, wide, hand, close, byCode, whole, alone } |>.run st
      st := st'
      if let some e := r then out.putStrLn s!"! {i}\t{(e.replace "\n" " ").take 200}"
    out.putStrLn "."
    out.flush
  Command.liftTermElabM go

/-- `values`: types and their values, beside `handMade`; `ways`: ways to call a function (`waysOf`). -/
unsafe def run (values ways : List (String × List String) := []) : Command.CommandElabM Unit :=
  runWith (fun n => callAll (nameOf n)) (fun _ => return false) values ways

end Calls
