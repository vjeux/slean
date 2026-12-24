/-
spec 002 FR36: what Lean's functions that are generic over a monad ask of it, in order (as in monad_steps_of_single_functions.lean):
the ones that read an environment, build a ring's operations, run a macro, elaborate an attribute, abstract a proof or go over a
directory.
-/
import Lean
open Lean Meta Elab Command

structure Log (α : Type) where
  log : String
  val : Option α
def cat (n : String) (xs : List String) : String :=
  let s := s!"{n}({",".intercalate xs})"
  if s.length ≤ 300 then s else s!"{s.take 60}..{s.length} {hash s}"
instance : Monad Log where
  pure x := ⟨"p", some x⟩
  bind x f := match x.val with
    | some a => let y := f a; ⟨cat "b" [x.log, y.log], y.val⟩
    | none => ⟨cat "b" [x.log], none⟩
  map f x := ⟨cat "m" [x.log], x.val.map f⟩
  mapConst a x := ⟨cat "c" [x.log], x.val.map fun _ => a⟩
  seq f x := let y := x (); ⟨cat "s" [f.log, y.log], do return (← f.val) (← y.val)⟩
  seqLeft x y := let y := y (); ⟨cat "l" [x.log, y.log], do let a ← x.val; let _ ← y.val; return a⟩
  seqRight x y := let y := y (); ⟨cat "r" [x.log, y.log], do let _ ← x.val; y.val⟩
def step {α : Type} (s : String) (a : α) : Log α := ⟨s, some a⟩
def say [ToString α] (what : String) (x : Log α) : IO Unit := IO.println s!"{what}: {x.val} {x.log}"
instance : ToString PUnit := ⟨fun _ => "()"⟩

-- the monad's other operations, each a step with a name of its own
instance : MonadExceptOf Exception Log := ⟨fun _ => ⟨"throw", none⟩, fun x h => match x.val with
  | some _ => ⟨cat "try" [x.log], x.val⟩
  | none => let y := h default; ⟨cat "try" [x.log, y.log], y.val⟩⟩
instance : MonadRef Log := ⟨step "ref" (.atom .none "r"), fun s x => ⟨cat s!"at {s.getAtomVal}" [x.log], x.val⟩⟩
instance : AddMessageContext Log := ⟨fun m => step "context" m⟩
instance : MonadError Log := {}
instance : MonadOptions Log := by first | exact ⟨step "options" {}, step "all options" {}⟩ | exact ⟨step "options" {}⟩
def param (i : Nat) : FVarId := ⟨.num `x i⟩
instance : MonadLCtx Log := ⟨step "lctx" ((List.range 4).foldl (fun c i => c.mkLocalDecl (param i) (.mkSimple s!"x{i}") (.sort 0)) {})⟩
unsafe def ranImpl {ω α : Type} (x : ST ω α) : Option α := some (unsafeBaseIO (unsafeCast x))
@[implemented_by ranImpl, noinline] opaque ran {ω α : Type} (x : ST ω α) : Option α
unsafe def newRefImpl {α : Type} [Nonempty α] (a : α) : IO (ST.Ref Unit α) := return unsafeCast (← IO.mkRef a)
@[implemented_by newRefImpl, noinline] opaque newRef {α : Type} [Nonempty α] (a : α) : IO (ST.Ref Unit α)
instance : MonadLift (ST Unit) Log := ⟨fun x => ⟨"st", ran x⟩⟩
instance : STWorld Unit Log := ⟨⟩

unsafe def unitImpl {α : Type} : Option α := some (unsafeCast ())
/-- `()`, where an action whose value is one is lifted and not run. -/
@[implemented_by unitImpl] opaque aUnit {α : Type} : Option α
instance : MonadLift MetaM Log := ⟨fun _ => ⟨"meta", aUnit⟩⟩
instance : MonadLift TermElabM Log := ⟨fun _ => ⟨"term", aUnit⟩⟩
unsafe def ranIOImpl {α : Type} (x : IO α) : Option α := match unsafeIO x with | .ok a => some a | .error _ => none
@[implemented_by ranIOImpl, noinline] opaque ranIO {α : Type} (x : IO α) : Option α
instance : MonadLift IO Log := ⟨fun x => ⟨"io", ranIO x⟩⟩
def traces (n : Nat) : PersistentArray TraceElem := (List.range n).foldl (fun t i => t.push ⟨.missing, m!"trace {i}"⟩) {}
instance : MonadTrace Log :=
  ⟨fun f => step s!"traces {(f { traces := traces 3 }).traces.size}" (), step "trace state" { traces := traces 3 }, step "inherited" {}⟩
@[reducible] def monadEnv (env : Environment) : MonadEnv Log := ⟨step "env" env, fun _ => step "set env" ()⟩
instance : MonadResolveName Log := ⟨step "namespace" `N, step "opened" []⟩
instance : MonadRecDepth Log := ⟨fun d x => ⟨cat s!"depth {d}" [x.log], x.val⟩, step "depth" 1, step "max depth" 100⟩
instance : MonadQuotation Log := { getCurrMacroScope := step "scope" 5, getContext := step "context name" `Ctx, withFreshMacroScope := fun x => ⟨cat "fresh" [x.log], x.val⟩ }
instance : MonadMacroAdapter Log := ⟨step "next scope" 7, fun n => step s!"set next scope {n}" ()⟩
instance : MonadFinally Log := ⟨fun x f => let y := f x.val; ⟨cat "finally" [x.log, y.log], do return (← x.val, ← y.val)⟩⟩
instance : MonadLog Log where
  getRef := getRef
  getFileName := step "file" "f"
  hasErrors := step "errors" false
  logMessage _ := step "message" ()
  getFileMap := step "map" default

class OnEnvironments (m : Type → Type) [Monad m] [MonadEnv m] [MonadError m] [MonadLCtx m] [MonadMacroAdapter m] [MonadRecDepth m]
    [MonadResolveName m] [MonadTrace m] [MonadOptions m] [AddMessageContext m] [MonadLiftT IO m] [MonadLiftT TermElabM m]
    [MonadLiftT MetaM m] [MonadFinally m] [MonadLog m] where
  resolutionOrder : Name → m (Array Name)
  computeOrder : Name → Bool → m StructureResolutionOrderResult
  mergeOrders : Name → Array Name → Bool → m StructureResolutionOrderResult
  parents : Name → m (Array Name)
  isMutualInductive : Syntax → m Bool
  matcherApp : Expr → Bool → m (Option MatcherApp)
  liftMacro : MacroM Nat → m Nat
  attr : Syntax → m Attribute
  attrs : Array Syntax → m (Array Attribute)
  proof : Expr → Bool → m Expr
  overrides : Array Expr → Array Syntax → (FVarId → m Bool) → m (Array Syntax × ExprMap (Syntax × BinderInfo))
  printTraces : m Unit
  modules : System.FilePath → (Name → m PUnit) → m PUnit
@[noinline, nospecialize] instance onEnvironments {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] [MonadLCtx m] [MonadMacroAdapter m]
    [MonadRecDepth m] [MonadResolveName m] [MonadTrace m] [MonadOptions m] [AddMessageContext m] [MonadLiftT IO m] [MonadLiftT TermElabM m]
    [MonadLiftT MetaM m] [MonadFinally m] [MonadLog m] : OnEnvironments m where
  resolutionOrder := getStructureResolutionOrder
  computeOrder := computeStructureResolutionOrder
  mergeOrders := mergeStructureResolutionOrders
  parents := getAllParentStructures
  isMutualInductive := Command.isMutualInductive
  matcherApp e casesOn := matchMatcherApp? e casesOn
  liftMacro := liftMacroM
  attr := elabAttr
  attrs := elabAttrs
  proof e cache := abstractProof e cache
  overrides := Command.elabParamInfoUpdates
  printTraces := printTraces
  modules := forEachModuleInDir

open Sym.Arith in
class OfRings (m : Type → Type) [MonadLiftT MetaM m] [MonadError m] [Monad m] [MonadCanon m] [MonadRing m] [MonadSemiring m] where
  functions : List (String × m Expr)
  num : Int → m Expr
  expr : Array Expr → RingExpr → m Expr
open Sym.Arith in
@[noinline, nospecialize] instance ofRings {m : Type → Type} [MonadLiftT MetaM m] [MonadError m] [Monad m] [MonadCanon m] [MonadRing m]
    [MonadSemiring m] : OfRings m where
  functions := [("add", getAddFn), ("mul", getMulFn), ("sub", getSubFn), ("neg", getNegFn), ("pow", getPowFn), ("intCast", getIntCastFn),
    ("natCast", getNatCastFn), ("add'", getAddFn'), ("mul'", getMulFn'), ("pow'", getPowFn'), ("natCast'", getNatCastFn')] ++
    (by first | exact [("natSMul", getNatSMulFn), ("intSMul", getIntSMulFn), ("natSMul'", getNatSMulFn')] | exact [])
  num := denoteNum
  expr := by first | exact denoteRingExpr' | exact denoteRingExpr

class R0 where a : Nat
class A extends R0 where b : Nat
class B extends R0 where c : Nat
class C extends A, B where d : Nat
class D extends B, A where e : Nat
class E extends C, D where f : Nat
class F extends E, C where g : Nat
inductive T | one | two (n : Nat)
notation:max "own_succ " a:max => Nat.succ a
macro "macro_for_simp" : attr => `(attr| simp)
def T.isOne (t : T) (n : Nat) : Bool := match t, n with | .one, _ => true | .two k, 0 => k == 0 | _, _ => false

def override : Expr × Syntax × BinderInfo → String | (e, s, b) => s!"{e.fvarId!.name} {s} {repr b}"

@[noinline, nospecialize] def run (env : Environment) (l : let _ := monadEnv env; OnEnvironments Log) (matcher casesOn : Expr) (mutuals : Array Syntax) (binders : Syntax)
    (attrs : Array Syntax) : IO Unit := do
  let _ := monadEnv env
  for s in [`R0, `A, `B, `C, `D, `E, `F, `Monad, `Nat, `Lean.Meta.Context] do
    say s!"resolutionOrder {s}" (l.resolutionOrder s)
    say s!"parents {s}" (l.parents s)
    for relaxed in [false, true] do
      let show' (r : StructureResolutionOrderResult) : String := s!"{r.resolutionOrder} {r.conflicts.map fun c => (c.isDirectParent, c.badParent, c.conflicts)}"
      let r := l.computeOrder s relaxed
      say s!"computeOrder {s} {relaxed}" ⟨r.log, r.val.map show'⟩
      let r := l.mergeOrders s #[`C, `D, `R0, `B] relaxed
      say s!"mergeOrders {s} {relaxed}" ⟨r.log, r.val.map show'⟩
  for stx in mutuals do say s!"isMutualInductive {stx.getNumArgs}" (l.isMutualInductive stx)
  for e in [matcher, matcher.appFn!, casesOn, casesOn.appFn!, .const `Nat [], .const `none []] do
    for also in [false, true] do
      let r := l.matcherApp e also
      say s!"matcherApp {e.getAppFn} {also}" ⟨r.log, r.val.map fun a => a.map fun a => (a.matcherName, a.params, a.motive, a.discrs, a.alts, a.remaining)⟩
  let macros : List (String × MacroM Nat) := [("pure", pure 3), ("scope", return (← getThe Macro.State).macroScope), ("trace", do Macro.trace `x "t"; Macro.trace `y "u"; return 1),
    ("fresh", withFreshMacroScope (return (← MonadQuotation.getCurrMacroScope))), ("error", Macro.throwError "e"), ("unsupported", Macro.throwUnsupported),
    ("resolve", return (← Macro.resolveGlobalName `Nat.add).length), ("declared", return if ← Macro.hasDecl `Nat then 1 else 0), ("namespace", return (← Macro.getCurrNamespace).components.length),
    ("expand", return (← expandMacros (← `(¬ a ∧ b ∨ own_succ c))).getNumArgs)]
  for (what, x) in macros do say s!"liftMacro {what}" (l.liftMacro x)
  let shown (a : Attribute) : String := s!"{a.name} {a.stx.getKind}"
  for stx in attrs do
    let r := l.attr stx
    say s!"attr {stx[1].getKind}" ⟨r.log, r.val.map shown⟩
  for n in [0, 1, attrs.size] do
    let r := l.attrs (attrs.extract 0 n)
    say s!"attrs {n}" ⟨r.log, r.val.map fun all => all.map shown⟩
  for e in [.const ``True.intro [], mkApp2 (.const ``sorryAx [.zero]) (.const ``True []) (.const ``true [])] do
    for cache in [true, false] do
      let r := l.proof e cache
      say s!"proof {e.getAppFn} {cache}" ⟨r.log, r.val.map fun _ => ()⟩
  let p (i : Nat) : Expr := .fvar (param i)
  for n in [0, 1, 2, 4, 7] do
    for params in [#[], #[p 0, p 1, p 2]] do
      for known in [3, 1] do
        let r := l.overrides params (binders.getArgs.extract 0 n) fun f => step s!"{f.name}" (f != param known)
        say s!"overrides {n} {params.size} {known}" ⟨r.log, r.val.map fun (rest, o) => s!"{rest.size} {(o.toList.map override).mergeSort}"⟩
  say "printTraces" l.printTraces
  IO.FS.withTempDir fun d => do
    IO.FS.createDirAll (d / "Sub" / "Deep")
    for f in ["A.lean", "B.txt", "Sub/C.lean", "Sub/Deep/D.lean"] do IO.FS.writeFile (d / f) ""
    let r := l.modules d fun n => step s!"{n}" ⟨⟩
    -- (in the order in which the directories give them)
    IO.println s!"modules: {r.log.length} {(r.log.splitOn "io").length} {(r.log.splitOn "Sub.C").length} {(r.log.splitOn "Sub.Deep.D").length}"

open Sym.Arith in
@[noinline, nospecialize] def runRings (l : ∀ (_ : MonadCanon Log) (_ : MonadRing Log) (_ : MonadSemiring Log), OfRings Log) : IO Unit := do
  let c (n : String) : Expr := .const (.mkSimple n) []
  let ring : Ring := { id := 0, type := c "R", u := .zero, ringInst := c "ringInst", semiringInst := c "semiringInst", charInst? := none }
  let full : Ring := { ring with addFn? := some (c "add"), mulFn? := some (c "mul"), negFn? := some (c "neg"), powFn? := some (c "pow"), intCastFn? := some (c "intCast"), subFn? := some (c "sub") }
  let semiring : Semiring := { id := 0, type := c "S", u := .zero, semiringInst := c "semiringInst" }
  let known (r : Ring) : String :=
    let fields : List (Option Expr) := by first
      | exact [r.addFn?, r.mulFn?, r.subFn?, r.negFn?, r.powFn?, r.intCastFn?, r.natCastFn?, r.natSMulFn?, r.intSMulFn?, r.one?]
      | exact [r.addFn?, r.mulFn?, r.subFn?, r.negFn?, r.powFn?, r.intCastFn?, r.natCastFn?]
    s!"{fields.map (·.isSome)}"
  for found in [true, false] do
    for r in [ring, full] do
      let l := l ⟨fun e => step s!"canon {e.getAppFn}" e, fun e => step s!"instance {e.getAppFn}" (if found then some (c "inst") else none)⟩
        ⟨step "ring" r, fun f => step s!"modify {known (f r)}" ()⟩ ⟨step "semiring" semiring, fun _ => step "modify semiring" ()⟩
      for (what, x) in l.functions do say s!"{what} {found} {r.addFn?.isSome}" x
      for n in [0, 3, -4] do say s!"num {n} {found} {r.addFn?.isSome}" (l.num n)
      let x : RingExpr := .add (.mul (.var 0) (.num (-2))) (.sub (.neg (.var 1)) (.pow (.natCast 3) 2))
      for e in [x, .intCast (-3)] do say s!"expr {found} {r.addFn?.isSome}" (l.expr #[c "x", c "y"] e)

run_cmd do
  let env ← getEnv
  let some matcher := (env.find? ``T.isOne).bind fun i => i.value?.bind fun v => v.find? fun e => e.isApp && (e.getAppFn.constName?.any fun n => isMatcherCore env n) && e.getAppNumArgs ≥ 5 | throwError "no matcher"
  let casesOn := mkAppN (.const ``Nat.casesOn [.one]) #[.lam `n (.const ``Nat []) (.const ``Nat []) .default, .bvar 0, .bvar 1, .bvar 2, .bvar 3]
  let two ← `(command| mutual inductive X | a  inductive Y | b end)
  let other ← `(command| mutual inductive X | a  def y := 1 end)
  let none' : Syntax := .node .none ``Parser.Command.mutual #[.atom .none "mutual", .node .none nullKind #[], .atom .none "end"]
  let command ← ofExcept (Parser.runParserCategory env `command "def f (x0) {x2} (x0 x2) ⦃x1⦄ (x3) (y : Nat) {x0} := 1")
  let some binders := command.find? (fun s => s.isOfKind nullKind && s.getNumArgs == 7) | throwError "no binders"
  let l := let _ := monadEnv env; (inferInstance : OnEnvironments Log)
  let attrs := #[← `(attr| simp), ← `(attr| macro_for_simp), ← `(attr| inline), ← `(attr| no_such_attribute), ← `(attr| extern "f"), ← `(attr| app_delab $(mkIdent ``Nat.succ))]
  let kind : Syntax := .node .none ``Parser.Term.attrKind #[.node .none nullKind #[]]
  let attrs := attrs.map fun a => .node .none ``Parser.Term.attrInstance #[kind, a]
  run env l matcher casesOn #[two, other, none'] binders attrs
#eval runRings fun _ _ _ => ofRings
