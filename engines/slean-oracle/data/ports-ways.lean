/-!
Functions that no call can be made for by their types alone (spec 040 FR126): a condition holds only for some arguments, a type is generic over
something of its own, or an answer can't be shown. `values` has values for types that no rule makes one of; `ways` has ways to call the others: `F` is
the function itself, what stands after it are a call's arguments. What a version doesn't have is left out there.
-/
namespace Calls.Ways
open Lean Meta Elab Calls.Log
/-- An object as one of any type: for a function that only hands it on, or a type that nothing says a value of. -/
unsafe def asNow {α : Type} (β : Type) (a : α) : β := unsafeCast a
@[implemented_by asNow, noinline] noncomputable def as {α : Type} (β : Type) (a : α) : β := Classical.choice (proof (Nonempty β))
unsafe def ioNow {α : Type} (x : BaseIO α) : α := unsafeBaseIO x
/-- What an action gives, done anew for each call. -/
@[implemented_by ioNow, noinline] noncomputable def io {α : Type} (x : BaseIO α) : α := Classical.choice (proof (Nonempty α))
unsafe def ioENow {ε α : Type} (x : EIO ε α) : Except ε α := match unsafeEIO x with | .ok a => .ok a | .error e => .error e
@[implemented_by ioENow, noinline] noncomputable def ioE {ε α : Type} (x : EIO ε α) : Except ε α := Classical.choice (proof (Nonempty (Except ε α)))

/-! ### `Std`'s trees, tables and circuits -/
def treeOf (l : List (Nat × Nat)) : Std.DTreeMap Nat (fun _ => Nat) compare := .ofList (l.map fun (a, b) => ⟨a, b⟩) compare
def collision (l : List (Nat × Nat)) : PersistentHashMap.CollisionNode Nat Nat :=
  ⟨.collision (l.toArray.map (·.1)) (l.toArray.map (·.2)) (proof _), proof _⟩
def tableOf (l : List (Nat × Nat)) : PersistentHashMap Nat Nat := l.foldl (fun m (a, b) => m.insert (a * 4611686018427387904) b) {}

section
open Std.Sat Std.Tactic.BVDecide
def formula (n : Nat) : BVLogicalExpr := match n % 6 with
  | 0 => .literal (.bin (.var 0 : BVExpr 8) .eq (.const 3#8))
  | 1 => .literal (.getLsbD (.bin (.var 1 : BVExpr 8) .add (.var 0)) 3)
  | 2 => .not (.literal (.bin (.un .not (.var 2 : BVExpr 4)) .ult (.const 5#4)))
  | 3 => .gate .and (.literal (.bin (.var 0 : BVExpr 8) .eq (.const 3#8))) (.const true)
  | 4 => .ite (.const false) (.literal (.getLsbD (.const 1#8) 0)) (.literal (.bin (.var 0 : BVExpr 8) .eq (.var 1)))
  | _ => .const (n % 2 == 0)
def predicate (n : Nat) : BVPred := match n % 3 with
  | 0 => .bin (.var 0 : BVExpr 8) .eq (.const 3#8)
  | 1 => .getLsbD (.bin (.var 1 : BVExpr 8) .add (.var 0)) (n % 9)
  | _ => .bin (.un .not (.var 2 : BVExpr 4)) .ult (.const 5#4)
def number (w n : Nat) : BVExpr w := match n % 5 with
  | 0 => .var n | 1 => .const (.ofNat w n) | 2 => .bin (.var 0) .add (.const (.ofNat w 3)) | 3 => .un .not (.var 1) | _ => .extract 2 w (.var (w := 20) 7)
/-- A circuit with the first `n` formulas in it, one after the other. -/
def circuit : Nat → AIG BVBit
  | 0 => .empty
  | n + 1 => (BVLogicalExpr.bitblast (.gate .and (formula n) (formula (n + 1)))).aig
/-- Which variable of a formula each bit is, as 4.35.0 and older ones ask for it. -/
def bitsOf (n : Nat) : Std.HashMap BVBit Nat := .ofList ((List.range (n % 30)).map fun k => ({ w := 8, var := k % 5 / 2, idx := ⟨k % 8, Nat.mod_lt _ (by decide)⟩ }, k))
def refOf (a : AIG BVBit) (n : Nat) : a.Ref := ⟨n % a.decls.size, n % 2 == 1, proof _⟩
def showCircuit (a : AIG BVBit) (r : Nat × Bool) : String := s!"{a.decls.size} {hash a.decls} {r}"
end

/-! ### Objects laid out as those of a structure that is private, or whose type holds too much to write down -/
structure Queue where
  kinds : Array Nat
  values : Array Json
  keys : Array String
structure Result where
  toSnapshot : Language.Snapshot
  state : Command.State
  tasks : Array Nat := #[]

/-! ### Well-formed code for the compiler's passes: definitions of Lean's own library, as its own passes leave them before the one that's asked -/
section
open Compiler LCNF
/-- The declaration `n` as Lean's own passes leave it before the pass `stop`, in its `occurrence`: that's one for each group that calls itself. -/
def before (n : Name) (stop : Name) (occurrence : Nat) : CompilerM (Array ((pu : Purity) × Array (Decl pu))) := do
  let manager ← getPassManager
  let part (passes : Array Pass) (s : (pu : Purity) × Array (Decl pu)) : CompilerM (Bool × (pu : Purity) × Array (Decl pu)) := do
    let mut s := s
    for pass in passes do
      if pass.name == stop && pass.occurrence == occurrence then return (true, s)
      let decls ← withPhase pass.phase do s.fst.withAssertPurity pass.phase.toPurity fun h => pass.run (h ▸ s.snd)
      s := ⟨_, decls⟩
    return (false, s)
  let (found, s) ← part manager.basePasses ⟨.pure, markRecDecls #[← toDecl n]⟩
  if found then return #[s]
  let (found, s) ← part manager.monoPasses s
  if found then return #[s]
  let mut out := #[]
  for decls in ← splitScc (s.fst.withAssertPurity .pure fun h => h ▸ s.snd) do
    let (found, s) ← part manager.monoPassesNoLambda ⟨.pure, decls⟩
    if found then out := out.push s; continue
    let (found, s) ← withPhase .impure <| part manager.impurePasses s
    if found then out := out.push s
  return out
/-- The `k`th of the library's definitions that have code, in no order that says anything. -/
def compiled (k : Nat) : CoreM Name := do
  let env ← getEnv
  let mut m := k * 7919 % env.header.moduleData.size
  for _ in [:200] do
    let names := env.header.moduleData[m]!.constNames
    for i in [:20] do
      let n := names[(k * 104729 + i) % max 1 names.size]?.getD .anonymous
      if let some (.defnInfo d) := env.find? n then
        if (IR.findEnvDecl env n).isSome && !n.isInternalDetail && d.value.sizeWithoutSharing < 3000 && !(← Meta.MetaM.run' (Meta.isInstance n)) then return n
    m := (m + 1) % env.header.moduleData.size
  throwError "none"
/-- What `pass` makes of the `k`th definition before the pass `stop`, as Lean prints it, and what's in its declarations besides. -/
def passed {pu : Purity} (k : Nat) (stop : Name) (occurrence : Nat) (phase : Phase) (pass : Array (Decl pu) → CompilerM Format) : CoreM String := do
  let n ← compiled k
  -- (what's saved in the environment meanwhile isn't left there: slean saves a declaration with its variables numbered anew, spec 001 DEC-9)
  let env ← getEnv
  let out ← CompilerM.run do
    let mut out := f!"{n}"
    for s in ← before n stop occurrence do
      out := out ++ .line ++ (← withPhase phase do pass (s.fst.withAssertPurity pu fun h => h ▸ s.snd))
    return out.pretty 160
  setEnv env
  return out
def shown {pu : Purity} (after : Phase) (ds : Array (Decl pu)) : CompilerM Format :=
  withPhase after do
    return .joinSep (← ds.toList.mapM fun d => do return f!"{← ppDecl' (← normalizeFVarIds d) after} {repr d.levelParams} {repr d.safe} {repr d.recursive} {d.params.map fun p => (p.type, p.borrow)} {d.type}") .line
def each {pu pv : Purity} (f : Decl pu → CompilerM (Decl pv)) (after : Phase) (ds : Array (Decl pu)) : CompilerM Format := do
  shown after (← ds.mapM f)
/-- What `f` makes of each declaration, and what it saves of it, both with their variables numbered from the start. -/
def eachSaved {pu : Purity} (f : Decl pu → CompilerM (Decl .impure)) (ds : Array (Decl pu)) : CompilerM Format := do
  let made ← ds.mapM f
  let state := impureExt.getState (← getEnv)
  let saved := made.filterMap fun d => state.find? d.name
  return (← shown .impure made) ++ .line ++ "saved:" ++ .line ++ (← shown .impure saved)
/-- What `inferBorrow` finds, `Q` (its type is private): what Lean's own code makes of the declarations with it. -/
unsafe def inferredNow {Q : Type} (infer : Array (Decl .impure) → CompilerM Q) (ds : Array (Decl .impure)) : CompilerM Format := do
  let q ← infer ds
  match (← getEnv).evalConst (Array (Decl .impure) → Q → CompilerM (Array (Decl .impure))) (← getOptions) (.str (.num (.str (.str (.str (.str (.str .anonymous "_private") "Lean") "Compiler") "LCNF") "InferBorrow") 0) "Lean" ++ `Compiler.LCNF.apply) (checkMeta := false) with
  | .ok apply => shown .impure (← apply ds q)
  | .error e => throwError e
@[implemented_by inferredNow] opaque inferred {Q : Type} (infer : Array (Decl .impure) → CompilerM Q) (ds : Array (Decl .impure)) : CompilerM Format
end

/-- An extension's entries, whatever they are: how many, and each as it lies in memory. -/
def entries : Name × Array EnvExtensionEntry → Name × Nat × String | (n, es) => (n, es.size, Calls.objectOf es)
/-- What `f` says of an environment in which a copy of the `k`th definition of the library was compiled: that module has code of its own. -/
def withCode {α : Type} (k : Nat) (f : Environment → α) : CoreM α := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? (← compiled k) | throwError "none"
  -- (in this thread: one of many programs has no others)
  withOptions (Elab.async.set · false) do
    addDecl (.defnDecl { d with name := `Calls.copy, hints := .abbrev, all := [`Calls.copy] })
    compileDecl (.defnDecl { d with name := `Calls.copy, hints := .abbrev, all := [`Calls.copy] })
  let out := f (← getEnv)
  setEnv env
  return out

/-! ### Instances that `Nat` has none of -/
where_there instance : BudgetedBEq Nat := ⟨fun a b k => .pure (if a == b then .true else if k == 0 then .undef else if a % 3 == b % 3 then .undef else .false)⟩
instance : Language.ToSnapshotTree Nat := ⟨fun n => return { element := { desc := s!"d{n}{(← read).addTrailing.toString}", diagnostics := .empty }, children := #[] }⟩
where_there instance : ImportedDeclKeyedMap.Key Nat := ⟨fun n => .num `k n, fun a b => a < b⟩
where_there instance : Doc.MarkdownInline Nat := ⟨fun go n xs => return #[s!"i{n}"] ++ (← xs.mapM go).flatten⟩
where_there instance : Doc.MarkdownBlock Nat Nat := ⟨fun _ go n xs => return #[s!"b{n}"] ++ (← xs.mapM go).flatten⟩

where_there def keyOf (e : Expr) (k : UInt64) : ExprConfigCacheKey := made_by% Lean.Meta.ExprConfigCacheKey [expr := e, configKey := k]

/-! ### The server's and the widgets' -/
/-- A request's token, new for each call; `n` says what has been asked of it before. -/
def token (n : Nat) : Server.RequestCancellationToken := io do
  let t ← Server.RequestCancellationToken.new
  if n % 3 == 1 then t.cancelByCancelRequest
  if n % 3 == 2 then t.cancelByEdit
  return t
def finished (t : Server.ServerTask Unit) : Bool := io (IO.hasFinished t.task)
def contextInfo (_ : Unit) : ContextInfo := { env := Calls.env (), fileMap := default, ngen := {} }
def infoWithCtx (n : Nat) : InfoWithCtx :=
  { ctx := contextInfo (), info := .ofCommandInfo { elaborator := .num `a n, stx := .missing }, children := {} }
def code (n : Nat) : Widget.CodeWithInfos := match n % 3 with
  | 0 => .text "Nat"
  | 1 => .append #[.text "a\n ", .text "= é"]
  | _ => .tag { info := io (Server.WithRpcRef.mk (infoWithCtx n)), subexprPos := (5 : Nat) } (.text "p ∧ q")
def core (n : Nat) : Widget.InteractiveGoalCore := {
  hyps := #[{ names := #["a", "b"], fvarIds := #[⟨`x⟩, ⟨`y⟩], type := code n }, { names := #["h"], fvarIds := #[⟨`h⟩], type := code (n + 1), val? := some (code (n + 2)) }].extract 0 (n % 4)
  type := code (n / 2), ctx := io (Server.WithRpcRef.mk (contextInfo ())) }

def snapshot (n : Nat) : Language.Snapshot := { desc := s!"d{n}", diagnostics := .empty, isFatal := n % 2 == 1 }
def syntaxAt (a b : Nat) : Syntax := .node .none `k #[.atom (.original "".toRawSubstring ⟨a⟩ "".toRawSubstring ⟨b⟩) "x"]
def parsedAt (a b : Nat) : Language.Lean.CommandParsedSnapshot := {
  toSnapshot := snapshot a, stx := syntaxAt a b, parserState := {}, nextCmdSnap? := none,
  elabSnap := { toSnapshot := snapshot b, elabSnap := (.finished none default), resultSnap := (.finished none (as _ { toSnapshot := snapshot 3, state := Command.mkState (Calls.env ()) : Result }))
                infoTreeSnap := (.finished none (as _ (snapshot 2))), reportSnap := (.finished none default) } }
partial def treeOfSnaps : Nat → Language.SnapshotTree
  | 0 => { element := snapshot 0, children := #[] }
  | n + 1 => { element := snapshot n, children := (Array.range (n % 3 + 1)).map fun i => .finished (if i == 1 then some (syntaxAt n (n + 3)) else none) (treeOfSnaps (n - i)) }

/-- What `f` does with the goal of `grind` that `Calls.goals` has as its `n`th, all its hypotheses taken in. -/
def atGoal {α : Type} (n : Nat) (f : Grind.Goal → Grind.GrindM α) : MetaM α := do
  let some (g, _) := Calls.goals[n % Calls.goals.length]? | throwError "no goal"
  Grind.GrindM.runAtGoal ⟨g⟩ (← Grind.mkDefaultParams {}) fun goal => do f (← goal.internalizeAll)
def saysAction (r : Grind.ActionResult) : MetaM (Option (Array Syntax)) := match r with
  | .closed l => return some (l.toArray.map (·.raw)) | .stuck _ => return none
/-- What a set of theorems of `simp` says of `n`. -/
def asked (s : SimpTheorems) (n : Name) : Bool × Bool × Bool := (s.isLemma (.decl n), s.isLemma (.decl n false), s.isDeclToUnfold n)

/-- Types and their values, as `handMade` has them. -/
def values : List (String × List String) := [
  ("Lean.Elab.Tactic.Omega.Fact", ["⟨_, _, .assumption { lowerBound := some 1, upperBound := some 5 } (.ofList [1, -2]) 3⟩",
    "⟨_, _, .tidy (.assumption { lowerBound := some 2, upperBound := none } (.ofList [2, 4]) 0)⟩",
    "⟨_, _, .combo 2 (.assumption { lowerBound := some 1, upperBound := some 5 } (.ofList [1, -2]) 3) (-3) (.assumption { lowerBound := none, upperBound := some 7 } (.ofList [0, 1]) 1)⟩"]),
  ("Lean.Linter.EnvLinter.NamedEnvLinter", ["{ test := fun _ => pure none, noErrorsFound := m!\"a\", errorsFound := m!\"b\", optName := `linter.all, declName := `Nat.add }",
    "{ test := fun _ => pure none, noErrorsFound := m!\"a\", errorsFound := m!\"b\", optName := `x, declName := `x, isDefault := false }"]),
  ("Lean.Meta.Simp.SimprocEntry", ["{ declName := `a, post := true, keys := #[], proc := .inl fun e => return .done { expr := e } }",
    "{ declName := `Nat.add, post := false, keys := #[], proc := .inr fun e => return .done e }", "{ declName := `a, post := false, keys := #[], proc := .inr fun e => return .done e }"]),
  ("Lean.Meta.SolveByElim.ApplyRulesConfig", ["{}", "{ maxDepth := 0, symm := false }"]),
  ("Lean.ScopedEnvExtension.Descr Nat Nat Nat", [
    "{ name := `d, mkInitial := pure 0, ofOLeanEntry := fun s a => pure (s + a), toOLeanEntry := (· * 2), addEntry := fun s b => s * 3 + b }",
    "{ name := `e, mkInitial := pure 5, ofOLeanEntry := fun _ a => pure a, toOLeanEntry := (· + 1), addEntry := fun s b => s + b, finalizeImport := (· + 7) }"]),
  ("Lean.Server.RequestCancellationToken", ["Calls.Ways.token 0", "Calls.Ways.token 1", "Calls.Ways.token 2"]),
  ("Lean.TagAttribute", ["Lean.matchPatternAttr"]),
  ("Lean.TagDeclarationExtension", ["Lean.protectedExt", "Lean.auxRecExt"]),
  ("Lean.ParserCompiler.CombinatorAttribute", ["Lean.PrettyPrinter.combinatorFormatterAttribute", "Lean.PrettyPrinter.combinatorParenthesizerAttribute"]),
  ("Lean.Widget.InteractiveGoalCore", ["Calls.Ways.core 0", "Calls.Ways.core 1", "Calls.Ways.core 2", "Calls.Ways.core 7"]),
  ("Lean.Widget.SubexprInfo", ["{ info := Calls.Ways.io (Lean.Server.WithRpcRef.mk (Calls.Ways.infoWithCtx 3)), subexprPos := (5 : Nat) }"]),
  ("Lean.Widget.Module", ["{ javascript := \"\" }", "{ javascript := \"é\" }"]),
  ("Std.Tactic.BVDecide.BVLogicalExpr", ["Calls.Ways.formula 0", "Calls.Ways.formula 1", "Calls.Ways.formula 2", "Calls.Ways.formula 3", "Calls.Ways.formula 4", "Calls.Ways.formula 5"]),
  ("Lean.Language.Lean.CommandParsedSnapshot", ["Calls.Ways.parsedAt 2 5", "Calls.Ways.parsedAt 0 1", "Calls.Ways.parsedAt 7 7"]),
  ("Lean.Language.Lean.CommandElaboratingSnapshot", ["(Calls.Ways.parsedAt 2 5).elabSnap", "(Calls.Ways.parsedAt 0 1).elabSnap"]),
  ("Lean.Language.SnapshotTree", ["Calls.Ways.treeOfSnaps 0", "Calls.Ways.treeOfSnaps 2", "Calls.Ways.treeOfSnaps 5"])]

/-- Ways to call a function, by its name. -/
def ways : List (String × List String) := [
  ("Lean.Doc.Inline.cast", ["fun a : Lean.Doc.Inline Nat => (F rfl a : Lean.Doc.Inline Nat)"]),
  ("Lean.Doc.Block.cast", ["fun a : Lean.Doc.Block Nat Nat => (F rfl rfl a : Lean.Doc.Block Nat Nat)"]),
  ("Lean.Doc.Part.cast", ["fun a : Lean.Doc.Part Nat Nat Nat => (F rfl rfl rfl a : Lean.Doc.Part Nat Nat Nat)"]),
  ("Lean.Html.ofCollection", ["fun l : List Lean.Html => F l", "fun l : Array Lean.Html => F l"]),
  ("Lean.BudgetedCache.find?", ["fun (l : List (Nat × Nat)) (k : Nat) (b : USize) => (F (m := Calls.Log) (l.foldl (fun c (a, b) => c.insert a b) ({} : Lean.BudgetedCache Nat Nat)) k (fun _ => ⟨\"evict\", some ()⟩) b)"]),
  ("Lean.PersistentHashMap.getCollisionNodeSize", ["fun l : List (Nat × Nat) => F (Calls.Ways.collision l)"]),
  ("Lean.PersistentHashMap.insertAtCollisionNode", ["fun (l : List (Nat × Nat)) (a b : Nat) => match (F (Calls.Ways.collision l) a b).1 with | .collision ks vs _ => (ks, vs) | _ => (#[], #[])",
    "fun (l : List (Nat × Nat)) (a b : Nat) => match (@F Nat Nat ⟨fun a b => a % 3 == b % 2⟩ (Calls.Ways.collision l) a b).1 with | .collision ks vs _ => (ks, vs) | _ => (#[], #[])"]),
  ("Lean.PersistentHashMap.instIteratorLoop", ["fun (l : List (Nat × Nat)) (n : Nat) => @Std.Iter.fold _ (Nat × Nat) (List Nat) _ (F (n := Id)) (fun s (a, b) => (a + b + n) :: s) [] (Calls.Ways.tableOf l).iter"]),
  ("Lean.ParametricAttribute.getParam?", ["fun (env : Lean.Environment) (n : Lean.Name) => F Lean.Compiler.implementedByAttr env n"]),
  ("Lean.getInitFnNameForCore?", ["fun (env : Lean.Environment) (n : Lean.Name) => F env Lean.regularInitAttr n", "fun (env : Lean.Environment) (n : Lean.Name) => F env Lean.builtinInitAttr n"]),
  ("Lean.isIOUnitInitFnCore", ["fun (env : Lean.Environment) (n : Lean.Name) => F env Lean.regularInitAttr n", "fun (env : Lean.Environment) (n : Lean.Name) => F env Lean.builtinInitAttr n"]),
  ("Lean.ParserCompiler.Context.tyName", ["fun n : Lean.Name => F (α := Lean.PrettyPrinter.Formatter) { varName := n, categoryAttr := Lean.PrettyPrinter.formatterAttribute, combinatorAttr := Lean.PrettyPrinter.combinatorFormatterAttribute }",
    "fun n : Lean.Name => F (α := Lean.PrettyPrinter.Parenthesizer) { varName := n, categoryAttr := Lean.PrettyPrinter.parenthesizerAttribute, combinatorAttr := Lean.PrettyPrinter.combinatorParenthesizerAttribute }"]),
  ("Lean.ParserCompiler.replaceParserTy", ["fun (n : Lean.Name) (e : Lean.Expr) => F (α := Lean.PrettyPrinter.Formatter) { varName := n, categoryAttr := Lean.PrettyPrinter.formatterAttribute, combinatorAttr := Lean.PrettyPrinter.combinatorFormatterAttribute } e",
    "fun (a : Lean.Name) (e : Lean.Expr) => F (α := Lean.PrettyPrinter.Formatter) { varName := `x, categoryAttr := Lean.PrettyPrinter.formatterAttribute, combinatorAttr := Lean.PrettyPrinter.combinatorFormatterAttribute } (.forallE a (.const `Lean.Parser.Parser []) (.app (.const `Lean.Parser.Parser []) e) .default)"]),
  ("Lean.Server.RequestCancellationToken.cancellationTasks", ["fun n : Nat => (F (Calls.Ways.token n)).map Calls.Ways.finished"]),
  ("Lean.Server.RequestCancellationToken.editCancellationTask", ["fun n : Nat => Calls.Ways.finished (F (Calls.Ways.token n))"]),
  ("Lean.Server.RequestCancellationToken.requestCancellationTask", ["fun n : Nat => Calls.Ways.finished (F (Calls.Ways.token n))"]),
  ("Lean.Server.RequestM.readDoc", ["fun n : Nat => (Calls.Ways.as (Nat × String) (@F Id _ ⟨{ rpcSessions := {}, doc := Calls.Ways.as _ (n, \"doc\"), hLog := default, initParams := Calls.Ways.as _ 0, cancelTk := Calls.Ways.token 0, serverRequestEmitter := Calls.Ways.as _ 0 }⟩))"]),
  ("Lean.Server.instInhabitedRpcProcedure", ["fun (n : UInt64) (j : Lean.Json) => match Calls.Ways.ioE ((Calls.Ways.as (UInt64 → Lean.Json → Lean.Server.RequestContext → EIO Lean.Server.RequestError Nat) F.default) n j (Calls.Ways.as _ 0)) with | .ok _ => \"ok\" | .error e => s!\"{(Lean.toJson e.code).compress} {e.message}\""]),
  ("Lean.Server.instInhabitedRpcProcedure.default", ["fun (n : UInt64) (j : Lean.Json) => match Calls.Ways.ioE ((Calls.Ways.as (UInt64 → Lean.Json → Lean.Server.RequestContext → EIO Lean.Server.RequestError Nat) F) n j (Calls.Ways.as _ 0)) with | .ok _ => \"ok\" | .error e => s!\"{(Lean.toJson e.code).compress} {e.message}\""]),
  ("Lean.Server.instInhabitedCodeActionProvider", ["fun n : Nat => match Calls.Ways.ioE (F.default (Calls.Ways.as _ n) (Calls.Ways.as _ 0) (Calls.Ways.as _ 0)) with | .ok _ => \"ok\" | .error e => s!\"{(Lean.toJson e.code).compress} {e.message}\""]),
  ("_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.runM", ["fun (env : Lean.Environment) (n : Nat) => F (α := Nat × Lean.Name × Bool) env (Calls.Ways.as _ fun (e : Lean.Environment) (s : Nat) => ((n, e.header.mainModule, e.contains `Nat.add), s))"]),
  ("_private.Lean.Attributes.0.Lean.addAttrEntry", ["fun (a b c : Lean.Name) (l : List Lean.DataValue) =>
    let s := F { map := {} } ({ builderId := a, ref := b, args := l }, { name := c, descr := \"d\", add := fun _ _ _ => pure (), ref := a })
    let s := F s ({ builderId := b, ref := c, args := [] }, { name := a, descr := \"e\", add := fun _ _ _ => pure (), ref := c })
    (s.newEntries.map fun e => (e.builderId, e.ref, e.args), s.map.toList.map fun (n, i) => (n, i.name, i.descr, i.ref))"]),
  ("Lean.instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil", ["fun n : Nat => ((@F Nat `num `term ⟨fun n => Lean.Syntax.mkNumLit (toString n)⟩ ⟨fun s => ⟨s.raw.setKind `k⟩⟩).quote n).raw"]),
  ("Lean.Environment.header", ["fun (env : Lean.Environment) (k : Nat) => let h := F env; (h.trustLevel, h.mainModule, h.isModule, h.imports.map toString, h.moduleNames.size, h.moduleNames[37 * k]?, h.moduleData.size, h.regions.size)"]),
  ("Lean.Environment.toKernelEnv", ["fun (env : Lean.Environment) (n : Lean.Name) => let e := F env; (e.quotInit, (e.find? n).map (·.type), e.constants.map₂.toList.map (·.1), e.header.mainModule)"]),
  ("_private.Lean.Environment.0.Lean.mkIRData", ["fun env : Lean.Environment => let d := F env; (d.isModule, d.imports.map toString, d.constNames, d.extraConstNames, d.entries.map Calls.Ways.entries)", "fun k : Nat => Calls.Ways.withCode k fun env => let d := F env; (d.constNames, d.extraConstNames, d.entries.map Calls.Ways.entries)"]),
  ("_private.Lean.Compiler.IR.CompilerM.0.Lean.IR.exportIREntries", ["fun env : Lean.Environment => (F env).map Calls.Ways.entries", "fun k : Nat => Calls.Ways.withCode k fun env => (F env).map Calls.Ways.entries"]),
  ("Lean.ShareCommon.objectFactory", ["fun l : List Nat => (@_root_.ShareCommon.State.shareCommon (List Nat × List Nat × List Nat) F (_root_.ShareCommon.State.mk F) (l ++ [18446744073709551616], l, l ++ [18446744073709551616])).1"]),
  ("Lean.ShareCommon.persistentObjectFactory", ["fun l : List Nat => (@_root_.ShareCommon.State.shareCommon (List Nat × List Nat × List Nat) F (_root_.ShareCommon.State.mk F) (l ++ [18446744073709551616], l, l ++ [18446744073709551616])).1"]),
  ("_private.Lean.PrivateName.0.Lean.privateToUserNameAux", ["fun m n : Lean.Name => let p := Lean.mkPrivateNameCore m n; if _h : Lean.isPrivateName p = true then by first | exact F p _h | exact F p else n"]),
  ("_private.Lean.Data.Json.Printer.0.Lean.Json.CompressWorkItemQueue.popKind", ["fun (l : List Nat) (j : Lean.Json) => let (k, q) := Calls.Ways.as (Calls.Ways.Queue → Nat → Nat × Calls.Ways.Queue) F ⟨((5 :: l).map fun k => k % 6).toArray, #[j], #[\"k\"]⟩ 0; (k, q.kinds, q.values, q.keys)"]),
  ("Lean.Language.SnapshotTree.foldSnaps", ["fun (t : Lean.Language.SnapshotTree) (k : Nat) => (F t ([] : List String) fun s l => .pure (s.get.element.desc :: l, if l.length == k then .done else .proceed (l.length % 4 != 3))).get"]),
  ("Lean.Language.SnapshotTask.transform", ["fun (n : Nat) (s : String) => let t := F (α := Nat) (.finished none n) ⟨s.toRawSubstring⟩; (t.get.element.desc, t.get.children.size, t.stx?)"]),
  ("Lean.Elab.Tactic.Omega.Justification.toString", ["fun f : Lean.Elab.Tactic.Omega.Fact => F f.justification"]),
  ("Lean.Meta.Tactic.BVDecide.instToExprBVExpr.go", ["fun w n : Nat => F (Calls.Ways.number w n)"]),
  ("instHashablePUnit", ["fun _ : Nat => F.hash ⟨⟩"]),
  ("runST", ["fun n : Nat => F fun σ => do let r ← (ST.mkRef n : ST σ (ST.Ref σ Nat)); r.modify (· + 1); return (← r.get) * 2"]),
  ("instMonadBaseIO", ["fun n k : Nat => Calls.Ways.io (@Bind.bind _ F.toBind _ _ (@Pure.pure _ F.toPure _ n) fun a => @Functor.map _ F.toFunctor _ _ (· + k) (@Seq.seq _ F.toSeq _ _ (@Functor.mapConst _ F.toFunctor _ _ (a * ·) (@Pure.pure _ F.toPure _ a)) fun _ => do let r ← IO.mkRef k; r.modify (· + 1); r.get))"]),
  ("instMonadEIO", ["fun n k : Nat => match Calls.Ways.ioE (ε := Nat) (α := Nat) (@Bind.bind _ F.toBind Nat Nat (if n % 3 == 1 then throw n else @Pure.pure _ F.toPure Nat n) fun a => @Functor.map _ F.toFunctor Nat Nat (· + k) (@SeqRight.seqRight _ F.toSeqRight Unit Nat (if k % 4 == 1 then throw (n + k) else @Pure.pure _ F.toPure Unit ()) fun _ => @SeqLeft.seqLeft _ F.toSeqLeft Nat Unit (@Pure.pure _ F.toPure Nat a) fun _ => if k % 5 == 2 then throw k else pure ())) with | .ok a => (some a, 0) | .error e => (none, e)"]),
  ("instMonadExceptOfEIO", ["fun n k : Nat => Calls.Ways.ioE (ε := Nat) (F.tryCatch (if n % 3 == 1 then F.throw n else pure n) fun e => if k % 2 == 0 then pure (e + k) else F.throw (e * k)) |> (fun | .ok a => (some a, 0) | .error e => (none, e))"]),
  ("Lean.instMonadAlwaysExceptEIO", ["fun n k : Nat => Calls.Ways.ioE (ε := Nat) (F.except.tryCatch (if n % 3 == 1 then F.except.throw n else pure n) fun e => if k % 2 == 0 then pure (e + k) else F.except.throw (e * k)) |> (fun | .ok a => (some a, 0) | .error e => (none, e))"]),
  ("instMonadFinallyBaseIO", ["fun n k : Nat => Calls.Ways.io do let r ← IO.mkRef n; let (a, b) ← F.tryFinally' (do r.modify (· + k); r.get) fun a? => do r.modify (· * 2); return (a?, ← r.get); return (a, b)"]),
  ("IO.instMonadLiftSTRealWorldBaseIO", ["fun n : Nat => Calls.Ways.io (F.monadLift (do let r ← (ST.mkRef n : ST IO.RealWorld (ST.Ref IO.RealWorld Nat)); r.modify (· + 1); r.get))"]),
  ("Std.CloseableChannel.instMonadLiftEIOErrorIO", ["fun n : Nat => match Calls.Ways.ioE (F.monadLift (if n % 3 == 0 then pure n else throw (if n % 3 == 1 then .closed else .alreadyClosed))) with | .ok a => toString a | .error e => toString e"]),
  ("Std.instMonadLiftBroadcastIO", ["fun n : Nat => match Calls.Ways.ioE (F.monadLift (if n % 4 == 0 then pure n else throw (if n % 4 == 1 then .closed else if n % 4 == 2 then .alreadyClosed else .notSubscribed))) with | .ok a => toString a | .error e => toString e"]),
  ("Lean.instMonadMCtxStateRefT'MetavarContextST", ["fun n : Nat => runST fun σ => do let (d, m) ← ((do (F (ω := σ)).modifyMCtx fun m => { m with depth := m.depth + n }; return (← F.getMCtx).depth) : StateRefT' σ Lean.MetavarContext (ST σ) Nat).run {}; return (d, m.depth)"]),
  ("Lean.Linter.instMonadFileMapReaderTFileMapBaseIO", ["fun s : String => let m := Calls.Ways.io (F.getFileMap (Lean.FileMap.ofString s)); (m.source, m.positions.map (·.byteIdx))"]),
  ("Lean.Meta.instBudgetedBEqExprConfigCacheKey", ["fun (a b : Lean.Expr) (k l : UInt64) (n : USize) => match Calls.Ways.io (F.beq (Calls.Ways.keyOf a (k % 3)) (Calls.Ways.keyOf b (l % 3)) n) with | .true => 1 | .false => 0 | .undef => 2"]),
  ("Std.Time.Database.TZdb.inst", ["fun s : String => match Calls.Ways.ioE (F.getZoneRules ⟨#[\"/nowhere\", \"/usr/share/zoneinfo\"]⟩ s) with | .ok r => (r.transitions.size, r.initialLocalTimeType.identifier, Calls.objectOf r) | .error e => (0, toString e, \"\")"]),
  ("Std.Time.Database.WindowsDb.inst", ["fun s : String => match Calls.Ways.ioE (F.getZoneRules ⟨⟩ s) with | .ok r => (r.transitions.size, r.initialLocalTimeType.identifier, Calls.objectOf r) | .error e => (0, toString e, \"\")"]),
  ("Lean.UnionFind.instIteratorLoopUnionFindIterNatOfMonad", ["fun (l : List (Nat × Nat)) (n k : Nat) => let uf : Lean.UnionFind := l.foldl (fun (u : Lean.UnionFind) (a, b) => u.union! (a % 9) (b % 9)) (Nat.fold 9 (fun _ _ (u : Lean.UnionFind) => u.push.1) (.emptyWithCapacity 9)); @Std.Iter.fold _ Nat (List Nat) _ (F (m := Id) (n := Id)) (fun s a => (a + n) :: s) [] (uf.iterClass (k % 9))"]),
  ("Lean.Language.instMonadLiftProcessingMProcessingTIO", ["fun n : Nat => match Calls.Ways.ioE ((F.monadLift (fun _ => IO.monoMsNow *> pure (n + 1) : Lean.Language.ProcessingM Nat)) (Calls.Ways.as _ 0)) with | .ok a => a | .error _ => 0"]),
  ("Lean.Language.Lean.instMonadLiftLeanProcessingMLeanProcessingTIO", ["fun n : Nat => match Calls.Ways.ioE ((F.monadLift (fun _ => IO.monoMsNow *> pure (n + 1) : Lean.Language.Lean.LeanProcessingM Nat)) (Calls.Ways.as _ 0)) with | .ok a => a | .error _ => 0"]),
  -- actions whose conditions only a term made for them meets
  ("Lean.Meta.Sym.Simp.mkCongr", ["fun (f a : Lean.Expr) (r s : Lean.Meta.Sym.Simp.Result) => F (.app f a) f a r s rfl"]),
  ("Lean.Meta.Sym.Simp.mkCongrArg", ["fun (f a : Lean.Expr) (r : Lean.Meta.Sym.Simp.Result) => F (.app f a) f a r rfl"]),
  ("_private.Lean.Meta.Sym.Simp.App.0.Lean.Meta.Sym.Simp.mkCongrFun", ["fun (f a g h : Lean.Expr) (b c : Bool) => F (.app f a) f a g h rfl b c"]),
  ("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.idempotent", ["F (α := Nat) max (Calls.proof _)"]),
  ("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftAnnihilator", ["fun a z : Nat => by first | exact F (α := Nat) (β := Nat) (γ := Nat) a z (· * ·) (Calls.proof _) | exact F (α := Nat) a z (· * ·) (Calls.proof _)"]),
  ("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.rightAnnihilator", ["fun a z : Nat => by first | exact F (α := Nat) (β := Nat) (γ := Nat) a z (· * ·) (Calls.proof _) | exact F (α := Nat) a z (· * ·) (Calls.proof _)"]),
  ("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftRightAnnihilator", ["fun a z : Nat => F (α := Nat) a z (· * ·) (Calls.proof _) (Calls.proof _)"]),
  ("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.leftRightNeutral", ["fun a : Nat => F (α := Nat) a (· + ·) (Calls.proof _) (Calls.proof _)"]),
  ("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.rightNeutral", ["fun a : Nat => F (α := Nat) a (· + ·) (Calls.proof _)"]),
  ("Lean.Compiler.LCNF.Simp.ConstantFold.Folder.sameArg", ["fun z : Nat => F (α := Nat) (γ := Nat) z (· - ·) (Calls.proof _)"]),
  ("Lean.Elab.Tactic.Omega.Problem.proveFalse", ["fun (f : Lean.Elab.Tactic.Omega.Fact) (es : List Lean.Expr) => F f.justification (es.toArray.map pure)"]),
  ("Lean.Meta.Sym.runShareCommonM", ["fun (e : Lean.Expr) (n : Nat) => (do
      let r ← F (α := Lean.Expr) (fun _ s => if n % 3 == 2 then .error {} s else .ok e s) { env := ← Lean.getEnv }
      return r.toOption : Lean.Meta.Sym.SymM _)"]),
  ("Lean.Meta.Tactic.BVDecide.BvSolverM.pop", ["fun (a : List (List (Nat × Bool))) (n : Nat) => (do let (_, s) ← Lean.Meta.Tactic.BVDecide.BvSolverM.run (Calls.Ways.as _ 0) { bitvecState := {}, satSolver := Calls.Log.io Lean.Cadical.Solver.new, solverTimeBudgetMs := n, assumptions := (a.map (·.toArray)).toArray } F; return (s.assumptions, s.solverTimeBudgetMs) : Lean.Meta.Sym.SymM _)"]),
  ("Lean.Meta.Tactic.BVDecide.BvSolverM.push", ["fun (k n : Nat) => (do
      let (_, s) ← Lean.Meta.Tactic.BVDecide.BvSolverM.run { exprDef := `a, certDef := `b, reflectionDef := `c, solver := \"s\", lratPath := \"l\", config := {} } { bitvecState := {}, satSolver := Calls.Log.io Lean.Cadical.Solver.new, solverTimeBudgetMs := 5, assumptions := #[] } (do F #[Calls.Ways.formula k]; F #[Calls.Ways.formula n, Calls.Ways.formula k])
      return (s.assumptions, s.bitvecState.aig.decls.size, s.bitvecState.cnfCache.cnf.clauses.toList) : Lean.Meta.Sym.SymM _)"]),
  ("Lean.Meta.Tactic.BVDecide.BvSolverM.solve", ["fun (k n : Nat) => (do
      let (r, _) ← Lean.Meta.Tactic.BVDecide.BvSolverM.run { exprDef := `a, certDef := `b, reflectionDef := `c, solver := \"s\", lratPath := \"l\", config := {} }
        { bitvecState := {}, satSolver := Calls.Log.io Lean.Cadical.Solver.new, solverTimeBudgetMs := 100000, assumptions := #[] } (do Lean.Meta.Tactic.BVDecide.BvSolverM.push #[Calls.Ways.formula k, Calls.Ways.formula n]; F)
      match r with | .ok _ => return none | .error m => return some m : Lean.Meta.Sym.SymM _)"]),
  ("Lean.Meta.Tactic.Backtrack.backtrack", ["fun (d k : Nat) (c : Bool) => (do
      let g (n : Lean.Name) : Lean.MVarId := ⟨n⟩
      F { maxDepth := d, commitIndependentGoals := c, suspend := fun a => return a == g `g2 && k % 5 == 1, discharge := fun a => if k % 3 == 0 then return some [] else throwError \"no {a.name}\" } `x
        (fun a => Lean.Meta.Iterator.ofList (if a == g `g then [[], [g `g3]] else if k % 2 == 0 then [[g `g]] else [])) [g `g, g `g2, g `g3] : Lean.MetaM _)"]),
  ("Lean.ParserCompiler.compileParserExpr", ["fun (e : Lean.Expr) (b f : Bool) => F (α := Lean.PrettyPrinter.Formatter) { varName := `formatter, categoryAttr := Lean.PrettyPrinter.formatterAttribute, combinatorAttr := Lean.PrettyPrinter.combinatorFormatterAttribute } b f e",
    "fun (n : Nat) (b f : Bool) => F (α := Lean.PrettyPrinter.Formatter) { varName := `formatter, categoryAttr := Lean.PrettyPrinter.formatterAttribute, combinatorAttr := Lean.PrettyPrinter.combinatorFormatterAttribute } b f (.const (#[`Lean.Parser.ident, `Lean.Parser.Term.app, `Lean.Parser.many1Indent, `Lean.Parser.nowhere][n % 4]!) [])"]),
  ("Lean.ParserCompiler.compileEmbeddedParsers", ["fun (d : Lean.ParserDescr) (b : Bool) => F (α := Lean.PrettyPrinter.Formatter) { varName := `formatter, categoryAttr := Lean.PrettyPrinter.formatterAttribute, combinatorAttr := Lean.PrettyPrinter.combinatorFormatterAttribute } b d"]),
  ("Lean.Meta.Grind.Arith.Cutsat.pp?", ["fun n : Nat => Calls.Ways.atGoal n fun g => F g"]),
  ("Lean.Meta.Grind.Arith.Linear.pp?", ["fun n : Nat => Calls.Ways.atGoal n fun g => F g"]),
  ("Lean.Meta.Grind.Arith.Linear.mkModel", ["fun n k : Nat => Calls.Ways.atGoal n fun g => do let s ← Lean.Meta.Grind.Arith.Linear.linearExt.getStateCore g; if k < s.structs.size then return some (← F g k) else return none"]),
  ("_private.Lean.Meta.Tactic.Grind.Arith.Linear.Model.0.Lean.Meta.Grind.Arith.Linear.assignTerms", ["fun n k : Nat => Calls.Ways.atGoal n fun g => do let s ← Lean.Meta.Grind.Arith.Linear.linearExt.getStateCore g; if k < s.structs.size then return some (← F g k {}).toList else return none"]),
  ("Lean.Meta.Grind.Action.lia", ["fun n : Nat => Calls.Ways.atGoal n fun g => do Calls.Ways.saysAction (← F g (fun g => return .stuck [g]) (fun g => return .stuck [g]))"]),
  ("Lean.Meta.getSimpTheorems", ["fun n : Lean.Name => return Calls.Ways.asked (← F) n"]),
  ("Lean.Meta.SimpExtension.getTheorems", ["fun n : Lean.Name => return Calls.Ways.asked (← F Lean.Meta.simpExtension) n"]),
  ("Lean.Meta.Simp.Context.mkDefault", ["fun n : Lean.Name => do let c ← F; return (c.simpTheorems.map fun s => Calls.Ways.asked s n)"]),
  ("_private.Lean.Elab.PreDefinition.WF.Preprocess.0.Lean.Elab.WF.getSimpContext", ["fun n : Lean.Name => do let c ← F; return (c.simpTheorems.map fun s => Calls.Ways.asked s n)"]),
  ("Lean.Elab.InfoState.substituteLazy", ["fun (n k : Nat) => let s := (F { trees := [.hole ⟨`a⟩, .hole ⟨`b⟩].toPArray', lazyAssignment := ({} : Lean.PersistentHashMap Lean.MVarId (Task Lean.Elab.InfoTree)).insert ⟨`a⟩ (.pure (.node (.ofCommandInfo { elaborator := .num `x n, stx := .missing }) [.hole ⟨`b⟩].toPArray')) }).get
    (s.trees.toList.map (fun | .hole g => s!\"hole {g.name}\" | .node i c => s!\"node {c.size} {k}\" | .context .. => \"context\"), s.lazyAssignment.toList.length)"]),
  -- `partial` ones
  ("Lean.PersistentHashMap.insertAtCollisionNodeAux", ["fun (l : List (Nat × Nat)) (i a b : Nat) => match (F (Calls.Ways.collision l) i a b).1 with | .collision ks vs _ => (ks, vs) | _ => (#[], #[])"]),
  ("Lean.Doc.partMarkdown", ["fun (p : Lean.Doc.Part Nat Nat Nat) (n : Nat) => Lean.Doc.MarkdownM.run' (F (i := Nat) (b := Nat) (p := Nat) n p)"]),
  ("_private.Lean.Language.Lean.Util.0.Lean.Language.SnapshotTree.foldSnaps.traverseTree", ["fun (t : Lean.Language.SnapshotTree) (k : Nat) => (F (α := List String) (fun s l => .pure (s.get.element.desc :: l, if l.length == k then .done else .proceed (l.length % 4 != 3))) [] t).get"]),
  ("_private.Lean.Language.Lean.Util.0.Lean.Language.SnapshotTree.foldSnaps.traverseChildren", ["fun (t : Lean.Language.SnapshotTree) (k : Nat) => (F (α := List String) (fun s l => .pure (s.get.element.desc :: l, if l.length == k then .done else .proceed (l.length % 4 != 3))) [] t.children.toList).get"]),
  ("_private.Lean.Language.Lean.Util.0.Lean.Language.Lean.findCmdParsedSnap.go", ["fun (s : String) (a b : Nat) => (F (.ofString s) ⟨a⟩ (Calls.Ways.parsedAt b (b + 3))).get.map (·.toSnapshot.desc)"]),
  ("_private.Lean.Language.Lean.0.Lean.Language.Lean.foldCmdSnaps?.go", ["fun a b : Nat => F (α := List String) (fun l s => s.toSnapshot.desc :: l) (Calls.Ways.parsedAt a b) []"]),
  ("_private.Lean.Language.Lean.0.Lean.Language.Lean.waitForFinalCmdState?.goCmd", ["fun a b : Nat => (F (Calls.Ways.parsedAt a b)).map fun s => (s.env.header.mainModule, s.maxRecDepth)"]),
  ("Lean.PersistentHashMap.instIterator", ["fun l : List (Nat × Nat) => match (Std.Shrink.inflate (F.step ⟨(Calls.Ways.tableOf l).iter.internalState⟩)).val with | .yield _ v => some v | .skip _ => some (0, 0) | .done => none"]),
  ("Lean.UnionFind.instIteratorUnionFindIterNatOfPure", ["fun n k : Nat => match (Std.Shrink.inflate ((F (m := Id)).step ⟨{ uf := (Lean.UnionFind.emptyWithCapacity 4).push.1.push.1.push.1, start := n % 3, current := k % 3, first := n % 2 == 0 }⟩)).val with | .yield s v => some (v, s.internalState.current, s.internalState.first) | .skip _ => some (77, 0, false) | .done => none"]),
  ("_private.Lean.Elab.Parallel.0.Std.Iterators.Types.Internal.instIteratorTaskIteratorBaseIO", ["fun l : List Nat => match (Std.Shrink.inflate (Calls.Ways.io (F.step (Calls.Ways.as _ (l.map Task.pure))))).val with | .yield _ v => some (v : Nat) | .skip _ => some 77 | .done => none"]),
  ("instMonadAttachBaseIO", ["fun n : Nat => (Calls.Ways.io (F.attach (do let r ← IO.mkRef n; r.modify (· + 1); r.get))).val"]),
  ("_private.Lean.Data.Markdown.Parser.Block.0.Lean.Markdown.finishLine", ["fun n : Nat => match (@F \"a\".toSlice (EStateM (Lean.Markdown.BlockZipper \"a\".toSlice) Nat) Nat inferInstance (Calls.Ways.as _ 0)).run n with | .ok v s => (some v, s) | .error _ s => (none, s)"]),
  ("IO.Promise.result!", ["fun n : Nat => (F (Calls.Ways.io do let p ← IO.Promise.new; p.resolve n; return p)).get"]),
  ("IO.FS.Stream.ofHandle", ["fun s : String => match Calls.Ways.ioE (do let h := F (← IO.FS.Handle.mk \"/dev/null\" .readWrite); h.putStr s; h.flush; return (← h.getLine, (← h.read 5).size, ← h.isTty)) with | .ok r => some r | .error _ => none"]),
  ("List.forIn'.loop", ["fun (a b : List Nat) (n : Nat) => F (m := Calls.Log) (a ++ b) (fun x _ s => ⟨s!\"f{x},{s}\", if x == 3 then none else some (if x % 4 == 2 then .done (s + x) else .yield (s * 2 + x))⟩) b n ⟨a, rfl⟩"]),
  ("Std.DTreeMap.Internal.Impl.insert", ["fun (l : List (Nat × Nat)) (k v : Nat) => (F k v (Calls.Ways.treeOf l).inner (Calls.proof _)).impl"]),
  ("Std.Internal.Parsec.tryCatch", ["fun (s : String) (n : Nat) => match F (Std.Internal.Parsec.String.pstring (s.take (n % 4)).toString : Std.Internal.Parsec.String.Parser String) (fun a => do let c ← Std.Internal.Parsec.any; return (a, some c)) (fun _ => return (\"no\", none)) ⟨s, s.startPos⟩ with
    | .success it r => (it.2.offset, some r, \"\") | .error it e => (it.2.offset, none, toString e)",
    "fun (s : String) (n : Nat) => match F (do let c ← Std.Internal.Parsec.any; if c.toNat % 3 == n % 3 then return c else Std.Internal.Parsec.fail \"f\" : Std.Internal.Parsec.String.Parser Char) (fun a => return (toString a, none)) (fun _ => return (\"no\", some 'n')) ⟨s, s.startPos⟩ with
    | .success it r => (it.2.offset, some r, \"\") | .error it e => (it.2.offset, none, toString e)"]),
  ("Std.Channel.sync", ["fun n : Nat => Calls.Ways.io do let c ← Std.Channel.new (some 3); (F c).send n; (F c).send (n + 1); return (← (F c).recv, ← (F c).recv)"]),
  ("Std.Time.GenericFormat.parseBuilder", ["fun s : String => F (α := Nat × Int) (aw := .any) { config := {}, string := [.modifier (.M (.inl ⟨2⟩)), .string \"-\", .modifier (.u .any)] } (fun m y => some (m.val.toNat, y)) s"]),
  ("Lean.Meta.Tactic.BVDecide.reconstructCounterExample", ["fun (n : Nat) (l : List (Bool × Nat)) => let atoms : Std.HashMap Nat (Nat × Lean.Expr × Bool) := .ofList [(0, (8, .fvar ⟨`x⟩, false)), (1, (8, .fvar ⟨`y⟩, true)), (2, (4, .fvar ⟨`z⟩, false))]
    by first | exact F (Calls.Ways.circuit (n % 5)) l.toArray atoms | exact F (Calls.Ways.bitsOf n) l.toArray (n % 7) atoms"]),
  ("Std.Sat.AIG.toCNF'", ["fun n k : Nat => let a := Calls.Ways.circuit (n % 6); (F ⟨a, Calls.Ways.refOf a k⟩ (.empty a)).cnf"]),
  ("Std.Sat.AIG.RefVec.ite.go", ["fun n w k : Nat => let a := Calls.Ways.circuit (n % 6); let v (j : Nat) : a.RefVec (w % 9) := ⟨(Vector.range (w % 9)).map fun i => .mk ((i * j + k) % a.decls.size) (i % 2 == 0), Calls.proof _⟩
    let r := F a 0 (Nat.zero_le _) (Calls.Ways.refOf a k) (v 3) (v 5) .empty; (Calls.Ways.showCircuit r.aig (0, false), r.vec.refs.toList.map fun f => (f.gate, f.invert))"]),
  ("Std.Tactic.BVDecide.BVLogicalExpr.Cache.empty", ["fun n : Nat => let c := F (aig := Calls.Ways.circuit (n % 6)); (c.map.size, c.exprs.map.size)"]),
  ("Std.Tactic.BVDecide.BVLogicalExpr.Cache.cast", ["fun n k : Nat => let a := Calls.Ways.circuit (n % 6); let c := F (aig2 := a) ((Std.Tactic.BVDecide.BVLogicalExpr.Cache.empty (aig := a)).insert (Calls.Ways.formula k) (Calls.Ways.refOf a k)) (Nat.le_refl _)
    (c.map.toList.map fun (e, f) => (hash e, f.gate, f.invert), c.exprs.map.size)"]),
  ("Std.Tactic.BVDecide.BVLogicalExpr.Cache.get?", ["fun n k j : Nat => let a := Calls.Ways.circuit (n % 6); (F ((Std.Tactic.BVDecide.BVLogicalExpr.Cache.empty (aig := a)).insert (Calls.Ways.formula k) (Calls.Ways.refOf a k)) (Calls.Ways.formula j)).map fun r => (r.gate, r.invert)"]),
  ("Std.Tactic.BVDecide.BVLogicalExpr.Cache.insert", ["fun n k j : Nat => let a := Calls.Ways.circuit (n % 6); let c := F (F (.empty (aig := a)) (Calls.Ways.formula k) (Calls.Ways.refOf a k)) (Calls.Ways.formula j) (Calls.Ways.refOf a (j + 1))
    (c.map.toList.map fun (e, f) => (hash e, f.gate, f.invert), c.exprs.map.size)"]),
  ("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache", ["fun n k j : Nat => let a := Calls.Ways.circuit (n % 6); let r := F (Calls.Ways.formula k) a .empty; let r := F (Calls.Ways.formula j) r.result.val.aig r.cache
    (Calls.Ways.showCircuit r.result.val.aig (r.result.val.ref.gate, r.result.val.ref.invert), r.cache.map.size, (by first | exact r.cache.exprs.map.size | exact 0 : Nat))"]),
  ("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache.go", ["fun n k j : Nat => let a := Calls.Ways.circuit (n % 6); let r := F a (Calls.Ways.formula k) .empty; let r := F r.result.val.aig (Calls.Ways.formula j) r.cache
    (Calls.Ways.showCircuit r.result.val.aig (r.result.val.ref.gate, r.result.val.ref.invert), r.cache.map.size, (by first | exact r.cache.exprs.map.size | exact 0 : Nat))"]),
  ("Std.Tactic.BVDecide.BVLogicalExpr.bitblastWithCache.goCache", ["fun n k j : Nat => let a := Calls.Ways.circuit (n % 6); let r := F a (Calls.Ways.formula k) .empty; let r := F r.result.val.aig (Calls.Ways.formula j) r.cache
    (Calls.Ways.showCircuit r.result.val.aig (r.result.val.ref.gate, r.result.val.ref.invert), r.cache.map.size, r.cache.exprs.map.size)"]),
  ("Std.Tactic.BVDecide.BVPred.bitblast", ["fun n k j : Nat => let a := Calls.Ways.circuit (n % 6); let r := F a ⟨Calls.Ways.predicate k, .empty⟩; let r := F r.result.val.aig ⟨Calls.Ways.predicate j, r.cache⟩
    (Calls.Ways.showCircuit r.result.val.aig (r.result.val.ref.gate, r.result.val.ref.invert), r.cache.map.size)"]),
  -- the compiler's passes, each on what Lean's own passes before it leave of a definition of the library
  ("_private.Lean.Compiler.LCNF.ExplicitRC.0.Lean.Compiler.LCNF.Decl.explicitRc", ["fun k : Nat => Calls.Ways.passed k `explicitRc 0 .impure (Calls.Ways.each (F) .impure)"]),
  ("_private.Lean.Compiler.LCNF.ResetReuse.0.Lean.Compiler.LCNF.Decl.insertResetReuse", ["fun k : Nat => Calls.Ways.passed k `resetReuse 0 .impure (Calls.Ways.each (F) .impure)"]),
  ("_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.Decl.toImpure", ["fun k : Nat => Calls.Ways.passed k `toImpure 0 .mono (Calls.Ways.eachSaved (F))"]),
  ("Lean.Compiler.LCNF.Decl.reduceJpArity", ["fun k : Nat => Calls.Ways.passed k `reduceJpArity 0 .mono (Calls.Ways.each (F) .mono)"]),
  ("Lean.Compiler.LCNF.JoinPointContextExtender.extend", ["fun k : Nat => Calls.Ways.passed k `extendJoinPointContext 0 .mono (Calls.Ways.each (F) .mono)"]),
  ("Lean.Compiler.LCNF.Decl.simp", ["fun k : Nat => Calls.Ways.passed k `simp 4 .mono (Calls.Ways.each (fun d => F d {}) .mono)"]),
  ("_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.infer", ["fun k : Nat => Calls.Ways.passed k `inferBorrow 0 .impure (Calls.Ways.inferred F)"]),
  ("_private.Lean.Compiler.LCNF.Simp.0.Lean.Compiler.LCNF.Decl.simp.go", ["fun k : Nat => Calls.Ways.passed k `simp (k % 6) (if k % 6 < 3 then .base else .mono) (Calls.Ways.each (fun d => F d { etaPoly := k % 6 == 1, inlinePartial := k % 6 == 1, implementedBy := k % 6 == 1 }) (if k % 6 < 3 then .base else .mono))"]),
  ("Std.Tactic.BVDecide.BVPred.eq", ["fun w n k : Nat => F (Calls.Ways.number w n) (Calls.Ways.number w k)"]),
  ("Std.Tactic.BVDecide.BVPred.ult", ["fun w n k : Nat => F (Calls.Ways.number w n) (Calls.Ways.number w k)"])]
end Calls.Ways

run_cmd Calls.run Calls.Ways.values Calls.Ways.ways
