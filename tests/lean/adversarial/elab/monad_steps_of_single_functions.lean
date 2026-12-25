/-
spec 002 FR36: what Lean's functions that are generic over a monad ask of it, in order, written down by one that keeps no law, with
what passes from step to step where its type is known. A class's field holds each function: called by name, the compiler makes a
copy of it for its monad, and slean's own code isn't reached.
-/
import Lean
open Lean Meta Elab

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
def mv (i : Nat) : MVarId := ⟨.num `m i⟩
/-- `?m1 := ?m2 x`, `?m2` delayed to `?m3`, `?m3` and `?m4` not assigned. -/
def mctx : MetavarContext := { ({} : MetavarContext) with
  eAssignment := ({} : PersistentHashMap MVarId Expr).insert (mv 1) (.app (.mvar (mv 2)) (.fvar (param 0)))
  dAssignment := ({} : PersistentHashMap MVarId DelayedMetavarAssignment).insert (mv 2) { fvars := #[], mvarIdPending := mv 3 } }
instance : MonadMCtx Log := ⟨step "mctx" mctx, fun _ => step "set mctx" ()⟩
instance : MonadLog Log where
  getFileMap := step "file map" default
  getRef := step "log ref" .missing
  getFileName := step "file" "f"
  hasErrors := step "errors" false
  logMessage m := step s!"message {m.pos.line}:{m.pos.column}" ()
def traces (n : Nat) : PersistentArray TraceElem :=
  (List.range n).foldl (fun t i => t.push ⟨.atom (.synthetic ⟨i % 3⟩ ⟨9⟩) "t", m!"{i}"⟩) {}
/-- `n` traces, every third at one place. -/
@[reducible] def tracing (n : Nat) : MonadTrace Log :=
  ⟨fun f => step s!"traces {(f { traces := traces n }).traces.size}" (), step "trace state" { traces := traces n }, step "inherited" {}⟩

class Functions (m : Type → Type) [Monad m] [MonadError m] [MonadLCtx m] [MonadMCtx m] [MonadLog m] [MonadOptions m] where
  foldExprM : Declaration → (Nat → Expr → m Nat) → Nat → m Nat
  withCtorRef : Array Command.InductiveView → Name → m Nat → m Nat
  withViewTypeRef : Array Command.InductiveView → m Nat → m Nat
  checkValidCtorModifier : Modifiers → m Unit
  checkValidInductiveModifier : Modifiers → m Unit
  solve : Array Nat → Array (Nat → m WF.GuessLex.GuessLexRel) → m (Option (Array Nat))
  search : Array Bool → (Array Bool → m Bool) → Nat → m Util.ParamMinimizer.Result
  addTraceAsMessages : [MonadTrace m] → m Unit
  occursCheck : MVarId → Expr → m Bool
  snapshots : Language.SnapshotTree → (Language.Snapshot → m PUnit) → m PUnit
  foldConfigsM : Nat → Array Syntax → (Nat → ConfigEval.ConfigItem → m Nat) → (Nat → Syntax → m Nat) → m Nat
  withExprHoverM : Format → Expr → Option LocalContext → m MessageData
@[noinline, nospecialize] instance functions {m : Type → Type} [Monad m] [MonadError m] [MonadLCtx m] [MonadMCtx m] [MonadLog m]
    [MonadOptions m] : Functions m where
  foldExprM := Declaration.foldExprM
  withCtorRef := Command.withCtorRef
  withViewTypeRef := Command.withViewTypeRef
  checkValidCtorModifier := Command.checkValidCtorModifier
  checkValidInductiveModifier := Command.checkValidInductiveModifier
  solve := WF.GuessLex.solve
  search mask test calls := Util.ParamMinimizer.search mask test calls
  addTraceAsMessages := addTraceAsMessages
  occursCheck := occursCheck
  snapshots := Language.SnapshotTree.forM
  foldConfigsM := ConfigEval.foldConfigsM
  withExprHoverM f e l := MessageData.withExprHoverM f e l
class References (ω : outParam Type) (m : Type → Type) [Monad m] [STWorld ω m] [MonadLiftT (ST ω) m] where
  forEach : (Expr → m Bool) → Expr → ST.Ref ω (Std.HashMap Expr Unit) → m Unit
  forEachWhere : (Expr → Bool) → (Expr → m Unit) → Expr → Bool → m Unit
  checked : Expr → ST.Ref ω ForEachExprWhere.State → m Bool
@[noinline, nospecialize] instance references {ω : Type} {m : Type → Type} [Monad m] [STWorld ω m] [MonadLiftT (ST ω) m] :
    References ω m := ⟨ForEachExpr.visit, fun p f e stop => e.forEachWhere p f stop, ForEachExprWhere.checked⟩

def name (e : Expr) : String := match e with
  | .const n _ => s!"{n}" | .fvar f => s!"{f.name}" | .app .. => "app" | .lam .. => "fun" | .forallE .. => "forall" | .letE .. => "let"
  | .mdata .. => "mdata" | .proj .. => "proj" | .sort .. => "sort" | .bvar i => s!"#{i}" | .mvar m => s!"{m.name}" | .lit _ => "lit"
def c (n : Name) : Expr := .const n []
set_option compiler.extract_closed false in
/-- Every kind of an expression, with a subterm twice: made anew each time it's asked for. -/
@[noinline] def term : IO Expr :=
  pure (.letE `v (c `T) (.app (.lam `y (c `A) (.app (.bvar 0) (c `T)) .default) (.proj `P 1 (c `u)))
    (.mdata {} (.forallE `z (c `T) (.app (c `u) (.lit (.natVal 3))) .default)) false)

/-- The addresses of `e` and of all terms in it, each once, before `met`. -/
unsafe def addresses (e : Expr) (met : List USize) : List USize :=
  if met.contains (ptrAddrUnsafe e) then met else
  let met := ptrAddrUnsafe e :: met
  match e with
  | .app f x => addresses x (addresses f met)
  | .lam _ d b _ | .forallE _ d b _ => addresses b (addresses d met)
  | .letE _ t v b _ => addresses b (addresses v (addresses t met))
  | .mdata _ b | .proj _ _ b => addresses b met
  | _ => met
unsafe def apartImpl (e : Expr) : Bool :=
  let places := (addresses e []).map (· % ForEachExprWhere.cacheSize)
  places.eraseDups.length == places.length
/-- Whether the terms in `e` have places of their own in what `forEachWhere` keeps of the terms that it has met: 8,191 places, by the terms'
addresses. Where two fall on one, each is met anew after the other, and Lean's steps are more by an accident of the memory. -/
@[implemented_by apartImpl, noinline] opaque apart (e : Expr) : Bool
/-- Three terms, each with its terms apart. (Those that weren't are held, so that the next ones lie elsewhere.) -/
def threeTerms : IO (List Expr) := do
  let mut held := []
  for _ in [0:100] do
    let t ← term
    let es := [c `T, t, .app t (c `T)]
    if es.all apart then return es
    held := es :: held
  throw (.userError s!"{held.length} times two terms fell on one place")

def view (n type : Name) (ctors : List Name) : Command.InductiveView where
  ref := .atom .none n.toString
  declId := .missing
  modifiers := {}
  isClass := false
  allowIndices := false
  allowSortPolymorphism := false
  shortDeclName := n
  declName := n
  levelNames := []
  binders := .missing
  type? := if type.isAnonymous then none else some (.atom .none type.toString)
  ctors := ctors.toArray.map fun c => { ref := .atom .none s!"ctor {c}", modifiers := {}, declName := c, declId := .missing }
  computedFields := #[]
  derivingClasses := #[]
  docString? := none
def views : List (Array Command.InductiveView) :=
  [#[view `A .anonymous [`a, `b], view `B `tyB [], view `C `tyC [`c]], #[view `A .anonymous []]]

deriving instance Nonempty for ForEachExprWhere.State
def snapshot (i : Nat) : Language.Snapshot := { desc := s!"{i}", diagnostics := .empty }
def tree : Nat → Nat → Language.SnapshotTree
  | _, 0 => ⟨snapshot 0, #[]⟩
  | i, d + 1 => ⟨snapshot i, #[.finished none (tree (2 * i) d), .finished none (tree (2 * i + 1) d)]⟩

@[noinline, nospecialize] def run (l : Functions Log) : IO Unit := do
  let val (n : Name) : ConstantVal := { name := n, levelParams := [], type := c (n ++ `type) }
  let definition (n : Name) : DefinitionVal := { val n with value := c (n ++ `value), hints := .opaque, safety := .safe, all := [n] }
  let inductive_ (n : Name) (cs : List Name) : InductiveType := { name := n, type := c n, ctors := cs.map fun k => { name := k, type := c k } }
  let decls : List (String × Declaration) := [("quot", .quotDecl), ("axiom", .axiomDecl { val `a with isUnsafe := false }),
    ("def", .defnDecl (definition `d)), ("theorem", .thmDecl { val `t with value := c `p, all := [] }),
    ("opaque", .opaqueDecl { val `o with value := c `v, isUnsafe := false, all := [] }),
    ("mutual", .mutualDefnDecl [definition `d, definition `e, definition `f]), ("no mutual", .mutualDefnDecl []),
    ("inductive", .inductDecl [] 0 [inductive_ `I [`x, `y], inductive_ `J [], inductive_ `K [`z]] false), ("no inductive", .inductDecl [] 0 [] false)]
  for (what, d) in decls do
    say s!"foldExprM {what}" (l.foldExprM d (fun n e => step (name e) (n + 1)) 0)
  for vs in views do
    for ctor in [`a, `b, `c, `other] do
      say s!"withCtorRef {vs.size} {ctor}" (l.withCtorRef vs ctor (step "k" 7))
    say s!"withViewTypeRef {vs.size}" (l.withViewTypeRef vs (step "k" 7))
  for m in ([{}, { computeKind := .noncomputable }, { recKind := .partial }, { isUnsafe := true }, { attrs := #[{ name := `x }] }] : List Modifiers) do
    say "checkValidCtorModifier" (l.checkValidCtorModifier m)
    say "checkValidInductiveModifier" (l.checkValidInductiveModifier m)
  -- (`<`, `=`, `≤` and `?` for each call and measure)
  for rows in [[], ["<"], ["="], ["<="], ["=<", "<?"], ["?<", "=<"], ["==<", "=<?", "<??"], ["l<", "<="], ["??", "??"]] do
    let calls := rows.toArray.map fun (r : String) => fun (i : Nat) =>
      let c := r.toList[i]?.getD '?'
      step s!"{c}" (match c with | '<' => .lt | '=' => .eq | 'l' => .le | _ => .no_idea : WF.GuessLex.GuessLexRel)
    say s!"solve {rows}" (l.solve (Array.range ((rows.head?.map (·.length)).getD 2)) calls)
  for (mask, needed, budget) in [("tt", "tt", 0), ("ff", "ft", 0), ("ffff", "tfft", 0), ("ffff", "tfft", 3), ("ffff", "tfft", 5), ("tff", "tft", 0), ("ff", "x", 0),
      ("ff", "x", 1), ("", "x", 0), ("fff", "fff", 0)] do
    let bits (s : String) := s.toList.toArray.map (· == 't')
    let holds (m : Array Bool) := needed != "x" && (bits needed).size == m.size && (Array.zipWith (fun n b => !n || b) (bits needed) m).all id
    let r := l.search (bits mask) (fun m => step s!"{m.toList.map fun b => if b then 1 else 0}" (holds m)) budget
    say s!"search {mask} {needed} {budget}" ⟨r.log, r.val.map fun r => s!"{r.paramMask} {r.numCalls} {repr r.status}"⟩
  for n in [0, 1, 2, 7] do
    say s!"addTraceAsMessages {n}" (@Functions.addTraceAsMessages Log _ _ _ _ _ _ l (tracing n))
  let m (i : Nat) : Expr := .mvar (mv i)
  for e in [c `T, m 1, m 2, m 3, m 4, .app (m 4) (m 4), .app (m 4) (m 1), .lam `x (m 4) (.app (m 4) (c `T)) .default, .letE `x (m 4) (m 1) (m 4) false,
      .forallE `x (c `T) (m 2) .default, .mdata {} (.proj `P 0 (m 1))] do
    for i in [3, 4] do say s!"occursCheck {i} {e}" (l.occursCheck (mv i) e)
  for d in [0, 1, 3] do
    say s!"snapshots {d}" (l.snapshots (tree 1 d) fun s => step s.desc ⟨⟩)
  let atom (s : String) : Syntax := .atom .none s
  let null (s : Array Syntax) : Syntax := .node .none nullKind s
  let configs := [#[], #[null #[atom "+", mkIdent `a]], #[null #[atom "-", mkIdent `a], null #[atom "(", mkIdent `b, atom ":=", mkIdent `v, atom ")"], atom "x"],
    #[null #[null #[atom "+", mkIdent `a], null #[atom "?", mkIdent `b]], mkIdent `z]]
  for cfg in configs do
    say s!"foldConfigsM {cfg}" (l.foldConfigsM 1 cfg (fun n i => step s!"{i.option.getId} {i.bool?}" (n * 3)) (fun n _ => step "error" (n + 1)))
  for lctx in [none, some {}] do
    let r := l.withExprHoverM "e" (c `T) lctx
    say s!"withExprHoverM {lctx.isSome}" ⟨r.log, r.val.map fun _ => ()⟩

@[noinline, nospecialize] def runReferences (l : References Unit Log) : IO Unit := do
  let small (n : Nat) (e : Expr) : Log Bool := step s!"{name e}" (e.approxDepth.toNat < n)
  for e in ← threeTerms do
    for n in [0, 2, 9] do
      let r ← newRef ({} : Std.HashMap Expr Unit)
      say s!"forEach {name e} {n}" (l.forEach (small n) e r)
      say "  then" (step "" (((ran (r.get : ST Unit _)).getD {}).toList.map fun (e, _) => name e))
    for stop in [false, true] do
      say s!"forEachWhere {name e} {stop}" (l.forEachWhere (fun e => e.isApp || e.isConst) (fun e => step (name e) ()) e stop)
  let r ← newRef ({ visited := #[], checked := {} } : ForEachExprWhere.State)
  let t ← term
  for e in [c `T, t, c `T, c `u, t] do
    say s!"checked {name e}" (l.checked e r)

#eval run functions
#eval runReferences references
