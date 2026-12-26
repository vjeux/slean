/-
spec 002 FR36: what three more of Lean's functions that are generic over a monad ask of it, in order, written down by one that keeps no law
(as in monad_steps_of_single_functions.lean): a trace whose message comes with the value, the default value of a structure's field, and the
walk over a declaration for its `sorry`s, which enters binders and keeps what it has seen in a reference.
-/
import Lean
open Lean Meta Elab Command

structure Log (α : Type) where
  log : String
  val : Option α
def cat (n : String) (xs : List String) : String :=
  let s := s!"{n}({",".intercalate xs})"
  if s.length ≤ 700 then s else s!"{s.take 80}..{s.length} {hash s}"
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

unsafe def ranImpl {ω α : Type} (x : ST ω α) : Option α := some (unsafeBaseIO (unsafeCast x))
@[implemented_by ranImpl, noinline] opaque ran {ω α : Type} (x : ST ω α) : Option α
def oops : Exception := .error .missing "oops"
instance : MonadExceptOf Exception Log := ⟨fun _ => ⟨"throw", none⟩, fun x h => match x.val with
  | some _ => ⟨cat "try" [x.log], x.val⟩
  | none => let y := h oops; ⟨cat "try" [x.log, y.log], y.val⟩⟩
instance : MonadAlwaysExcept Exception Log := ⟨inferInstance⟩
instance : MonadRef Log := ⟨step "ref" .missing, fun _ x => ⟨cat "at" [x.log], x.val⟩⟩
instance : AddMessageContext Log := ⟨fun m => step "context" m⟩
instance : MonadError Log := {}
/-- What the options say: no trace, one of `x`, or one of another class. -/
@[reducible] def options (n : Nat) : MonadOptions Log :=
  let o : Options := match n with | 0 => {} | 1 => Options.set {} `trace.x true | _ => Options.set {} `trace.y true
  by first | exact ⟨step "options" o, step "all options" o⟩ | exact ⟨step "options" o⟩
instance : MonadTrace Log := ⟨fun f => step s!"traces {(f {}).traces.size}" (), step "trace state" {}, step "inherited" {}⟩
-- (the clock's answer isn't shown)
instance : MonadLift BaseIO Log := ⟨fun x => ⟨"io", ran x⟩⟩

/-- An action of the elaborator's gives what it gives in this file's environment; nothing where it throws. -/
unsafe def elaboratedImpl {α : Type} (env : Environment) (x : MetaM α) : Option α :=
  let act : IO (Option α) := do
    match ← ((x.run'.run' { fileName := "", fileMap := default } { env }).toBaseIO : BaseIO (Except Exception α)) with
    | .ok a => return some a
    | .error _ => return none
  match unsafeIO act with | .ok a => a | .error _ => none
@[implemented_by elaboratedImpl, noinline] opaque elaborated {α : Type} (env : Environment) (x : MetaM α) : Option α
@[reducible] def lifts (env : Environment) : MonadLift MetaM Log := ⟨fun x => ⟨"meta", elaborated env x⟩⟩
/-- The state that is handed back and forth is the log's own. -/
@[reducible] def controls (env : Environment) : MonadControl MetaM Log where
  stM α := Log α
  liftWith f := ⟨"with", elaborated env (f fun x => pure x)⟩
  restoreM x := match elaborated env x with | some y => ⟨cat "back" [y.log], y.val⟩ | none => ⟨"back", none⟩
@[reducible] def monadEnv (env : Environment) : MonadEnv Log := ⟨step "env" env, fun _ => step "set env" ()⟩

/-- A class's field holds each function: called by name, the compiler makes a copy of it for its monad, and slean's own code isn't reached. -/
class Walks (m : Type → Type) where
  traced : Name → m (Nat × MessageData) → Bool → String → m Nat
  default : Name → Option (List Level) → Array Expr → (Name → m (Option Expr)) → m (Option (NameSet × Expr))
  sorries : Declaration → (Expr → m Unit) → m Unit
  expressions : Declaration → (Expr → m Unit) → m Unit
@[noinline, nospecialize] instance walks {m : Type → Type} [Monad m] [MonadError m] [MonadEnv m] [MonadTrace m] [AddMessageContext m] [MonadOptions m] [MonadAlwaysExcept Exception m]
    [MonadLiftT BaseIO m] [MonadLiftT MetaM m] [MonadControlT MetaM m] : Walks m where
  traced cls k collapsed tag := withTraceNode' cls k collapsed tag
  default := instantiateStructDefaultValueFn?
  sorries := Declaration.forEachSorryM
  expressions := Declaration.forExprM

structure P (α : Type u) where
  a : Nat
  b : Nat := a + 1
  c : List α := []
structure Q extends P Nat where
  b := a * 2
  d : a = a := rfl
def twice.{u} (α : Type u) (x : α) (n : Nat) : α × Nat := (x, n + n)

def bad (ty : Expr) : Expr := mkApp2 (.const ``sorryAx [.succ .zero]) ty (.const ``true [])
def nat : Expr := .const ``Nat []
/-- `fun (n : Nat) (m : sorry) => let k : Nat := sorry; f n k (sorry : Nat → Nat)`, and an `mdata` and a projection around a `sorry`, one of them twice. -/
def term : Expr :=
  .lam `n nat (.lam `m (bad (.sort 1)) (.letE `k nat (bad nat) (mkApp3 (.const `f []) (.bvar 2) (.bvar 0) (bad (.forallE `x nat nat .default))) false) .default) .default
def others : Expr := mkApp3 (.const `g []) (.mdata {} (bad nat)) (.proj ``Prod 0 (bad nat)) (.forallE `h (bad (.sort 0)) (.app (.bvar 0) (bad nat)) .implicit)
def val (n : Name) (ty : Expr) : ConstantVal := { name := n, levelParams := [], type := ty }
def declarations : List (String × Declaration) := [
  ("axiom", .axiomDecl { val `a term with isUnsafe := false }), ("quotient", .quotDecl),
  ("definition", .defnDecl { val `d nat with value := term, hints := .abbrev, safety := .safe }),
  ("theorem", .thmDecl { val `t others with value := term }), ("opaque", .opaqueDecl { val `o others with value := nat, isUnsafe := false }),
  ("no definitions", .mutualDefnDecl []),
  ("definitions", .mutualDefnDecl [{ val `d nat with value := others, hints := .abbrev, safety := .partial }, { val `e term with value := others, hints := .abbrev, safety := .partial }]),
  ("no types", .inductDecl [] 0 [] false),
  ("types", .inductDecl [] 0 [{ name := `T, type := others, ctors := [{ name := `T.a, type := term }, { name := `T.b, type := nat }] }, { name := `U, type := .sort 1, ctors := [] }] false)]

@[noinline, nospecialize] def run (env : Environment) (l : Nat → Walks Log) : IO Unit := do
  let first := l 0
  for n in [0, 1, 2] do
    let w := l n
    for (what, x) in [("gives", step "x" (3, m!"m")), ("throws", ⟨"x", none⟩)] do
      say s!"withTraceNode' {n} {what}" (w.traced `x x true "tag")
  let x := mkNatLit 5
  let shown (r : NameSet × Expr) : String := s!"{r.1.toList} {r.2}"
  let field (n : Name) : Log (Option Expr) := match n with | `a => step "field a" (some x) | `b => step "field b" none | n => ⟨s!"field {n}", none⟩
  for (fn, ps) in [(``P.b._default, #[nat]), (``P.c._default, #[nat]), (``P.c._default, #[x]), (``P.c._default, #[]), (``Q.b._default, #[]), (``Q.d._default, #[]), (``Q.d._default, #[nat]),
      (``twice, #[nat, x, x]), (``twice, #[nat, nat]), (``twice, #[nat, x, x, x]), (``Nat.add_comm, #[]), (`none, #[])] do
    for us in [none, some [], some [.zero], some [.param `u, .zero]] do
      if (env.find? fn).any fun c => us.any fun us => us.length != c.levelParams.length then continue
      let r := first.default fn us ps field
      say s!"instantiateStructDefaultValueFn? {fn} {ps} {us}" ⟨r.log, r.val.map (·.map shown)⟩
  for (what, d) in declarations do
    say s!"forEachSorryM {what}" (((first.sorries d fun e => step s!"[{e}]" ()) >>= fun _ => step "end" "()"))
    say s!"forEachSorryM {what}, that throws" (((first.sorries d fun e => ⟨s!"[{e}]", none⟩) >>= fun _ => step "end" "()"))
    say s!"forExprM {what}" (((first.expressions d fun e => step s!"[{e.hash}]" ()) >>= fun _ => step "end" "()"))
run_cmd do
  let env ← getEnv
  let l (n : Nat) : Walks Log := let _ := monadEnv env; let _ := lifts env; let _ := controls env; let _ := options n; inferInstance
  run env l
