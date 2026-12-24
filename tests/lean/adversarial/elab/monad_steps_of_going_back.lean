/-
spec 002 FR36: what Lean's functions that go back to a saved state ask of a monad, in order, written down by one that keeps no law (as in
monad_steps_of_single_functions.lean): with actions that give something, give nothing, or throw, and `repeat'` with goals that are assigned,
split, closed or left.
-/
import Lean
open Lean Meta

structure Log (α : Type) where
  log : String
  val : Option α
def cat (n : String) (xs : List String) : String :=
  let s := s!"{n}({",".intercalate xs})"
  if s.length ≤ 500 then s else s!"{s.take 60}..{s.length} {hash s}"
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
instance : ToString MVarId := ⟨fun g => toString g.name⟩

def oops : Exception := .error .missing "oops"
instance : MonadExceptOf Exception Log := ⟨fun e => ⟨s!"throw {e.getRef.isMissing}", none⟩, fun x h => match x.val with
  | some _ => ⟨cat "try" [x.log], x.val⟩
  | none => let y := h oops; ⟨cat "try" [x.log, y.log], y.val⟩⟩
instance : MonadRef Log := ⟨step "ref" .missing, fun _ x => ⟨cat "at" [x.log], x.val⟩⟩
instance : AddMessageContext Log := ⟨fun m => step "context" m⟩
instance : MonadError Log := {}
instance : MonadFinally Log := ⟨fun x f => let y := f x.val; ⟨cat "finally" [x.log, y.log], do return (← x.val, ← y.val)⟩⟩
instance : MonadBacktrack Nat Log := ⟨step "save" 7, fun s => step s!"back to {s}" ()⟩
def goal (i : Nat) : MVarId := ⟨.num `g i⟩
/-- `?g3` and `?g5` are assigned. -/
def mctx : MetavarContext := { ({} : MetavarContext) with
  eAssignment := (({} : PersistentHashMap MVarId Expr).insert (goal 3) (.sort 0)).insert (goal 5) (.sort 0) }
instance : MonadMCtx Log := ⟨step "mctx" mctx, fun _ => step "set mctx" ()⟩

/-- A class's field holds each function: called by name, the compiler makes a copy of it for its monad, and slean's own code isn't reached. -/
class Backs (m : Type → Type) where
  observing : m Nat → m (Option Nat)
  whenSome : m (Option Nat) → m (Option Nat)
  whenSomeNoEx : m (Option Nat) → m (Option Nat)
  when : m Bool → m Bool
  ifNoEx : m Nat → m Nat
  without : m Nat → m Nat
  save : ExceptT Nat m Nat
  restore : Nat → ExceptT Nat m Unit
  repeats : (MVarId → m (List MVarId)) → List MVarId → Nat → m (List MVarId)
  repeats1 : (MVarId → m (List MVarId)) → List MVarId → Nat → m (List MVarId)
  repeatsCore : (MVarId → m (List MVarId)) → List MVarId → Nat → m (Bool × List MVarId)
@[noinline, nospecialize] instance backs {m : Type → Type} [Monad m] [MonadError m] [MonadExcept Exception m] [MonadFinally m] [MonadBacktrack Nat m] [MonadMCtx m] : Backs m where
  observing := observing?
  whenSome := commitWhenSome?
  whenSomeNoEx := commitWhenSomeNoEx?
  when := commitWhen
  ifNoEx := commitIfNoEx
  without := withoutModifyingState
  save := saveState
  restore := restoreState
  repeats f gs n := repeat' f gs n
  repeats1 f gs n := repeat1' f gs n
  repeatsCore f gs n := repeat'Core f gs n

def throws {α : Type} (s : String) : Log α := ⟨s, none⟩
/-- What each goal comes to: 0 splits, 1 and 6 throw, 2 is closed, 4 stays as it is. -/
def tactic (g : MVarId) : Log (List MVarId) := match g.name with
  | .num _ 0 => step "split" [goal 1, goal 3, goal 2]
  | .num _ 2 => step "close" []
  | .num _ 4 => step "same" [goal 4]
  | n => throws s!"no {n}"

@[noinline, nospecialize] def run (l : Backs Log) : IO Unit := do
  for (what, x) in [("gives", step "x" 3), ("throws", throws "x"), ("two steps", bind (step "x" 3) fun n => step "y" (n + 1))] do
    say s!"observing? {what}" (l.observing x)
    say s!"commitIfNoEx {what}" (l.ifNoEx x)
    say s!"withoutModifyingState {what}" (l.without x)
  for (what, x) in [("some", step "x" (some 3)), ("none", step "x" none), ("throws", throws "x")] do
    say s!"commitWhenSome? {what}" (l.whenSome x)
    say s!"commitWhenSomeNoEx? {what}" (l.whenSomeNoEx x)
  for (what, x) in [("true", step "x" true), ("false", step "x" false), ("throws", throws "x")] do
    say s!"commitWhen {what}" (l.when x)
  let shown (x : Except Nat Nat) : String := match x with | .ok a => s!"ok {a}" | .error e => s!"error {e}"
  let s := l.save.run
  say "saveState" ⟨s.log, s.val.map shown⟩
  let s := (l.restore 5).run
  say "restoreState" ⟨s.log, s.val.map fun | .ok () => "ok" | .error e => s!"error {e}"⟩
  for gs in [[], [goal 0], [goal 1], [goal 2], [goal 3], [goal 4], [goal 5, goal 0, goal 1], [goal 6, goal 2]] do
    for n in [0, 1, 3] do
      say s!"repeat' {gs} {n}" (l.repeats tactic gs n)
      say s!"repeat1' {gs} {n}" (l.repeats1 tactic gs n)
      say s!"repeat'Core {gs} {n}" (l.repeatsCore tactic gs n)
#eval run backs
