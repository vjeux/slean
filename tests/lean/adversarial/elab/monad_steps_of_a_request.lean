import Lean
/-!
`CancellableT.checkCancelled` in a monad that writes down each step it's asked for: called by its instances, as a program does whose monad
the compiler doesn't know, and by the class. What it answers for a new token, after an edit and after a request to cancel.
(specs/002-port-structure/spec.md, FR36)
-/
open Lean Server

structure Log (α : Type) where
  asked : String
  val : Option α
instance : Monad Log where
  pure a := ⟨"p", some a⟩
  bind x f := match x.val with
    | some a => let y := f a; ⟨s!"b({x.asked},{y.asked})", y.val⟩
    | none => ⟨s!"b({x.asked})", none⟩
  map f x := ⟨s!"m({x.asked})", x.val.map f⟩
unsafe def now {α : Type} (x : BaseIO α) : Log α := ⟨"io", some (unsafeBaseIO x)⟩
@[implemented_by now] def later {α : Type} (_ : BaseIO α) : Log α := ⟨"io", none⟩
instance : MonadLift BaseIO Log := ⟨later⟩

/-- A class's field holds the function itself: compiled code expands it where it's called. -/
class Asks (m : Type → Type) where
  check : CancellableT m Unit
  byClass : MonadCancellable (CancellableT m)
  run : RequestCancellationToken → CancellableT m Unit → m (Except RequestCancellation Unit)
@[noinline, nospecialize] instance asks {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] : Asks m :=
  ⟨CancellableT.checkCancelled, inferInstance, CancellableT.run⟩

@[noinline, nospecialize] def see (a : Asks Log) (tk : RequestCancellationToken) (name : String) : IO Unit := do
  for (how, x) in [("checkCancelled", a.run tk a.check), ("by the class", a.run tk a.byClass.checkCancelled)] do
    IO.println s!"{name}, {how}: {x.asked} {match x.val with | some (.ok _) => "ok" | some (.error _) => "cancelled" | none => "none"}"

#eval show IO Unit from do
  let tk ← RequestCancellationToken.new
  see asks tk "new"
  tk.cancelByEdit
  see asks tk "an edit"
  tk.cancelByCancelRequest
  see asks tk "a request"
