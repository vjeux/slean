module
import all Lean.Data.Iterators.Producers.PersistentHashMap
public meta import Lean.Data.PersistentHashMap
/-! spec 016 FR18: `Lean.PersistentHashMap.Zipper.measure` counts what's left of a walk. The walk's cells are written here into the
memory of objects with a field more, and the count is that of the walk in cells of its own: the rest is where the type has it, not
where the object ends. -/
open Lean PersistentHashMap
set_option compiler.extract_closed false
inductive Entries (α : Type) where
  | done | a (entries : α) (rest : α) (behind : String) | b
inductive Collision (α : Type) where
  | done | a | b (keys vals rest : α) (behind : String)
unsafe def entries (es : Array (Entry Nat Nat (Node Nat Nat))) (rest : Zipper Nat Nat) : Zipper Nat Nat :=
  unsafeCast (Entries.a (unsafeCast es.toSubarray) rest "behind it")
unsafe def collision (keys vals : Array Nat) (rest : Zipper Nat Nat) : Zipper Nat Nat :=
  unsafeCast (Collision.b (unsafeCast keys.toSubarray) (unsafeCast vals.toSubarray) rest "behind it")
@[noinline] def ordinary (n : Nat) : Zipper Nat Nat :=
  .consCollision #[n].toSubarray #[n].toSubarray rfl (.consEntries #[.entry n n, .entry 3 n].toSubarray .done)
@[noinline] unsafe def longer (n : Nat) : Zipper Nat Nat :=
  collision #[n] #[n] (entries #[.entry n n, .entry 3 n] .done)
#eval (ordinary 7).measure
#eval (longer 7).measure
#eval (entries #[.entry 1 2] (longer 7)).measure
