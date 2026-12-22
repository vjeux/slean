-- check-output
import Lean
/-!
Adversarial Meta test (spec 006 FR16, spec 003 FR17): a thread reads a module's file and frees it, again and
again, while others elaborate definitions, proofs and `#eval`s that have nothing to do with it. What
another thread frees changes nothing for them: slean ended with an internal error, names being
resolved as a file was freed.
-/
open Lean Elab

namespace FreedOnAnotherThread

def nothing : ModuleData :=
  { isModule := false, imports := #[], constNames := #[`freed]
    constants := #[], extraConstNames := #[], entries := #[] }

unsafe def freeOnce (file : System.FilePath) : IO Unit := do
  let (_, region) ← readModuleData file
  region.free

def text : String := "
open Nat List in
def rev : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => rev xs (x :: acc)
theorem rev_length (xs acc : List Nat) : (rev xs acc).length = xs.length + acc.length := by
  induction xs generalizing acc with
  | nil => simp [rev]
  | cons x xs ih => simp [rev, ih]; omega
namespace Shapes
class Shape (α : Type) where area : α → Nat
structure Square where side : Nat
  deriving Repr, BEq, DecidableEq
instance : Shape Square := ⟨fun s => s.side * s.side⟩
instance [Shape α] [Shape β] : Shape (α × β) := ⟨fun p => Shape.area p.1 + Shape.area p.2⟩
theorem area_pair (a b : Square) : Shape.area (a, b) = a.side * a.side + b.side * b.side := by
  simp [Shape.area]
#eval Shape.area (Square.mk 3, Square.mk 4)
end Shapes
inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)
def Tree.size : Tree → Nat
  | leaf => 0
  | node l _ r => l.size + 1 + r.size
theorem Tree.size_leaf : Tree.leaf.size = 0 := by simp [Tree.size]
example (a b c : Nat) (h : a < b) (h' : b < c) : a + 1 < c := by omega
example (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by grind
example (a b : Nat) : a + b = b + a := by rw [Nat.add_comm]
#print axioms rev_length
#eval (rev [1, 2, 3] [], (Tree.node .leaf 1 .leaf).size)
example : 1 + 1 = 3 := by decide
"

/-- What `text` elaborates to in `env`: its messages. -/
def elaborated (env : Environment) : IO (List String) := do
  let state ← IO.processCommands (Parser.mkInputContext text "<text>") {} (Command.mkState env {} {})
  state.commandState.messages.toList.mapM fun m => return (← m.toString)

unsafe def run : CoreM Unit := do
  let env ← getEnv
  IO.FS.withTempDir fun dir => do
    let file := dir / "FreedElsewhere.olean"
    saveModuleData file `FreedElsewhere nothing
    let stop ← IO.mkRef false
    let frees ← IO.asTask (prio := .dedicated) do
      while !(← stop.get) do freeOnce file
    let mut all := []
    for _ in [0:12] do
      let tasks ← (List.range 4).mapM fun _ => IO.asTask (elaborated env)
      for t in tasks do all := (← IO.ofExcept t.get) :: all
    stop.set true
    IO.ofExcept frees.get
    for messages in all.eraseDups do
      IO.println s!"{all.countP (· == messages)} times:"
      for m in messages do IO.print m

end FreedOnAnotherThread

#eval FreedOnAnotherThread.run
