import Lean
namespace Lib
@[noinline] def times (n : Nat) : Nat := n * 7 + 1
@[noinline] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
@[noinline] def adder (k : Nat) : Nat → Nat := fun n => n + k
/-- A closure in an environment extension's state. -/
structure Entry where
  f : Nat → Nat
  deriving Inhabited
initialize entries : Lean.SimplePersistentEnvExtension Nat (List Entry) ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => ⟨adder n⟩ :: s
    addImportedFn := fun _ => [⟨adder 100⟩, ⟨times⟩] }
def run (l : List Entry) (n : Nat) : List Nat := l.map fun e => e.f n
end Lib
