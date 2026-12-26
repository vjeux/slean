import Std.Data.DTreeMap.Raw
open Std DTreeMap.Internal

/-! A `Std.DTreeMap.Raw` made by hand may say any size for a node. `erase` keeps a lone child as it is, its size
with it: the kernel says 3. slean's own code for `maxView!` built that child again and gave it the size 1, and
`native_decide` proved the opposite of what the kernel proves. -/

abbrev T := Impl Nat (fun _ => Nat)
def one (s k : Nat) : T := .inner s k k .leaf .leaf
def t : DTreeMap.Raw Nat (fun _ => Nat) := ⟨.inner 9 10 10 (.inner 5 6 6 (one 3 5) (one 1 7)) (one 1 12)⟩
def sizes : T → List Nat
  | .leaf => []
  | .inner s _ _ l r => s :: (sizes l ++ sizes r)

theorem kernel : sizes (t.erase 10).inner = [4, 2, 3, 1] := by decide
theorem compiled : sizes (t.erase 10).inner ≠ [4, 2, 3, 1] := by native_decide
theorem boom : False := compiled kernel
#print axioms kernel
#print axioms boom
