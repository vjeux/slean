import Lean
open Lean Meta Grind.Arith.Cutsat

/-! spec 002 FR36: what the functions that rename cutsat's variables give for a variable that the new order doesn't have, for one past
a machine word, and for a `PersistentArray` whose fields contradict each other. Only a program asks such things.
`PersistentArray.get!` finds an element by `tailOff`, never by `size`: slean asked `size` first, which gave another value, or a panic
of its own instead of Lean's message. (An array whose `shift` and root don't go together makes official Lean's `getAux` walk for
ever, so every array here has `shift := 0` and a leaf, or nothing but a tail.) -/

def tailOnly (size tailOff : Nat) : PersistentArray Nat := { root := .leaf #[], tail := #[4, 2], size, shift := 0, tailOff }
def leafOnly (size tailOff : Nat) : PersistentArray Nat := { root := .leaf #[5, 6], tail := #[], size, shift := 0, tailOff }
def arrays : List (PersistentArray Nat) := [tailOnly 2 3, tailOnly 0 0, tailOnly 9 1, tailOnly 2 (2 ^ 64), leafOnly 9 4, leafOnly 0 2, leafOnly 2 (2 ^ 64)]
def numbers : List Nat := [0, 1, 2, 3, 4, 5, 2 ^ 32, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 30]

#eval arrays.forM fun a => IO.println s!"{numbers.map fun j => (reorderVarMap a #[j]).toList}"
#eval arrays.forM fun a => IO.println s!"{(reorderVarMap a (numbers.toArray)).toList} {(reorderVarMap a #[0, 1, 0]).toList} {(reorderVarMap a #[]).toList}"
#eval arrays.forM fun a => IO.println s!"{numbers.map fun j => a.get! j}"

abbrev P := Int.Internal.Linear.Poly
def polys : List P := [.num 7, .add 2 0 (.num 1), .add (-3) 1 (.add 6 0 (.num (-9))), .add 4 (2 ^ 64) (.add 2 (2 ^ 63) (.add 0 1 (.num 0))), .add 5 2 (.add 5 0 (.num 5))]
def orders : List (Array Nat) := [#[], #[0], #[1, 0], #[2 ^ 64, 2 ^ 64 + 1, 3], #[1, 1, 1]]
def say (f : P → Array Nat → Std.Format) : IO Unit := polys.forM fun p => orders.forM fun o => IO.println ((f p o).pretty 400)

#eval say fun p o => repr (p.reorder o)
#eval say fun p o => let c := DvdCnstr.reorder { d := 4, p, h := .core default } o; repr (c.d, c.p)
#eval say fun p o => repr (EqCnstr.reorder { p, h := .core0 default default } o).p
#eval say fun p o => repr (LeCnstr.reorder { p, h := .dec ⟨`h⟩ } o).p
#eval say fun p o => repr (DiseqCnstr.reorder { p, h := .core0 default default } o).p
def splits : PHashMap P FVarId := polys.zipIdx.foldl (fun m (p, i) => m.insert p ⟨.num `h i⟩) {}
def named (o : Array Nat) : List String := (reorderDiseqSplits splits o).toList.map fun (p, h) => s!"{repr p}: {h.name}"
#eval orders.forM fun o => IO.println (toString ((named o).toArray.qsort (· < ·)))
