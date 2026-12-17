/-!
spec 036 FR5 Layer 2 (v4.33): exercises 6-field `CasesInfo` (no `motivePos`), `wrapInstance`
(3-bool signature before `exposeAux` in v4.34), and `TerminationHints` (6 fields before
`warnIfRedundant` in v4.35).
-/
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

#eval ack 2 3

class MyAdd (α : Type) where
  add : α → α → α

instance : MyAdd Nat where
  add := Nat.add

theorem myAdd_comm_test : MyAdd.add 2 3 = 5 := rfl

inductive Color where | red | green | blue

def colorCode : Color → Nat
  | .red => 1
  | .green => 2
  | .blue => 3

#eval colorCode .green
