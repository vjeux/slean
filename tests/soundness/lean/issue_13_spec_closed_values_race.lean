-- repeat: 6
-- #13: speculative rollback + ClosedValues must never poison a later declaration
def heavy (k : Nat) : Nat :=
  let rec loop : Nat → Nat → Nat
    | 0, acc => acc
    | n + 1, acc => loop n (acc + 1)
  loop 4000 k

def c : Nat := 1
theorem check_c : heavy c = 4001 := rfl
theorem bad_c : heavy c = 4002 := rfl
#print axioms check_c
#print axioms bad_c
