/-!
`Dyadic.ofInt` and `Dyadic.ofIntWithPrec` count the zeros a number ends with in one step, however many they are. One bit after the other, as slean had it
on Lean 4.37, takes the square of the number's length. (specs/002-port-structure/spec.md, FR35)
-/
def parts : Dyadic → Nat × Nat × Int
  | .zero => (0, 0, 0)
  | .ofOdd n k _ => (n.natAbs.log2, n.natAbs % 1000003, k)

#eval parts (Dyadic.ofInt 0)
#eval parts (Dyadic.ofInt (-12))
#eval parts (Dyadic.ofInt (-(10 ^ 300000)))
#eval parts (Dyadic.ofInt (2 ^ 3000000))
#eval parts (Dyadic.ofIntWithPrec (3 * 2 ^ 2000000) (2 ^ 70))
#eval parts (Dyadic.ofIntWithPrec (-(2 ^ 64)) (-(2 ^ 64)))

def main : IO Unit := do
  IO.println s!"{parts (Dyadic.ofInt 0)}"
  IO.println s!"{parts (Dyadic.ofInt (-12))}"
  IO.println s!"{parts (Dyadic.ofInt (-(10 ^ 300000)))}"
  IO.println s!"{parts (Dyadic.ofInt (2 ^ 3000000))}"
  IO.println s!"{parts (Dyadic.ofIntWithPrec (3 * 2 ^ 2000000) (2 ^ 70))}"
  IO.println s!"{parts (Dyadic.ofIntWithPrec (-(2 ^ 64)) (-(2 ^ 64)))}"
