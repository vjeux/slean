-- min-lean: 4.36.0 (stock Lean up to v4.35.0 ends the process for an exponent past 32 bits, of 1 too)
/-
An odd numerator of 1 or -1 to any power, where slean's own code takes the exponent: a number cut to 64 bits is
another number.
-/
def parts : Dyadic → Int × Int
  | .zero => (0, 0)
  | .ofOdd n k _ => (n, k)

def exponents : List Nat :=
  [0, 1, 2, 3] ++ [31, 32, 63, 64, 65, 128].flatMap fun e => [2 ^ e - 1, 2 ^ e, 2 ^ e + 1]

def main : IO Unit := do
  for n in [1, -1, 2, -2] do
    IO.println s!"of {n}: {exponents.map fun e => parts (Dyadic.ofInt n ^ e)}"

#eval main
