/-!
Constant folding (spec 023 FR69, spec 036 FR2): `Nat.shiftLeft` of two literals. From v4.37
`foldNatShiftLeft` folds it only below `natShiftLeftThreshold` (65536), so a larger shift stays a
call (the runtime aborts on a shift past 32 bits); compiled byte for byte as the reference compiles
it, on each version.
-/
def shiftSmall : Nat := 3 <<< 40

def shiftAtThreshold : Nat := 1 <<< 65536

def shiftVar (n : Nat) : Nat := n <<< 70000
