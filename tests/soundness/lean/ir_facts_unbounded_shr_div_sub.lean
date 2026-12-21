-- check-output
-- slean-ir facts: unbounded Nat ranges must stay unbounded through shiftRight, div, sub, mod, refine
def spinShr (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => spinShr n k (acc + (10 - (n >>> 128)))

def spinDiv (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => spinDiv n k (acc + (10 - (n / (1 <<< 65))))

def spinSub (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let a := n - (1 <<< 127)
    let b := a - ((1 <<< 127) - 1)
    spinSub n k (acc + (10 - b))

#eval spinShr (1 <<< 200) 5000 0
#eval spinDiv (1 <<< 200) 5000 0
#eval spinSub (1 <<< 200) 5000 0
