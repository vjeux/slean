-- spec 040 FR133: a file that changes nothing, and panics. Whoever runs beside it in one process and after it is left alone.
-- ends: 0 PANIC at
def p (n : Nat) : Nat := if n = 0 then panic! "no" else n
#eval p 0
