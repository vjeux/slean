-- spec 040 FR133: a file that changes nothing, and runs until its stack is full. Whoever runs beside it in one process and after it is left
-- alone.
-- ends: 134 deep recursion was detected
partial def f (n : Nat) : Nat := 1 + f (n + 1)
#eval f 0
