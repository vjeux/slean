import Held

#eval (written, orWritten 0, (List.range 3).map orWritten)
def sum (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do s := s + orWritten (i % 2)
  return s
#eval sum 20000
