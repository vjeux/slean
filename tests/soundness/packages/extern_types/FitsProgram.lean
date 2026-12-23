import Fits
def main : IO Unit := do
  unless Fits.lessOften 20000 true == false do
    throw <| IO.userError "a big number is below a smaller one"
  unless Fits.loop 20000 == 21066 && Fits.add (α := Nat) (fun _ => trivial) (2 ^ 64) 5 == 2 ^ 64 + 5 do
    throw <| IO.userError s!"{Fits.loop 20000}"
