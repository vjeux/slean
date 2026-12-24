import All
import Memory

def main : IO Unit := do
  unless all == expected do throw <| IO.userError s!"{all}"
  let said := Memory.said (flag 4) (order 7) (half 3) ++ Memory.said (flag 3) (order 1) (half 8)
  unless said == Memory.expected do throw <| IO.userError s!"{said}"
