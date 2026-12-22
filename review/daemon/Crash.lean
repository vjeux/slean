unsafe def boom (n : Nat) : IO Unit := do
  IO.sleep 2000
  let p : Nat × Nat := unsafeCast n
  IO.println s!"{p.1}"
#eval boom 0x200000000000
