@[extern "slean_test_no_such_symbol"]
opaque missing : Nat → Nat

def compute (n : Nat) : Nat := missing n + 1

def main : IO Unit := do
  IO.println "before"
  IO.println (toString (compute 3))
  IO.println "after"
