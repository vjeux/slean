module
public import Of.User
public import Of.Other
/-! Compiled with an import of the two, and run by `Asks.lean`. -/
public def compiled (n : Nat) : Nat := viaSlow n
public def namesIt (n : Nat) : Nat := deep n
