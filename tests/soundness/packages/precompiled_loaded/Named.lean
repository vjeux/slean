import Lean
/-- Registering it a second time is an error. -/
register_option named.opt : Nat := { defValue := 7 }
