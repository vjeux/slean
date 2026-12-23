import Values

@[noinline] def yes (b : Bool) : Nat := match b with | true => 1 | false => 0
@[noinline] def number (o : Ordering) : Nat := match o with | .lt => 0 | .eq => 1 | .gt => 2
@[noinline] def odd (x : Option Nat) : Nat := match x with | none => 1 | some _ => 0
@[noinline] def isNone (x : Option Nat) : Nat := match x with | none => 1 | _ => 0

/-- Long enough to be compiled just in time. -/
def sum (f : UInt32 → Nat) (n : Nat) : Nat :=
  n.fold (fun i _ s => s + f (UInt32.ofNat i)) 0

theorem flags : sum (fun i => yes (flag i)) 4 = 0 := by native_decide
theorem yesses : sum (fun i => yes (flag (i % 4))) 20000 + yes (flag 4) = 1 := by native_decide
theorem orders : sum (fun i => number (order (i % 3))) 30000 = 30000 := by native_decide
theorem past : sum (fun i => number (order (i % 3))) 30000 + number (order 7) = 30002 := by native_decide
theorem odds : sum (fun i => odd (half i)) 20000 = 10000 := by native_decide
theorem nones : sum (fun i => isNone (half i)) 20000 = 10000 := by native_decide

#print axioms flags
#print axioms yesses
#print axioms orders
#print axioms past
#print axioms odds
#print axioms nones
