module
public import Through.D
public import Other
public meta import Through.D
public meta import Other

public meta def all (n : Nat) : List Nat := viaOther n :: viaAll n :: viaMeta n
public theorem right : (all 1) = [101, 11, 2, 4] := by native_decide
#print axioms right
