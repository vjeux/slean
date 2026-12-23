module
public import P
public import Q
public meta import P
public meta import Q

public theorem right : (viaP 0, viaQ 0) = (1, 100) := by native_decide
public theorem closures : ((closureP ()).map (· 5), (closureQ ()).map (· 5)) = ([6, 11], [105, 110]) := by
  native_decide
#print axioms right
#print axioms closures
