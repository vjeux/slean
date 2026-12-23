module
public import OfModules.B
public meta import OfModules.B
#eval marks.modify ("file" :: ·)
public theorem inModule : (marksAtA, marksAtB ()) = (["A"], ["B", "A"]) := by native_decide
#print axioms inModule
