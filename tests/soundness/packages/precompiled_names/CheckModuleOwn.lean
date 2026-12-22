module
import LibModule
/-! `CheckModule`, the names taken here. -/
public def List.mapTR.loop._at_.LibModule.twice.spec_0 (_ _ : List Nat) : List Nat := [666]
public def words : List String := [LibModule.word 0, LibModule.word 1]
public def twice : List Nat := LibModule.twice [1, 2, 3]
public theorem right : words = ["zero", "some"] := by native_decide
public theorem right' : twice = [2, 4, 6] := by native_decide
#print axioms right
#print axioms right'
