import Lean
namespace Lean.Name.isPrefixOf
axiom eq_1 : 1 = 2
axiom eq_def : False
axiom induct : False
def match_1 : Nat := 3
axiom «match_1.eq_1» : False
axiom _unsafe_rec : False
axiom _simp_1 : False
axiom congr_simp : False
axiom hcongr_1 : False
axiom fun_cases : False
axiom sizeOf_spec : False
end Lean.Name.isPrefixOf
namespace List.lookup
axiom congr_simp : False
axiom hcongr_3 : False
axiom fun_cases : False
end List.lookup
theorem u (p : Lean.Name) (l : List (Lean.Name × Nat)) (h : l = []) : l.lookup p = none := by simp [h, List.lookup]
