-- #15 / D3: HPow.hPow abbreviation with huge exponent behind let/def must refuse identically to stock
def kHuge : Nat := 4294967296
theorem badPow : (1 + 1) ^ kHuge = 2 ^ kHuge := rfl
#print axioms badPow
