def two := 1 + 1
theorem two_eq : two = 2 := rfl
set_option pp.explicit true in
#print two
#print axioms two_eq
