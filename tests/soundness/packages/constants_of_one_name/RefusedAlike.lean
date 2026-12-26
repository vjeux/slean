module
public import Of.Alike.A2
import Of.Alike.B
-- says: (kernel) 'alike' can be two constants: the module Of.Alike.B names one that it doesn't hand on, and the module Of.Alike.A2 has one. If it's the same one, `public import` the module that declares it in Of.Alike.B
/-! The two constants say the same. But no module shows what they say, and this one isn't built again when that changes. -/
public theorem u : alike = 1 := alike_one
