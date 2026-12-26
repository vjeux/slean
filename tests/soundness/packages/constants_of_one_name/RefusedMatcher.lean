module
import Of.Matcher.B
-- says: (kernel) 'Producer.T' can be two constants: the module Of.Matcher.B names one that it doesn't hand on, and this file has one. If it's the same one, `public import` the module that declares it in Of.Matcher.B
/-! Report 17245: the theorem that Lean makes for a match on `Producer.T` in `Of.Matcher.B`, and another `Producer.T` here. -/
public inductive Producer.T : Type where | a | b
public theorem boom : False := Producer.f.fun_cases (motive := fun | .a => True | .b => False) trivial Producer.T.b
