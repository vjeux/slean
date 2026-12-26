module
import Of.Neither.B1
import Of.Neither.B2
-- says: (kernel) 'one' can be two constants: the modules Of.Neither.B1 and Of.Neither.B2 each name one that they don't hand on. If it's the same one, `public import` the module that declares it in both
/-! Neither module that declares `one` is loaded here. -/
theorem bad : False := t2 t1
