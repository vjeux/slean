module
import Of.Recursor.B
-- says: (kernel) 'ClassHidden' can be two constants: the module Of.Recursor.B names one that it doesn't hand on, and this file has one. If it's the same one, `public import` the module that declares it in Of.Recursor.B
/-! Report 14875: a recursor names what isn't handed on. -/
public inductive ClassHidden : Prop where | intro
public theorem bad : False := ClassVictim.rec (motive := fun _ => False) (fun _ ih => ih ClassHidden.intro) classValue
