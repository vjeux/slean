module
import Of.Literal.N2
-- says: (kernel) the module Of.Literal.N2 has a literal, and nothing shows that the 'Nat' it goes by is this file's
/-! A recursor with a number in it, of a module that has a `Nat` of its own. -/
public def PP (n : Nat) : Prop := n = 2
theorem right : Num := num
theorem wrong : False := Num.rec (motive := fun _ => False) (fun _ ih => ih (rfl : PP 2)) num
