module
prelude
import all Of.Literal.N1
/-! a recursor with a number in it, whose type only this module has -/
set_option genCtorIdx false
set_option genSizeOf false
set_option genInjectivity false
public def Wrap (P : Prop) : Prop := PP (2 : Nat) → P
public class inductive Num : Prop where | public roll : Wrap Num → Num
public axiom num : Num
