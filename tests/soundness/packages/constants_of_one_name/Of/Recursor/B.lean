module
import all Of.Recursor.A
public def ClassWrap (P : Prop) : Prop := ClassHidden → P
public class inductive ClassVictim : Prop where | public roll : ClassWrap ClassVictim → ClassVictim
public instance classValue : ClassVictim := ClassVictim.roll (fun h => False.elim h)
