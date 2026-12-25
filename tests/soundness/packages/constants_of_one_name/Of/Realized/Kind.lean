module
/-! Lean makes a theorem about `isA` in each module that splits it. -/
public inductive Kind where | a | b | c | d | e
@[expose] public def isA : Kind → Bool | .a => true | _ => false
