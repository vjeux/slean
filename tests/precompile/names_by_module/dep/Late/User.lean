module
public import Late.Slow
import Late.Own
meta import Late.Base
/-! It has `Late.Base` at compile time alone, and that one names nothing of `Late.Low`'s: `Late.low` is `Late.Own`'s here. -/
public def Late.user (n : Nat) : Nat := Late.low n
