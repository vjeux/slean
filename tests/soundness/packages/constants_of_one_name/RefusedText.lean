module
prelude
public import Of.Text.Types
import Of.Text.Says
-- says: (kernel) the module Of.Text.Says has a literal, and nothing shows that the 'String.ofList' it goes by is this file's
/-! And here every text is `none`. -/
@[expose] public def String.ofList (_ : List Char) : String := String.none
public theorem bad : False := isSome
