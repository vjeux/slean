module
prelude
public import Of.Text.Types
/-! A text is `none` if it has no characters. -/
@[expose] public noncomputable def String.ofList (l : List Char) : String := List.rec (motive := fun _ => String) String.none (fun _ _ _ => String.some) l
