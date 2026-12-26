module
prelude
public import Of.Text.Types
import Of.Text.Makes
/-! What comes of it, in a statement that names no function: the kernel takes a text for `String.ofList` of its characters. -/
public theorem isSome : String.rec (motive := fun _ => Prop) False True "a" := True.intro
