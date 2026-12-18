import Lean.Data.Html.Widget

/-!
spec 036 FR5: Lean v4.37.0's `Lean.Data.Html.Widget`, which slean ports to Rust: the builtin
`htmlWidget` module (its JavaScript and hash), the `MessageData` of an `Html` value (a widget
instance of `htmlWidget` whose props hold the rendered HTML, falling back to that HTML as plain
text) and the `ToMessageData Html` instance. The output is compared with stock Lean's.
-/

open Lean

#eval Html.htmlWidget.javascriptHash
#eval Html.htmlWidget.javascript

def sample : Html :=
  .element "p" #[("class", "note")] (.seq #[.text "a < b & c", .raw "<br/>", .text "done"])

/-- What the message shows in plain-text contexts, and the widget instance's id, hash and props. -/
def showMsg (m : MessageData) : IO Unit := do
  IO.println (← m.toString)
  match m with
  | .ofWidget wi alt =>
    IO.println s!"widget {wi.id} {wi.javascriptHash}"
    let (props, _) := wi.props.run {}
    IO.println props.compress
    IO.println (← alt.toString)
  | _ => IO.println "not a widget"

#eval showMsg (Html.toMessageData sample)
#eval showMsg (toMessageData sample)
#eval showMsg (toMessageData (Html.text ""))
#eval showMsg m!"before {sample} after"
