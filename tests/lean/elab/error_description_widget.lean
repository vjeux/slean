import Lean
/-!
spec 021 FR16: `logAt` gives a named error the error-description widget, as Lean's
`MessageData.appendDescriptionWidgetIfNamed` does: the widget `errorDescriptionWidget` (its
JavaScript's hash) with the error's code and the manual's explanation URL as its props; a message
without a name gets none.
-/
open Lean Elab Command

partial def findWidget : MessageData → Option Widget.WidgetInstance
  | .ofWidget i _ => some i
  | .compose a b => findWidget a <|> findWidget b
  | .withContext _ m | .withNamingContext _ m | .nest _ m | .group m | .tagged _ m => findWidget m
  | _ => none

def showWidgets : CommandElabM Unit := do
  for m in (← get).messages.toList do
    match findWidget m.data with
    | some i =>
      IO.println s!"{i.id} {i.javascriptHash == errorDescriptionWidget.javascriptHash} {(i.props.run' {}).compress}"
    | none => IO.println "no widget"
  modify fun s => { s with messages := {} }

#eval show CommandElabM Unit from do
  Lean.«logNamedError» `lean.unknownIdentifier m!"a named error"
  Lean.«logNamedWarning» `lean.inferBinderTypeFailed m!"a named warning"
  logError m!"an unnamed error"
  showWidgets
