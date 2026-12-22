import Lean
open Lean Widget

/-! `show_panel_widgets` and `#widget` (Lean.Widget.Commands), and the panel widget state they
leave (Lean.Widget.UserWidget's addPanelWidgetGlobal/Scoped/Local and erasePanelWidget). -/

@[widget_module]
def helloWidget : Widget.Module where
  javascript := "export default function() { return null }"

@[widget_module]
def otherWidget : Widget.Module where
  javascript := "export default function() { return 1 }"

#widget helloWidget
#widget helloWidget with Json.mkObj [("a", 1)]
#widget helloWidget with (Json.mkObj [] : Json)

def showState : MetaM Unit := do
  let ws ← evalPanelWidgets
  IO.println (ws.map (fun w => (w.id, w.javascriptHash == helloWidget.javascriptHash.val))).toList

show_panel_widgets [helloWidget]
#eval showState
show_panel_widgets [local otherWidget with Json.mkObj [("b", 2)]]
#eval showState
show_panel_widgets [-helloWidget]
#eval showState

section
show_panel_widgets [local helloWidget, otherWidget]
#eval showState
end
#eval showState

show_panel_widgets [scoped helloWidget]

namespace Foo
show_panel_widgets [scoped helloWidget]
#eval showState
end Foo
#eval showState
open Foo in
#eval showState

show_panel_widgets [helloWidget with ?x]
show_panel_widgets [helloWidget with (sorry : Json)]
show_panel_widgets [notAWidget]
#widget notAWidget
#widget helloWidget with 1 + "a"
show_panel_widgets [-notAWidget]

-- The instances' names.
#eval show MetaM Unit from do
  let env ← getEnv
  let names := env.constants.map₂.foldl (init := #[]) fun acc n _ =>
    if n.components.any (· == `_instance) then acc.push n.eraseMacroScopes else acc
  IO.println (names.qsort (·.toString < ·.toString)).toList
