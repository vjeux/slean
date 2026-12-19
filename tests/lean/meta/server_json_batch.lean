import Lean
open Lean Lsp Server

/-! Elaborator core's server share: the derived JSON instances of CodeActionResolveData and the
widget RPC types, against Lean's own output. -/

def params : CodeActionParams := {
  textDocument := { uri := "file:///a.lean" }
  range := { start := { line := 1, character := 2 }, «end» := { line := 3, character := 4 } }
}

#eval toJson ({ params, providerName := `Foo.bar, providerResultIndex := 3 } : CodeActionResolveData)
#eval toJson ({ params, providerName := .anonymous, providerResultIndex := 0 } : CodeActionResolveData)
#eval (fromJson? (toJson ({ params, providerName := `x.«y z», providerResultIndex := 12 } : CodeActionResolveData)) : Except String CodeActionResolveData) |>.map (fun d => (d.providerName, d.providerResultIndex))
#eval (fromJson? (Json.mkObj []) : Except String CodeActionResolveData) |>.map (·.providerResultIndex)
#eval (fromJson? (Json.mkObj [("params", toJson params), ("providerName", "a.b")]) : Except String CodeActionResolveData) |>.map (·.providerResultIndex)
#eval (fromJson? (Json.mkObj [("params", toJson params), ("providerName", 3), ("providerResultIndex", 1)]) : Except String CodeActionResolveData) |>.map (·.providerResultIndex)
#eval (fromJson? (Json.arr #[]) : Except String CodeActionResolveData) |>.map (·.providerResultIndex)

open Lean.Widget in
#eval toJson ({ sourcetext := "export default 1" } : WidgetSource)
open Lean.Widget in
#eval (fromJson? (Json.mkObj [("sourcetext", "x")]) : Except String WidgetSource) |>.map (·.sourcetext)
open Lean.Widget in
#eval (fromJson? (Json.mkObj [("sourcetext", 1)]) : Except String WidgetSource) |>.map (·.sourcetext)
open Lean.Widget in
#eval toJson ({ hash := 18446744073709551615, pos := { line := 7, character := 9 } } : GetWidgetSourceParams)
open Lean.Widget in
#eval (fromJson? (toJson ({ hash := 1234, pos := { line := 7, character := 9 } } : GetWidgetSourceParams)) : Except String GetWidgetSourceParams) |>.map (fun p => (p.hash, p.pos.line))
open Lean.Widget in
#eval (fromJson? (Json.mkObj [("hash", 5), ("pos", Json.mkObj [])]) : Except String GetWidgetSourceParams) |>.map (·.hash)
open Lean.Widget in
#eval (fromJson? (Json.mkObj [("hash", "99999999999999999999"), ("pos", Json.mkObj [])]) : Except String GetWidgetSourceParams) |>.map (·.hash)
open Lean.Widget in
#eval toJson ({ name := "w", javascript := "js" } : UserWidgetDefinition)
open Lean.Widget in
#eval (fromJson? (Json.mkObj [("name", "w")]) : Except String UserWidgetDefinition) |>.map (·.name)
