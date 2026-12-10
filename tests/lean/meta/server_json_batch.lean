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
