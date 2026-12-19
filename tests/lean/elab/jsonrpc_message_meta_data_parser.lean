module

import all Lean.Data.JsonRpc

/-!
`Lean.JsonRpc.messageMetaDataParser` and its `parseStr`/`parseRequestID` helpers (the watchdog's
partial reader of compressed JSON-RPC messages), run directly: successes and the error positions
and messages of failures.
-/

open Lean JsonRpc

def showMD : MessageMetaData → String
  | .request id m => s!"request {id} {m}"
  | .notification m => s!"notification {m}"
  | .response id => s!"response {id}"
  | .responseError id code msg data? => s!"responseError {id} {toJson code} {msg} {data?.map (·.compress)}"

def run (s : String) : String :=
  match (messageMetaDataParser s).run s with
  | .ok md => showMD md
  | .error e => s!"error: {e}"

#eval run "{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"initialize\",\"params\":{}}"
#eval run "{\"id\":\"abc\",\"jsonrpc\":\"2.0\",\"method\":\"textDocument/hover\"}"
#eval run "{\"id\":null,\"jsonrpc\":\"2.0\",\"result\":3}"
#eval run "{\"id\":2.5,\"jsonrpc\":\"2.0\",\"result\":null}"
#eval run "{\"jsonrpc\":\"2.0\",\"method\":\"$/cancelRequest\",\"params\":{\"id\":1}}"
#eval run "{\"error\":{\"code\":-32601,\"message\":\"nope\"},\"id\":7,\"jsonrpc\":\"2.0\"}"
#eval run "{\"error\":{\"code\":-32601,\"message\":\"nope\",\"data\":[1]},\"id\":\"x\",\"jsonrpc\":\"2.0\"}"
#eval run "{\"error\":{\"code\":-32601},\"id\":7,\"jsonrpc\":\"2.0\"}"
#eval run "{\"error\":3}"
#eval run "{\"foo\":1}"
#eval run "{\"id\":1,\"jsonrpc\":\"2.0\",\"params\":3}"
#eval run "{\"id\":nul"
#eval run "{\"id\":-"
#eval run "{\"id\":[1]}"
#eval run "{"
#eval run ""
#eval run "{\"jsonrpc\":\"2.0\",\"method\":\"a\\u0041\\n\"}"
#eval run "{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":\"unterminated"
#eval run "{\"id\":1,\"jsonrpc\":\"2.0\",\"method\":x"
def runStr (s : String) : String :=
  match messageMetaDataParser.parseStr.run s with
  | .ok r => s!"ok {r}"
  | .error e => s!"error: {e}"

def runId (s : String) : String :=
  match messageMetaDataParser.parseRequestID.run s with
  | .ok id => s!"ok {id}"
  | .error e => s!"error: {e}"

#eval runStr "\"héllo\" rest"
#eval runStr "x"
#eval runStr "\"a\\qb\""
#eval runId "42"
#eval runId "\"s\""
#eval runId "null"
#eval runId "nil"
#eval runId "1e"
