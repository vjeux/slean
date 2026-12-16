import Lean
/-!
spec 002 FR17: the server log's private `LogEntry` JSON (derived) over its fields' hand-written
instances: `Std.Time.DateTime` (Logging.lean's local ISO 8601 instance) and `JsonRpc.Message`,
written through `writeLogEntry` and read back with the time checked, then dropped.
-/
open Lean Lean.Server.Logging Lean.JsonRpc

def roundTrip (dir : MessageDirection) (msg : JsonRpc.Message) : IO Unit := do
  let path : System.FilePath := "derived_log_entry_json.log.tmp"
  let cfg : LogConfig := { isEnabled := true, logFile := path, allowedMethods? := none, disallowedMethods? := none }
  IO.FS.withFile path .write fun h => writeLogEntry cfg {} h dir msg
  let line := ((← IO.FS.readFile path).splitOn "\n").head!
  IO.FS.removeFile path
  match Json.parse line with
  | .ok j =>
    let time := j.getObjValD "time"
    let isDate := match time with
      | .str s => (Std.Time.DateTime.fromISO8601String s).isOk
      | _ => false
    IO.println s!"time is an ISO 8601 date: {isDate}"
    IO.println (j.setObjVal! "time" "<time>").compress
  | .error e => IO.println e

#eval roundTrip .clientToServer (Message.notification "initialized" none)
#eval roundTrip .serverToClient (Message.notification "window/logMessage" (some (.obj (Json.mkObj [("message", "hi")]).getObj?.toOption.get!)))
#eval roundTrip .clientToServer (Message.request (RequestID.str "a") "textDocument/hover" (some (.obj (Json.mkObj [("x", Json.num 1)]).getObj?.toOption.get!)))
