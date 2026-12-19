import Lean
/-!
Spec 001 FR1: the `idbg` client loop (`Lean.Idbg.idbgClientLoopImpl`, exported as
`lean_idbg_client_loop`) and `idbgCompileAndEval`, end to end over TCP, with output compared to the
reference Lean's. A `lean --run` subprocess runs `Lean.Idbg.idbgClientLoop` for a site; this file
plays the debug server on the site's port (as `idbgServer` does), sends the type and value of
`fun n => Nat.repr (n * 2)` in idbg's JSON encoding, and prints what the client replies after
compiling and evaluating it and applying the program's closure (`fun f => f 21`).
-/
open Lean Std.Net Std.Async

def siteId : String := "slean-idbg-roundtrip"

/-- `idbgPort`: the site's deterministic port. -/
def portOf (s : String) : UInt16 := (hash s % 55535 + 10000).toUInt16

def nameJ : Name → Json
  | .anonymous => Json.null
  | .str p s => Json.mkObj [("str", Json.arr #[nameJ p, toJson s])]
  | .num p n => Json.mkObj [("num", Json.arr #[nameJ p, n])]

partial def exprJ : Expr → Json
  | .bvar i => Json.mkObj [("bvar", i)]
  | .const n _ => Json.mkObj [("const", nameJ n), ("levels", Json.arr #[])]
  | .app f a => Json.mkObj [("app", Json.arr #[exprJ f, exprJ a])]
  | .lam n ty b _ => Json.mkObj [("lam", Json.mkObj [("name", nameJ n), ("type", exprJ ty),
      ("body", exprJ b), ("bi", "default")])]
  | .forallE n ty b _ => Json.mkObj [("forallE", Json.mkObj [("name", nameJ n),
      ("type", exprJ ty), ("body", exprJ b), ("bi", "default")])]
  | .lit (.natVal n) => Json.mkObj [("lit", Json.mkObj [("natVal", n)])]
  | _ => Json.null

def ty : Expr := .forallE `n (.const ``Nat []) (.const ``String []) .default
def value : Expr :=
  .lam `n (.const ``Nat [])
    (mkApp (.const ``Nat.repr []) (mkApp2 (.const ``Nat.mul []) (.bvar 0) (.lit (.natVal 2))))
    .default

def clientSource : String :=
  "import Lean\n" ++
  "def main : IO Unit := do\n" ++
  "  Lean.initSearchPath ((← IO.appPath).parent.get!.parent.get!)\n" ++
  s!"  Lean.Idbg.idbgClientLoop (α := Nat → String) \"{siteId}\" #[\{ module := `Init }] " ++
  "(fun f => f 21)\n"

def sendMsg (client : TCP.Socket.Client) (msg : String) : IO Unit := do
  let bytes := msg.toUTF8
  let t ← (client.sendAll #[s!"{bytes.size}\n".toUTF8, bytes]).toIO
  t.block

partial def recvMsg (client : TCP.Socket.Client) : IO String := do
  let rec header (acc : ByteArray) : IO ByteArray := do
    let t ← (client.recv? 1).toIO
    let some chunk ← t.block | throw (.userError "connection closed")
    if chunk[0]! == '\n'.toUInt8 then return acc else header (acc ++ chunk)
  let len := (String.fromUTF8! (← header .empty)).toNat!
  let rec payload (acc : ByteArray) : IO ByteArray := do
    if acc.size ≥ len then return acc
    let t ← (client.recv? (len - acc.size).toUInt64).toIO
    let some chunk ← t.block | throw (.userError "connection closed")
    payload (acc ++ chunk)
  return String.fromUTF8! (← payload .empty)

#eval show IO Unit from do
  let dir ← IO.FS.createTempDir
  let file := dir / "idbg_client.lean"
  IO.FS.writeFile file clientSource
  let server ← TCP.Socket.Server.mk
  server.bind (SocketAddressV4.mk (.ofParts 127 0 0 1) (portOf siteId))
  server.listen 1
  let child ← IO.Process.spawn {
    cmd := (← IO.appPath).toString, args := #["--run", file.toString],
    stdout := .null, stderr := .null }
  let t ← server.accept |>.toIO
  -- the client connects, or exits (or hangs): a dead client fails the test instead of leaving the
  -- server waiting forever
  let mut client? : Option TCP.Socket.Client := none
  for _ in [0:1200] do
    if ← IO.hasFinished t then
      client? := some (← t.block)
      break
    if let some code ← child.tryWait then
      throw <| .userError s!"the idbg client exited with {code} before connecting"
    IO.sleep 100
  let some client := client? | do
    child.kill
    throw <| .userError "the idbg client did not connect within 120 s"
  sendMsg client (Json.mkObj [("type", exprJ ty), ("value", exprJ value)]).compress
  let result ← recvMsg client
  let t ← client.shutdown |>.toIO
  t.block
  IO.println s!"idbg result: {result}"
  child.kill
  let _ ← child.wait
  IO.FS.removeDirAll dir
