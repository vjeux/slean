import Lean
/-!
spec 002 FR17: the generic derived `RpcEncodable` instances compiled code builds from its type
parameters' instances (`deriving instance RpcEncodable for Lsp.DiagnosticWith`, `StrictOrLazy`'s
`deriving RpcEncodable`): the packet JSON with each field's JSON, the parameter's field through its
instance, decoding in field order (errors passed through unchanged), and the constructor packets
of an inductive.
-/
open Lean Server Widget Lsp

abbrev Dec := ExceptT String (ReaderT RpcObjectStore Id)

def enc [RpcEncodable α] (a : α) (st : RpcObjectStore := {}) : Json × RpcObjectStore :=
  (rpcEncode a : StateM RpcObjectStore Json).run st

def dec (α) [RpcEncodable α] (j : Json) (st : RpcObjectStore := {}) : Except String α :=
  (rpcDecode j : Dec α).run st

def parse (s : String) : Json := Json.parse s |>.toOption.get!

#eval show IO Unit from do
  let r : Range := ⟨⟨1, 2⟩, ⟨3, 4⟩⟩
  let d : DiagnosticWith String :=
    { range := r, message := "hi", severity? := some .warning, tags? := some #[.unnecessary],
      isSilent? := some true, code? := some (.string "c"), source? := some "s",
      relatedInformation? := some #[], data? := some (toJson [1, 2]), leanTags? := some #[] }
  let (j, _) := enc d
  IO.println j.compress
  match dec (DiagnosticWith String) j with
  | .ok v => IO.println (v.message, v.severity?.isSome, v.tags?.map (·.size), v.isSilent?, v.source?)
  | .error e => IO.println e
  let (j, _) := enc ({ range := r, message := "m" } : DiagnosticWith String)
  IO.println j.compress
  for s in ["{}", "{\"range\": 1}", "3",
      "{\"range\": {\"start\":{\"line\":0,\"character\":0},\"end\":{\"line\":0,\"character\":0}}, \"message\": 3}",
      "{\"range\": {\"start\":{\"line\":0,\"character\":0},\"end\":{\"line\":0,\"character\":0}}, \"message\": \"x\", \"severity\": 9}",
      "{\"range\": {\"start\":{\"line\":0,\"character\":0},\"end\":{\"line\":0,\"character\":0}}, \"message\": \"x\", \"tags\": 1, \"severity\": \"a\"}"] do
    match dec (DiagnosticWith String) (parse s) with
    | .ok v => IO.println s!"ok {v.message}"
    | .error e => IO.println e

#eval show IO Unit from do
  for x in [StrictOrLazy.strict (α := Nat) (β := String) 3, .lazy "x"] do
    let (j, _) := enc x
    IO.println j.compress
    match dec (StrictOrLazy Nat String) j with
    | .ok (.strict n) => IO.println s!"strict {n}"
    | .ok (.lazy s) => IO.println s!"lazy {s}"
    | .error e => IO.println e
  for s in ["{}", "{\"foo\": 1}", "{\"strict\": \"a\"}", "3", "{\"lazy\": 1}", "{\"strict\": 1, \"lazy\": \"b\"}"] do
    match dec (StrictOrLazy Nat String) (parse s) with
    | .ok (.strict n) => IO.println s!"strict {n}"
    | .ok (.lazy s) => IO.println s!"lazy {s}"
    | .error e => IO.println e

#eval show IO Unit from do
  -- an interactive diagnostic: `DiagnosticWith (TaggedText MsgEmbed)`, its message's embeds
  -- through `MsgEmbed`'s derived instance (a `StrictOrLazy` inside)
  let d : InteractiveDiagnostic := { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, message := .append #[.text "a", .text "b"] }
  let (j, _) := enc d
  IO.println j.compress
  match dec InteractiveDiagnostic j with
  | .ok v => IO.println (v.range.end.character)
  | .error e => IO.println e
