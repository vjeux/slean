import Lean
/-!
spec 002 FR17: derived `Inhabited` instances of parametric types (lean-derive's, written from
their IR): the instance takes its parameters (types erased, `Inhabited` dictionaries passed on),
its default is built from closed terms and closures over the compiled lambdas.
-/
open Lean

#eval let r := (default : JsonRpc.Request Nat); s!"{r.method.quote} {r.param}"
#eval let r := (default : JsonRpc.Notification Nat); s!"{r.method.quote} {r.param}"
#eval (default : JsonRpc.Response Nat).result
#eval let r := (default : JsonRpc.ResponseError Nat); s!"{r.message.quote} {r.data?}"
#eval ((default : AssocList Nat Nat).toList)
#eval match (default : LOption Nat) with | .none => "none" | .some n => s!"some {n}" | .undef => "undef"
#eval match (default : Widget.TaggedText Nat) with | .text s => s!"text {s.quote}" | _ => "other"
#eval (default : EnvExtension Nat).idx
#eval ((default : Lsp.DiagnosticWith String).message)
#eval show IO Unit from do
  let ext := (default : EnvExtension Nat)
  try
    let s ← ext.mkInitial
    IO.println s!"mkInitial: {s}"
  catch e => IO.println s!"mkInitial threw: {e}"
