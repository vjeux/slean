import Lean
open Lean Server

instance : Nonempty RequestCancellationToken := by
  have : Nonempty (IO.Promise Unit) := inferInstance
  have : Nonempty IO.CancelToken := inferInstance
  exact ⟨⟨Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty, Classical.ofNonempty⟩⟩

/-- A token of the program's own, cancelled already: `lean` waits at its end for one that isn't. -/
initialize token : RequestCancellationToken ← do
  let token ← RequestCancellationToken.new
  token.cancelByCancelRequest
  token.cancelByEdit
  return token
