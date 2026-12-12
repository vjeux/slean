import Lean
/-!
spec 002 FR17: derived `RpcEncodable` instances (Lean/Server/Rpc/Deriving.lean), which lean-derive
writes: a structure's fields encoded in order through each field's own instance into its packet's
JSON (`x?` fields omitted when `none`, read back as `none` when absent or `null`), RPC references
numbered and reused through the store, an inductive's constructor packet, a widget's `props` run
on the store, and decoding errors passed through unchanged.
-/
open Lean Server Widget Lsp

abbrev Dec := ExceptT String (ReaderT RpcObjectStore Id)

def enc [RpcEncodable α] (a : α) (st : RpcObjectStore := {}) : Json × RpcObjectStore :=
  (rpcEncode a : StateM RpcObjectStore Json).run st

def dec (α) [RpcEncodable α] (j : Json) (st : RpcObjectStore := {}) : Except String α :=
  (rpcDecode j : Dec α).run st

def code (s : String) : CodeWithInfos := .text s

#eval show IO Unit from do
  let r ← WithRpcRef.mk (MessageData.ofFormat "hi")
  let (j, st) := enc ({ msg := r, indent := 2 } : MsgToInteractive)
  IO.println j.compress
  IO.println st.nextRef
  -- the same object again: the same reference, counted twice
  let (j2, st2) := enc ({ msg := r, indent := 3 } : MsgToInteractive) st
  IO.println j2.compress
  IO.println st2.nextRef
  match dec MsgToInteractive j st2 with
  | .ok v => IO.println v.indent
  | .error e => IO.println e
  match dec MsgToInteractive (Json.parse "{\"msg\": {\"__rpcref\": \"7\"}, \"indent\": 1}" |>.toOption.get!) st2 with
  | .ok v => IO.println v.indent
  | .error e => IO.println e

#eval show IO Unit from do
  let h : InteractiveHypothesisBundle :=
    { names := #["a", "b"], fvarIds := #[⟨`x⟩, ⟨`y⟩], type := code "Nat", val? := some (code "1"),
      isInstance? := some false }
  let (j, _) := enc h
  IO.println j.compress
  match dec InteractiveHypothesisBundle j with
  | .ok v => IO.println (v.names, v.fvarIds.map (·.name), v.val?.isSome, v.isInstance?, v.isType?)
  | .error e => IO.println e
  match dec InteractiveHypothesisBundle (Json.parse "{\"names\": 1}" |>.toOption.get!) with
  | .ok _ => IO.println "ok"
  | .error e => IO.println e

#eval show IO Unit from do
  let g : InteractiveGoal :=
    { hyps := #[], type := code "True", ctx := ← WithRpcRef.mk {
        env := ← mkEmptyEnvironment, fileMap := default, ngen := {}, mctx := {}, options := {},
        currNamespace := .anonymous, openDecls := [] },
      userName? := some "h", goalPrefix := "⊢ ", mvarId := ⟨`m⟩ }
  let (j, st) := enc ({ goals := #[g, g] } : InteractiveGoals)
  IO.println j.compress
  IO.println st.nextRef
  match dec InteractiveGoals j st with
  | .ok v => IO.println (v.goals.size, v.goals.map (·.userName?), v.goals.map (·.mvarId.name))
  | .error e => IO.println e
  match dec InteractiveGoals (Json.parse "{\"goals\": 3}" |>.toOption.get!) st with
  | .ok _ => IO.println "ok"
  | .error e => IO.println e

#eval show IO Unit from do
  let w : WidgetInstance := { id := `w, javascriptHash := 42, props := pure (toJson [1, 2]) }
  let p : PanelWidgetInstance := { w with range? := some ⟨⟨1, 2⟩, ⟨3, 4⟩⟩ }
  let (j, _) := enc ({ widgets := #[p, { w with name? := some "n" }] } : GetWidgetsResponse)
  IO.println j.compress
  match dec GetWidgetsResponse j with
  | .ok v =>
    IO.println (v.widgets.map (·.id), v.widgets.map (·.javascriptHash), v.widgets.map (·.name?))
    IO.println ((v.widgets.map fun w => ((w.props.run {}).1)).map (·.compress))
  | .error e => IO.println e

#eval show IO Unit from do
  let (j, _) := enc ({ type := some (code "t"), exprExplicit := none, doc := some "d" } : InfoPopup)
  IO.println j.compress
  match dec InfoPopup j with
  | .ok v => IO.println (v.type.isSome, v.exprExplicit.isSome, v.doc)
  | .error e => IO.println e
  let (j, _) := enc ({ query := "q", msg := .append #[.text "a", .text "b"] } : HighlightMatchesParams)
  IO.println j.compress
  for e in [HighlightedMsgEmbed.highlighted, .expr (.text "x")] do
    let (j, _) := enc e
    IO.println j.compress
    match dec HighlightedMsgEmbed j with
    | .ok .highlighted => IO.println "highlighted"
    | .ok (.expr _) => IO.println "expr"
    | .ok _ => IO.println "other"
    | .error e => IO.println e
  match dec HighlightedMsgEmbed (Json.parse "{\"foo\": 1}" |>.toOption.get!) with
  | .ok _ => IO.println "ok"
  | .error e => IO.println e
