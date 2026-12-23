import Lean
/-! Every table the process of a module holds when the module starts: each reference (`IO.Ref`) that is a constant
of Lean's, with what it holds, by name; and the number of each internal exception, which a message shows. -/
open Lean Meta Elab Command

/-- What a table holds, as text: names, strings and numbers as they are, `_` for what has neither. -/
class Shown (α : Type _) where shown : α → String
export Shown (shown)
/-- `xs`, in the order of their texts. -/
def inOrder (xs : List String) : String := "{" ++ ", ".intercalate (xs.toArray.qsort (· < ·)).toList ++ "}"
instance (priority := low) {α : Type _} : Shown α := ⟨fun _ => "_"⟩
instance : Shown Name := ⟨toString⟩
instance : Shown String := ⟨fun s => s.replace "\n" " "⟩
instance : Shown Nat := ⟨toString⟩
instance : Shown Bool := ⟨toString⟩
instance {α : Type _} [Shown α] : Shown (Option α) := ⟨fun x => (x.map shown).getD "none"⟩
instance {α : Type _} {β : Type _} [Shown α] [Shown β] : Shown (α × β) := ⟨fun (a, b) => s!"{shown a} ↦ {shown b}"⟩
instance {α : Type _} [Shown α] : Shown (List α) := ⟨fun l => "[" ++ ", ".intercalate (l.map shown) ++ "]"⟩
instance {α : Type _} [Shown α] : Shown (Array α) := ⟨fun a => shown a.toList⟩
instance {κ : Type _} {β : Type _} [BEq κ] [Hashable κ] [Shown κ] [Shown β] : Shown (Std.HashMap κ β) := ⟨fun m => inOrder (m.toList.map shown)⟩
instance {κ : Type _} [BEq κ] [Hashable κ] [Shown κ] : Shown (Std.HashSet κ) := ⟨fun m => inOrder (m.toList.map shown)⟩
instance {κ : Type _} {β : Type _} [BEq κ] [Hashable κ] [Shown κ] [Shown β] : Shown (PersistentHashMap κ β) := ⟨fun m => inOrder (m.toList.map shown)⟩
instance {κ : Type _} [BEq κ] [Hashable κ] [Shown κ] : Shown (PersistentHashSet κ) := ⟨fun m => inOrder (m.toList.map shown)⟩
instance {κ : Type _} {β : Type _} [BEq κ] [Hashable κ] [Shown κ] [Shown β] : Shown (SMap κ β) := ⟨fun m => inOrder (m.toList.map shown)⟩
instance {κ : Type _} {β : Type _} {cmp : κ → κ → Ordering} [Shown κ] [Shown β] : Shown (Std.TreeMap κ β cmp) := ⟨fun m => inOrder (m.toList.map shown)⟩
instance {κ : Type _} {cmp : κ → κ → Ordering} [Shown κ] : Shown (Std.TreeSet κ cmp) := ⟨fun m => inOrder (m.toList.map shown)⟩
instance {α : Type _} [Shown α] : Shown (Lean.Data.Trie α) := ⟨fun t => inOrder (t.values.toList.map shown)⟩
instance : Shown Parser.ParserCategory := ⟨fun c => inOrder (c.kinds.toList.map (shown ·.1))⟩
instance {α β σ : Type} : Shown (PersistentEnvExtension α β σ) := ⟨fun e => shown e.name⟩
instance : Shown AttributeImpl := ⟨fun a => s!"{a.name} ({a.ref}) {shown a.descr}"⟩
instance : Shown OptionDecl := ⟨fun d => s!"{d.name} := {d.defValue}: {shown d.descr}"⟩
instance : Shown Command.Linter := ⟨fun l => shown l.name⟩
instance : Shown InternalExceptionId := ⟨fun i => shown i.idx⟩
instance {γ : Type} : Shown (KeyedDeclsAttribute.AttributeEntry γ) := ⟨fun e => shown e.declName⟩

/-- The text of what `c`, a constant, holds. -/
def tableOf (c : Name) (get : TSyntax `term → TermElabM (TSyntax `term)) : TermElabM String := do
  let r ← get (← Term.exprToSyntax (mkConst c))
  let stx ← `((do let v ← $r:term; return Shown.shown v : IO String))
  let io ← unsafe Term.evalTerm (IO String) (mkApp (mkConst ``IO) (mkConst ``String)) stx .unsafe
  io

run_cmd liftTermElabM do
  let mut lines := #[]
  let mut unread := #[]
  for (c, info) in (← getEnv).constants.map₁.toList do
    unless (`Lean).isPrefixOf (privateToUserName c) || c.getRoot == `_private do continue
    if info.levelParams.length > 0 then continue
    let get ← match info.type with
      | .app (.app (.const ``ST.Ref _) _) _ => pure fun (r : TSyntax `term) => `(ST.Ref.get $r)
      | .app (.const ``IO.Ref _) _ => pure fun r => `(ST.Ref.get $r)
      | .const ``InternalExceptionId _ => pure fun r => `(pure $r)
      | .app (.const ``KeyedDeclsAttribute _) _ => pure fun r => `(ST.Ref.get (KeyedDeclsAttribute.tableRef $r))
      | _ => continue
    try lines := lines.push s!"{c}: {← tableOf c get}"
    catch e => unread := unread.push s!"{c}: {← e.toMessageData.toString}"
  IO.FS.writeFile ((← IO.getEnv "TABLES").getD "tables.txt") ("\n".intercalate (lines.qsort (· < ·)).toList)
  logInfo m!"{lines.size} tables, {unread.size} not read: {unread}"
