import Lean
/-! `Lean.Elab.Command.elabParamInfoUpdates`, `Lean.Elab.Structural.Positions.groupAndSort` and
`Positions.mapMwith` called through their generic symbols: the wrappers below are not
specialized, so their instances reach the calls as runtime values. -/
open Lean Elab Term Meta

@[nospecialize, noinline]
def callEpiu (m : Type → Type) [Monad m] [MonadError m] [MonadLCtx m] [MonadLiftT TermElabM m]
    (ps : Array Expr) (stxs : Array Syntax) (mp : FVarId → m Bool) :
    m (Array Syntax × ExprMap (Syntax × BinderInfo)) :=
  Lean.Elab.Command.elabParamInfoUpdates ps stxs mp

@[nospecialize, noinline]
def callGroupAndSort {α β : Type} [Inhabited α] [DecidableEq β] (f : α → β) (xs : Array α)
    (ys : Array β) : Structural.Positions :=
  Structural.Positions.groupAndSort f xs ys

@[nospecialize, noinline]
def callMapMwith {α β γ : Type} {m : Type → Type} [Monad m] [Inhabited β] (f : α → Array β → m γ)
    (pos : Structural.Positions) (ys : Array α) (xs : Array β) : m (Array γ) :=
  pos.mapMwith f ys xs

def runGeneric (stxs : Array Syntax) (params : Bool) : TermElabM Unit := do
  withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
    let ps := if params then #[x, y] else #[x]
    try
      let r ← callEpiu TermElabM ps stxs (fun _ => pure true)
      let kinds : Array (String × String) ← r.2.toArray.mapM fun (e, (_, bi)) => do
        return (toString (← e.fvarId!.getUserName), toString (repr bi))
      let kinds := kinds.qsort (fun a b => a.1 < b.1)
      logInfo m!"rest {r.1.size}, overrides {kinds.toList}"
    catch ex => logInfo m!"error: {ex.toMessageData}"

#eval show TermElabM Unit from do
  let b1 ← `(Lean.Parser.Term.bracketedBinderF| {$(mkIdent `x)})
  let b2 ← `(Lean.Parser.Term.bracketedBinderF| [$(mkIdent `y)])
  let b3 ← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent `z) : Nat))
  let b4 ← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent `w)))
  runGeneric #[b1.raw, b2.raw, b3.raw] true
  runGeneric #[b1.raw, b2.raw] false
  runGeneric #[b3.raw, b1.raw] true
  runGeneric #[] true
  runGeneric #[b1.raw, b4.raw, b2.raw] true

#eval show MetaM Unit from do
  let pos := callGroupAndSort (· % 3) #[0, 1, 2, 3, 4, 5, 7] #[1, 0, 2]
  logInfo m!"{pos}"
  let r ← callMapMwith (m := MetaM) (fun (s : String) (ns : Array Nat) => pure s!"{s}:{ns}") pos
    #["a", "b", "c"] #[10, 11, 12, 13, 14, 15, 17]
  logInfo m!"{r}"
