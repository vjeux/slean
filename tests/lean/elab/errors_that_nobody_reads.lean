import Lean
/-!
spec 023 FR135: a term that waits for its type is tried again with its error dropped (`resumePostponed` with `postponeOnError`),
and nobody needs that error's hint. Wherever somebody may read an error, it's official Lean's: its text, how it's made up, and the
suggestions in the info tree. Here somebody reads it below such a try: an elaborator that catches it, a tactic, another try; and
what a try leaves behind (names, traces, info trees) is official Lean's, too.
-/
open Lean Meta Elab Term

inductive Stmt where
  | one (n : Nat)
  | block (l : List Stmt)

/-! A name of this file's alone, one that stands twice, one that's private, and one that official Lean has, too. -/
def Stmt.onlyHere (_ : Stmt) : Nat := 1
def Nat.twiceHere (n : Nat) : Nat := n
def Stmt.twiceHere (_ : Stmt) : Nat := 2
private def Stmt.hiddenHere (_ : Stmt) : Nat := 3
def Stmt.isLetDecl (_ : Stmt) : Nat := 4

/-- The constructors of a message: what a program finds that takes it apart. -/
partial def shape : MessageData → String
  | .ofFormatWithInfos _ => "text"
  | .ofWidget _ m => s!"widget({shape m})"
  | .withContext _ m => s!"context({shape m})"
  | .withNamingContext _ m => s!"naming({shape m})"
  | .nest n m => s!"nest {n}({shape m})"
  | .group m => s!"group({shape m})"
  | .compose a b => s!"{shape a} {shape b}"
  | .tagged t m => s!"{t}({shape m})"
  | .trace _ m ms => s!"trace({shape m} {ms.map shape})"
  | .ofLazy .. => "lazy"
  | _ => "another"

def shown (ex : Exception) : MessageData :=
  let m := ex.toMessageData
  m!"caught, {m.kind}, {m.hasTag (· == `hint)}, {m.hasSyntheticSorry}: {shape m}\n{m}"

/-- Elaborates a term without a type, catches the error and shows it. -/
syntax (name := lookStx) "look " term:max : term
@[term_elab lookStx] def elabLook : TermElab := fun stx ty? => do
  tryPostponeIfNoneOrMVar ty?
  try
    discard <| elabTerm stx[1] none
    logInfo "no error"
  catch ex => logInfo (shown ex)
  elabTerm (← `(Stmt.one 0)) none

/-- The same with everything that waits in it settled: tries within a try. -/
syntax (name := settleStx) "settle " term:max : term
@[term_elab settleStx] def elabSettle : TermElab := fun stx ty? => do
  tryPostponeIfNoneOrMVar ty?
  try
    let e ← withReader (fun c => { c with mayPostpone := true }) <| withSynthesize <| elabTerm stx[1] none
    logInfo m!"{← instantiateMVars e}"
  catch ex => logInfo (shown ex)
  elabTerm (← `(Stmt.one 0)) none

/-- A tactic that does what `look` does. -/
elab "look_here " t:term:max : tactic => Tactic.withMainContext do
  try
    discard <| Tactic.elabTerm t none
    logInfo "no error"
  catch ex => logInfo (shown ex)

/-- Runs tactics now, and not when all else is done as `by` does. -/
syntax (name := nowStx) "now " "{" tacticSeq "}" : term
@[term_elab nowStx] def elabNow : TermElab := fun stx ty? => do
  tryPostponeIfNoneOrMVar ty?
  let goal ← mkFreshExprSyntheticOpaqueMVar (mkConst ``Stmt)
  let left ← Tactic.run goal.mvarId! (Tactic.evalTactic stx[2])
  unless left.isEmpty do throwError "goals are left"
  instantiateMVars goal

/-- What a command leaves in its info trees for the editor's "Change to …": the title, and the edit with its place. -/
elab "#suggestions " "in" c:command : command => do
  Command.elabCommand c
  let found := (← getInfoTrees).foldl (init := #[]) fun acc t => t.foldInfo (init := acc) fun _ i acc =>
    match i with
    | .ofCustomInfo { value, .. } =>
      match value.get? Tactic.TryThis.TryThisInfo with
      | some s => acc.push s!"{s.codeActionTitle} {(toJson s.edit).compress}"
      | none => acc
    | _ => acc
  logInfo m!"{found.size} suggestions\n{"\n".intercalate found.toList}"

/-! Shown at once. -/

#suggestions in
example := .one 1
#suggestions in
example := .isLetDecl
example := fun x => x.onlyHere
example := fun x => x.twiceHere
example := fun x => x.hiddenHere
example := fun x => x.isLetDecl
example := fun x => x.nothingOfTheKind
example := .nothingOfTheKind
example := fun x => x.1
example := fun x => x |>.onlyHere
example := fun x => @x.onlyHere
example := fun x => (id x).onlyHere.succ

/-! Thrown again and again, and at last right. -/

#suggestions in
example : List Stmt := [.one 1] ++ [.one 2] ++ [.one 3, .block [.one 4]]
example : List Nat := ([Stmt.one 1].map fun s => s.onlyHere) ++ [Stmt.onlyHere (.one 2)]
example : List (Stmt → Nat) := [fun s => s.onlyHere] ++ [fun s => s |>.onlyHere] ++ [fun s => @s.onlyHere] ++ [Stmt.twiceHere]

/-! Thrown again and again, and at last shown. -/

#suggestions in
example := [.isLetDecl] ++ [.twiceHere, .onlyHere]
example := [.one 1] ++ [.one 2]
example := [fun x => x.onlyHere] ++ [fun x => x.twiceHere]

/-! Below a try: an elaborator that catches the error, with another try in it, and a tactic. -/

#suggestions in
example : List Stmt := [look (.twiceHere)] ++ [look (fun x => x.onlyHere)]
example : List Stmt := [look [.one 1]] ++ [look (fun x => x.twiceHere)]
#suggestions in
example : List Stmt := [settle [.twiceHere]] ++ [settle [fun x => x.onlyHere]]
example : List Stmt := [settle ([.one 1] ++ [.one 2])] ++ [settle (look (.one 3))]
example : List Stmt := [settle [look [.one 1], .one 2]]
#suggestions in
example : List Stmt := [now { look_here (.twiceHere); exact .one 2 }] ++ [now { look_here (fun x => x.onlyHere); exact .one 2 }]
example : List Stmt := [now { first | exact (fun x => x.onlyHere) 1 | (look_here [.one 1]; exact .one 2) }]
example : List Stmt := [now { (try exact [.one 1]); exact .one 2 }] ++ [now { first | exact fun x => x.onlyHere | exact .one 2 }]
example : List Stmt := [now { exact [.one 1] ++ [.one 2] }] ++ [now { exact (fun x => x.onlyHere) }]

/-! The names that are there when the error is thrown, and not when it's read. -/

run_elab
  let read (t : Term) : TermElabM Exception := do
    try
      discard <| withoutPostponing <| withoutErrToSorry <| elabTerm t none
      throwError "no error"
    catch ex => pure ex
  let (a, b) := (← read (← `(.addedLater)), ← read (← `(fun x => x.addedLater)))
  for n in [`Stmt.addedLater, `Nat.addedLater] do
    let (type, value) := (Lean.mkConst ``Nat, mkNatLit 1)
    addDecl <| .defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  logInfo m!"{shown a}\n{shown b}"
  logInfo m!"{shown (← read (← `(.addedLater)))}\n{shown (← read (← `(fun x => x.addedLater)))}"

/-! What the tries leave behind: names, macro scopes and traces. -/

run_elab
  let e ← elabTermAndSynthesize (← `(([.one 1] ++ [.one 2] ++ [.one 3] : List Stmt))) none
  logInfo m!"{e} {← mkFreshId} {(← getThe Core.State).nextMacroScope}"
  let e ← elabTermAndSynthesize (← `([fun (s : Stmt) => s.onlyHere] ++ [fun s => s.onlyHere])) none
  logInfo m!"{e} {← mkFreshId} {(← getThe Core.State).nextMacroScope}"

set_option trace.Elab.step true in
set_option trace.Elab.postpone true in
set_option trace.Elab.resume true in
example : List Stmt := [.one 1] ++ [.one 2]

/-! The info trees, with the suggestions of the errors that are shown. -/

#info_trees in
example : List Stmt := [.one 1] ++ [.one 2]
#info_trees in
example := [.one 1] ++ [.twiceHere]
#info_trees in
example : List Stmt := [look (.one 1)] ++ [settle [.twiceHere]]
#info_trees in
example : List Stmt := [now { look_here (.one 1); exact .one 2 }] ++ [.one 1]

/-! In one of several readings of a term. -/

syntax (name := blockOf) "‖" term "‖" : term
syntax (name := lengthOf) "‖" term "‖" : term
@[macro blockOf] def expandBlockOf : Macro := fun stx => `(Stmt.block [$(⟨stx[1]⟩), .one 1])
@[macro lengthOf] def expandLengthOf : Macro := fun stx => `(List.length [$(⟨stx[1]⟩), .one 2])

example : Stmt := ‖.one 2‖
example : List Nat := [‖.one 2‖] ++ [‖.one 3‖]
example := [‖.one 2‖] ++ [‖fun x => x.onlyHere‖]
example : List Stmt := [look ‖.one 2‖] ++ [look ‖fun x => x.onlyHere‖]

namespace One
def f (_ : Stmt) : Nat := 1
end One
namespace Two
def f (_ : List Stmt) : Nat := 2
end Two
open One Two in
example := (f (.one 1), f [.one 1], fun x => f x.onlyHere, f .twiceHere)
open One Two in
example : List Nat := [f (.one 1)] ++ [f [.one 1]] ++ [f .twiceHere]

/-! A dotted name's hint prints its names where the error is thrown. A trace of that stays when the error is dropped, and a package
can have a program of its own for it, which does what it likes. (The hint of a field isn't printed there.) -/

set_option trace.PrettyPrinter.parenthesize.input true in
example : List Stmt := [.one 1] ++ [.one 2]
set_option trace.PrettyPrinter.format.input true in
example : List Stmt := [.one 1] ++ [.one 2]
set_option trace.PrettyPrinter true in
example : List Stmt := [.one 1] ++ [now { look_here (.one 1); exact .one 2 }]
set_option trace.PrettyPrinter true in
example := [fun (s : Stmt) => s.onlyHere] ++ [fun s => s.onlyHere]

/-- What a package's own program does with a printed name: it takes a new name, and leaves a trace without being asked for one. -/
def says (what : String) (printed : Syntax) : CoreM Unit := do addTrace what.toName m!"{printed.getId} {← mkFreshId}"

@[formatter ident] def ownFormatter : PrettyPrinter.Formatter := do
  says "formatter" (← Syntax.MonadTraverser.getCur)
  PrettyPrinter.Formatter.identNoAntiquot.formatter
example : List Stmt := [.one 1] ++ [.one 2]
example := [fun (s : Stmt) => s.onlyHere] ++ [fun s => s.onlyHere]
attribute [-formatter] ownFormatter
example : List Stmt := [.one 1] ++ [.one 2]

@[parenthesizer ident] def ownParenthesizer : PrettyPrinter.Parenthesizer := do
  says "parenthesizer" (← Syntax.MonadTraverser.getCur)
  PrettyPrinter.Parenthesizer.visitToken
example : List Stmt := [.one 1] ++ [.one 2]
attribute [-parenthesizer] ownParenthesizer
example : List Stmt := [.one 1] ++ [.one 2]

declare_syntax_cat ident
@[category_parenthesizer ident] def ownOfCategory : PrettyPrinter.CategoryParenthesizer := fun prec => do
  says "category" (← Syntax.MonadTraverser.getCur)
  PrettyPrinter.Parenthesizer.parenthesizeCategoryCore `ident prec
example : List Stmt := [.one 1] ++ [.one 2]
attribute [-category_parenthesizer] ownOfCategory
example : List Stmt := [.one 1] ++ [.one 2]
run_elab logInfo m!"{← mkFreshId}"
