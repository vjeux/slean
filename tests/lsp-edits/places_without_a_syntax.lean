-- lsp-edits: module Holds
-- spec 043 FR30, FR28: programs that get a place without a syntax: out of a term's metadata, an info tree's node, a
-- widget, what a parser notes, an option of the scope. Below an edit they answer as in a file opened anew.
import Lean
open Lean Elab Command Meta Term Parser

initialize said : EnvExtension (Array String) ← registerEnvExtension (pure #[])
def say (s : String) : CommandElabM Unit := modifyEnv (said.modifyState · (·.push s))
elab "asks" : command => do logInfo m!"{said.getState (← getEnv)}"

/-! What Lean's elaborator notes in a term: where a recursive call stands. -/

/-- The numbers in `d`. -/
def numbers (d : MData) : Array Nat := Id.run do
  let mut all := #[]
  for (_, v) in d.entries do if let DataValue.ofNat n := v then all := all.push n
  return all
elab "noted% " t:term : term <= ty => do
  let e ← elabTerm t ty
  let all := match e with | .mdata d _ => numbers d | _ => #[]
  modifyEnv (said.modifyState · (·.push s!"{all}"))
  return e
elab "shown% " t:term : term <= ty => do
  let e ← elabTerm t ty
  let shown := match e with | .mdata .. => toString e.getAppFn | _ => "no note"
  modifyEnv (said.modifyState · (·.push shown))
  return e
partial def notes (e : Expr) (ps : Array Nat := #[]) : Array Nat := match e with
  | .mdata d b => notes b (ps ++ numbers d)
  | .app f a => notes a (notes f ps)
  | .lam _ t b _ | .forallE _ t b _ => notes b (notes t ps)
  | .letE _ t v b _ => notes b (notes v (notes t ps))
  | .proj _ _ b => notes b ps
  | _ => ps
elab "notes_in " n:ident : command => do
  let some v := ((← getEnv).find? n.getId).bind (·.value? (allowOpaque := true)) | throwError "none"
  say s!"{notes v}"

/-! What a node of an info tree has with it, and a widget, once the tree and the messages are gone. -/

def dropAll : CommandElabM Unit := modify fun s =>
  { s with messages := {}, infoState := { s.infoState with trees := {}, assignment := {}, lazyAssignment := {} } }
def customs (t : InfoTree) : List CustomInfo :=
  t.foldInfo (init := []) fun _ i all => match i with | .ofCustomInfo c => c :: all | _ => all
def widgets : MessageData → List Widget.WidgetInstance
  | .ofWidget w d => w :: widgets d
  | .withContext _ m | .withNamingContext _ m | .nest _ m | .group m | .tagged _ m => widgets m
  | .compose a b => widgets a ++ widgets b
  | _ => []
elab "hint_of " c:command : command => do
  elabCommand c
  let hints := (← getInfoTrees).toList.flatMap customs |>.filterMap InlayHint.ofCustomInfo?
  dropAll
  say s!"{hints.map (·.position.byteIdx)}"
elab "suggestion_of " c:command : command => do
  elabCommand c
  let all := (← getInfoTrees).toList.flatMap customs |>.filterMap (·.value.get? Tactic.TryThis.TryThisInfo)
  dropAll
  say s!"{all.map (·.edit.range.start.line)}"
elab "widget_of " c:command : command => do
  elabCommand c
  let all := (← get).messages.toList.flatMap (widgets ·.data)
  dropAll
  say s!"{all.map fun w => (w.props.run {}).1.compress}"

/-! What a parser notes: where it was, and its last token. -/

def number (n : Nat) (s : ParserState) : ParserState := s.pushSyntax (Syntax.mkNumLit (toString n))
def savedQ : Parser := { fn := fun c s => number ((c.savedPos?.map (·.byteIdx)).getD 0) s }
@[combinator_parenthesizer savedQ] def savedQ.parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter savedQ] def savedQ.formatter := PrettyPrinter.Formatter.visitAtom .anonymous
syntax (name := savedPlace) "saved_place " withPosition(savedQ) : command
@[command_elab savedPlace] def elabSavedPlace : CommandElab := fun s => say s!"{s[1].isNatLit?}"
def tokenQ : Parser := { fn := fun _ s => number s.cache.tokenCache.startPos.byteIdx s }
@[combinator_parenthesizer tokenQ] def tokenQ.parenthesizer := PrettyPrinter.Parenthesizer.visitToken
@[combinator_formatter tokenQ] def tokenQ.formatter := PrettyPrinter.Formatter.visitAtom .anonymous
syntax (name := tokenPlace) "token_place " ident tokenQ : command
@[command_elab tokenPlace] def elabTokenPlace : CommandElab := fun s => say s!"{s[2].isNatLit?}"

/-! What a command leaves in an option: for the ones below, and for what's worked out of its constant. -/

def with_ (o : Options) (s : Syntax) : Options := o.set `place (DataValue.ofSyntax s)
def placeIn (o : Options) : Nat := match o.find? `place with
  | some (.ofSyntax s) => (s.getPos?.map (·.byteIdx)).getD 0
  | _ => 0
def addNat (name : Name) (n : Nat) : CoreM Unit := addDecl <| .defnDecl
  { name, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit n, hints := .opaque, safety := .safe }
elab "leaves_an_option " a:ident : command => modifyScope fun s => { s with opts := with_ s.opts a }
elab "asks_the_option" : command => do say s!"{placeIn (← getOptions)}"
elab "declares_with_option " a:ident : command =>
  withScope (fun s => { s with opts := with_ s.opts a }) do liftCoreM do
    addNat `declared 1
    enableRealizationsForConst `declared
elab "asks_what_is_worked_out" : command => do
  liftTermElabM <| realizeConst `declared `declared.place do
    addNat `declared.place (placeIn (← getOptions))
  let some c := (← getEnv).find? `declared.place | throwError "none"
  say s!"{c.value!}"
-- lsp-edits: first version
import Holds

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem below : 1 + 1 = 2 := rfl

def ups (n m : Nat) : Nat := match n with | 0 => m | n + 1 => noted% ups n (m + 1)
asks

def halves (n : Nat) : Nat := if h : n = 0 then 0 else 1 + halves (n / 2)
termination_by n
theorem ofNone : halves 0 = 0 := by unfold halves; simp
notes_in halves.eq_def
asks

hint_of theorem hinted (x : α) : x = x := rfl
asks

suggestion_of example (a b : Nat) (h : a = b) : b = a := by simp? [h]
asks

widget_of example (a b : Nat) (h : a = b) : b = a := by simp? [h]
asks

saved_place
asks

token_place abc
asks

leaves_an_option abc
asks_the_option
asks

declares_with_option abc
asks_what_is_worked_out
asks

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Holds

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp (id hq)

theorem below : 1 + 1 = 2 := rfl

def ups (n m : Nat) : Nat := match n with | 0 => m | n + 1 => noted% ups n (m + 1)
asks

def halves (n : Nat) : Nat := if h : n = 0 then 0 else 1 + halves (n / 2)
termination_by n
theorem ofNone : halves 0 = 0 := by unfold halves; simp
notes_in halves.eq_def
asks

hint_of theorem hinted (x : α) : x = x := rfl
asks

suggestion_of example (a b : Nat) (h : a = b) : b = a := by simp? [h]
asks

widget_of example (a b : Nat) (h : a = b) : b = a := by simp? [h]
asks

saved_place
asks

token_place abc
asks

leaves_an_option abc
asks_the_option
asks

declares_with_option abc
asks_what_is_worked_out
asks

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Holds

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq

theorem below : 1 + 1 = 2 := rfl

def ups (n m : Nat) : Nat := match n with | 0 => m | n + 1 => noted% ups n (m + 1)
asks

def halves (n : Nat) : Nat := if h : n = 0 then 0 else 1 + halves (n / 2)
termination_by n
theorem ofNone : halves 0 = 0 := by unfold halves; simp
notes_in halves.eq_def
asks

hint_of theorem hinted (x : α) : x = x := rfl
asks

suggestion_of example (a b : Nat) (h : a = b) : b = a := by simp? [h]
asks

widget_of example (a b : Nat) (h : a = b) : b = a := by simp? [h]
asks

saved_place
asks

token_place abc
asks

leaves_an_option abc
asks_the_option
asks

declares_with_option abc
asks_what_is_worked_out
asks

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Holds

-- one more line
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp hq

theorem below : 1 + 1 = 2 := rfl

def ups (n m : Nat) : Nat := match n with | 0 => m | n + 1 => noted% ups n (m + 1)
asks

def halves (n : Nat) : Nat := if h : n = 0 then 0 else 1 + halves (n / 2)
termination_by n
theorem ofNone : halves 0 = 0 := by unfold halves; simp
notes_in halves.eq_def
asks

hint_of theorem hinted (x : α) : x = x := rfl
asks

suggestion_of example (a b : Nat) (h : a = b) : b = a := by simp? [h]
asks

widget_of example (a b : Nat) (h : a = b) : b = a := by simp? [h]
asks

saved_place
asks

token_place abc
asks

leaves_an_option abc
asks_the_option
asks

declares_with_option abc
asks_what_is_worked_out
asks

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Holds

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem below : 1 + 1 = 2 := rfl

def ups (n m : Nat) : Nat := match n with | 0 => m | n + 1 => noted% ups n (m + 1)
asks

def halves (n : Nat) : Nat := if h : n = 0 then 0 else 1 + halves (n / 2)
termination_by n
theorem ofNone : halves 0 = 0 := by unfold halves; simp
notes_in halves.eq_def
asks

hint_of theorem hinted (x : α) : x = x := rfl
asks

suggestion_of example (a b : Nat) (h : a = b) : b = a := by simp? [h]
asks

widget_of example (a b : Nat) (h : a = b) : b = a := by simp? [h]
asks

saved_place
asks

token_place abc
asks

leaves_an_option abc
asks_the_option
asks

declares_with_option abc
asks_what_is_worked_out
asks

theorem last (n : Nat) : n + 0 = n := rfl
