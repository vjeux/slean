import Lean
open Lean Elab Command Term Tactic

/-!
spec 023 FR8: a command's info trees live to the end of the file, as Lean's do, also in a run that has no editor and writes no
`.ilean`. A package may put a value of its own into one, and Lean tells whoever waits for a token or a promise that nobody holds
any more: Veil's `#gen_spec` ends its servers then. Such a run freed the trees of each command once it was done.
-/

/-- Says that `who` was let go, which nobody ought to hear in this file. -/
def said (who : String) : BaseIO Unit := do
  let _ ← (IO.println s!"{who}: let go").toBaseIO

structure Token where
  token : IO.CancelToken
  deriving TypeName

structure Promised where
  promise : IO.Promise Unit
  deriving TypeName

def token (who : String) : BaseIO Info := do
  let t ← IO.CancelToken.new
  t.onSet (said who)
  return .ofCustomInfo { stx := .missing, value := .mk (Token.mk t) }

def promised (who : String) : BaseIO (IO.Promise Unit) := do
  let p ← IO.Promise.new
  BaseIO.chainTask p.result? fun
    | none => said who
    | some _ => pure ()
  return p

def promise (who : String) : BaseIO Info := do
  return .ofCustomInfo { stx := .missing, value := .mk (Promised.mk (← promised who)) }

unsafe def isThereUnsafe (p : IO.Promise Unit) (n : Nat) : Bool := (ptrAddrUnsafe p).toNat != n
@[implemented_by isThereUnsafe] opaque isThere (p : IO.Promise Unit) (n : Nat) : Bool

/-- Its properties, a function, hold the promise. -/
def widget (who : String) : BaseIO Info := do
  let p ← promised who
  return .ofUserWidgetInfo { id := `w, javascriptHash := 0, props := fun s => (toJson (isThere p s.nextRef.toNat), s), stx := .missing }

elab "at_top " s:str : command => do
  let i ← token s.getString
  modifyInfoState fun st => { st with trees := st.trees.push (.node i {}) }
elab "leaf " s:str : command => do pushInfoLeaf (← promise s.getString)
elab "with_widget " s:str : command => do pushInfoLeaf (← widget s.getString)
elab "within " s:str : command => do
  pushInfoTree (.context (.parentDeclCtx `f) (.node (← promise s.getString) {}))
elab "held% " s:str : term => do
  pushInfoLeaf (← token s.getString)
  return mkConst ``True.intro
elab "holds " s:str : tactic => do pushInfoLeaf (← promise s.getString)
/-- What came before has had time to be freed. -/
elab "later " n:num : command => do
  IO.sleep 100
  logInfo m!"{n.getNat}"

at_top "a token"
later 1
leaf "a promise"
later 2
with_widget "a widget"
later 3
within "in a context"
later 4
theorem inATerm : True := held% "in a term"
later 5
theorem inATactic (p q : Prop) (a : p) (b : q) : q ∧ p := by
  constructor
  · holds "in a tactic"; exact b
  · exact a
later 6
#guard_msgs in at_top "behind `#guard_msgs`"
set_option pp.all true in leaf "behind `set_option`"
later 7
example : 1 + 1 = 2 := by
  holds "in an example"
  rfl
later 8

/-! A frontend that a command runs itself gives its trees to the command. -/

def treesOf (src : String) : IO Nat := do
  let env ← importModules #[{ module := `Init }] {}
  let s ← IO.processCommands (Parser.mkInputContext src "<in>") {} { Command.mkState env {} {} with infoState.enabled := true }
  return s.commandState.infoState.trees.size
elab "nested " : command => do logInfo m!"{← treesOf "def x := 1\ntheorem t : x = 1 := by rfl\n#check t\n"}"
nested
run_cmd logInfo m!"{← treesOf "def y := 2\n"}"
#eval treesOf "def y := 2\n"
