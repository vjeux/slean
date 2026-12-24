import Lean
/-!
spec 023 FR119: a message that a port makes has the pieces that Lean's has, the empty ones too: who takes a message apart sees them.
The plural in the messages about parameters, an invalid projection, free variables in an `#eval` and a term's arguments; an instance
that can't be found; and what the borrow inference and structural recursion trace.
-/
open Lean Elab Command

set_option linter.unusedVariables false

/-- The pieces of a message. -/
partial def shape : MessageData → String
  | .compose a b => s!"[{shape a} {shape b}]"
  | .ofFormatWithInfos f => (repr (toString f.fmt)).pretty
  | .tagged n a => s!"(tagged {n} {shape a})"
  | .nest n a => s!"(nest {n} {shape a})"
  | .group a => s!"(group {shape a})"
  | .withContext _ a | .withNamingContext _ a => shape a
  | .trace d a kids => s!"(trace {d.cls} {shape a} {kids.toList.map shape})"
  | .ofLazy .. => "lazy"
  | _ => "other"

unsafe def evalUnsafe (type value : Expr) : MetaM (List Name → MessageData) := Meta.evalExpr (List Name → MessageData) type value
@[implemented_by evalUnsafe] opaque eval (type value : Expr) : MetaM (List Name → MessageData)

run_meta do
  let f := mkConst (mkPrivateNameCore `Lean.Elab.MutualDef `Lean.Elab.Term.getPendingMVarErrorMessage.interpretedAsParameters)
  let f ← eval (← Meta.inferType f) f
  for ids in [[], [`a], [`a, `b], [`a, `b, `c], [`a, `b.c, `d, `e]] do
    IO.println s!"{ids}: {shape (f ids)}"

/-- The pieces of what a command says and traces. -/
elab "pieces" "of" cmd:command : command => do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  elabCommand cmd
  let s ← get
  modify fun s => { s with messages := before, traceState.traces := {} }
  for m in s.messages.toList do IO.println (shape m.data)
  for t in s.traceState.traces do IO.println (shape t.msg)

structure S0 where
structure S1 where
  x : Nat
structure S2 where
  x : Nat
  y : Nat

pieces of example (a : S0) := a.1
pieces of example (a : S1) := a.2
pieces of example (a : S2) := a.3
pieces of example (a : Nat × Nat × Nat) := a.4
pieces of example a : Nat := 1
pieces of example a b := 1
pieces of def two three : Nat := 2
pieces of theorem two : 2 = _ := rfl
section
variable (n m : Nat)
pieces of #eval n
pieces of #eval n + m
end

run_cmd liftTermElabM do
  let x ← `(term| x)
  for n in [0, 1, 2] do
    for args in [#[], #[x], #[x, x, x]] do
      try ConfigEval.EvalTerm.checkExpectedNumberOfArguments `Nat.succ n args
      catch ex => if let .error _ msg := ex then IO.println (shape msg)

class C (n : Nat) where
pieces of instance (n m : Nat) : C 0 := ⟨⟩
pieces of instance (n m k : Nat) [C k] (l : List Nat) : C m := ⟨⟩
pieces of instance (n : Nat) : C 0 := ⟨⟩

set_option Elab.async false
set_option trace.Compiler.inferBorrow true
pieces of def swap (a : Array Nat) (i : Nat) : Array Nat := if h : i < a.size then a.set i (a[i] + 1) else a.push i
set_option trace.Compiler.inferBorrow false

set_option trace.Elab.definition.structural true
inductive Even : Nat → Prop where
  | zero : Even 0
  | step (n : Nat) : Even n → Even (n + 2)
pieces of theorem double : (n m : Nat) → Even n → Even m → Even (n + m)
  | _, _, h, .zero => h
  | _, _, h, .step m h' => .step _ (double _ m h h')
pieces of def twice (k : Nat) : Nat → Nat
  | 0 => k
  | n + 1 => twice k n + 1
pieces of def round (n : Nat) (l : List Nat) : Nat := round n l
termination_by structural n
