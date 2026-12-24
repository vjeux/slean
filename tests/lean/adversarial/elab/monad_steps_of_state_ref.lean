/-! spec 002 FR36, #51: `StateRefT'.run'` and `run` held by an instance, so that the compiler runs their compiled code, in a monad that
writes down its steps: every `pure` and `bind` they ask for, in order. Then the values in a monad that keeps the laws. -/

/-- A monad that keeps no value, only what was asked of it. -/
def Steps (_ : Type) : Type := String
def Steps.text {α : Type} (x : Steps α) : String := x
def Steps.of {α : Type} (s : String) : Steps α := s
instance : Monad Steps where
  pure _ := .of "p"
  bind x _ := .of ("b(" ++ x.text ++ ")")
/-- A lifted `ST` action is a step of its own. -/
instance : MonadLiftT (ST Unit) Steps where
  monadLift _ := .of "st"

class Runner (m : Type → Type) where
  run' : StateRefT' Unit Nat m Nat → Nat → m Nat
  run : StateRefT' Unit Nat m Nat → Nat → m (Nat × Nat)
instance runner {m : Type → Type} [Monad m] [MonadLiftT (ST Unit) m] : Runner m := ⟨StateRefT'.run', StateRefT'.run⟩
@[noinline, nospecialize] def steps (r : Runner Steps) (x : StateRefT' Unit Nat Steps Nat) : String × String :=
  ((r.run' x 0).text, (r.run x 0).text)

#eval steps runner fun _ => .of "x"
#eval steps runner fun _ => .of "b(y)"
#eval steps runner fun _ => (pure 3 : Steps Nat)

/-- In `StateT` over `IO`, which keeps the laws: what they give back. -/
class RunnerIO (m : Type → Type) where
  run' : StateRefT' IO.RealWorld Nat m Nat → Nat → m Nat
  run : StateRefT' IO.RealWorld Nat m Nat → Nat → m (Nat × Nat)
instance runnerIO {m : Type → Type} [Monad m] [MonadLiftT (ST IO.RealWorld) m] : RunnerIO m := ⟨StateRefT'.run', StateRefT'.run⟩
abbrev N := StateT Nat IO
@[noinline, nospecialize] def values (r : RunnerIO N) (n : Nat) : IO ((Nat × Nat) × ((Nat × Nat) × Nat)) := do
  let x : StateRefT' IO.RealWorld Nat N Nat := fun ref => do
    let s ← (ref.get : IO Nat)
    ref.set (s + n)
    modify (· + 1)
    return s * 10
  let p ← (r.run' x 3).run 5
  let q ← (r.run x 3).run 5
  return (p, q)
#eval [0, 1, 7].mapM (values runnerIO)
