-- by-definition: stock Lean's answer isn't asked
/-!
A function by `partial_fixpoint` may never end. What its code gives if it ends says nothing of what it is: `search p n` gives `some` or goes
on, and is `none` by its definition where `p` holds nowhere. slean's compiler went by the code, so a program that asked only whether there
is a result said yes and never searched. One that never ends can't be run here. So these end, and each asks through `counted`, which counts.
-/

/-- `b`. The program says that it was asked. -/
@[noinline, never_extract] def counted (n : Nat) (b : Bool) : Bool := dbgTrace s!"  asked {n}" fun _ => b

def search (p : Nat → Bool) (n : Nat) : Option Nat :=
  if p n then some n else search p (n + 1)
partial_fixpoint

-- by two functions
mutual
def even (k n : Nat) : Option Nat := if counted n (n = k) then some n else odd k (n + 1)
partial_fixpoint
def odd (k n : Nat) : Option Nat := even k (n + 1)
partial_fixpoint
end

/-- In a monad above `Option`, with a parameter that changes before one that doesn't. -/
def steps (n k : Nat) : StateT Nat Option Nat := do
  modify (· + 1)
  if counted n (n = k) then return n else steps (n + 1) k
partial_fixpoint

/-- One that gives `none` wherever it ends, and one that gives a structure. -/
def never (n : Nat) : Option Nat := if counted n (n = 3) then none else never (n + 1)
partial_fixpoint
structure Found where
  number : Nat
  seen : Array Nat
def collect (n : Nat) (seen : Array Nat) : Except String Found :=
  if counted n (n = 4) then .ok ⟨n, seen⟩ else collect (n + 1) (seen.push n)
partial_fixpoint

/-- A copy is made of it for each predicate. -/
@[specialize] def first (p : Nat → Bool) (n : Nat) : Option Nat := if p n then some n else first p (n + 1)
partial_fixpoint

/-- One that's known to end: what it gives is known by its code, as before. -/
def last : Nat → Option Nat
  | 0 => if counted 0 true then some 7 else some 8
  | n + 1 => last n

/-! A macro's names, where the compiler puts what it adds before their macro scopes: a block, an argument that isn't needed, and one that
changes before one that doesn't. -/
macro "searches" : command => `(
  mutual
  def byTurns (k n : Nat) : Option Nat := if counted n (n = k) then some n else other k (n + 1)
  partial_fixpoint
  def other (k n : Nat) : Option Nat := byTurns k (n + 1)
  partial_fixpoint
  end
  def unneeded {α : Type} (a : α) (k n : Nat) : Option Nat := if counted n (n = k) then some n else unneeded a k (n + 1)
  partial_fixpoint
  def back (n k : Nat) : Option Nat := if counted n (n = k) then some n else back (n + 1) k
  partial_fixpoint
  def $(Lean.mkIdent `byAMacro) : IO Unit := do
    IO.eprintln s!"by a macro {(byTurns 4 2).isSome} {(unneeded "x" 5 4).isSome} {(back 4 5).isSome}")
searches

theorem search_eq : search (· == 2) 2 = some 2 := by rw [search]; rfl

def main : IO Unit := do
  IO.eprintln s!"search {(search (fun n => counted n (n = 5)) 3).isSome}"
  IO.eprintln s!"even {(even 4 0).isSome}, odd {(odd 5 2).isSome}"
  IO.eprintln s!"steps {((steps 3 5).run 0).isSome}"
  IO.eprintln s!"never {(never 1).isNone}"
  IO.eprintln s!"collect {(collect 2 #[]).toBool}"
  IO.eprintln s!"first {(first (fun n => counted n (n = 3)) 1).isSome}"
  IO.eprintln s!"last {(last 3).isSome}"
  byAMacro
#eval main
