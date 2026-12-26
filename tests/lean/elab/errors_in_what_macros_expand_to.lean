import Lean

/-!
spec 023 FR128: with `pp.macroStack` an error says which macros led to it, wherever Lean's text throws it as a term, a tactic or a command is
elaborated, `TermElabM`'s own functions among them.
-/

set_option pp.macroStack true
set_option trace.Elab.Deriving.inhabited true

macro "dec%" : term => `(by decide)
macro "nat%" : term => `(by native_decide)
macro "dec " : tactic => `(tactic| decide)

-- free variables, and metavariables, in what `decide` is to decide
example (x : Nat) : x = 1 := dec%
example (x : Nat) : x = 1 := nat%
example (x : Nat) : x = 1 := by dec
example : ∃ x : Nat, x > 3 := by refine ⟨?_, dec%⟩; exact 4
example : ∃ x : Nat, x > 3 := by refine ⟨?_, nat%⟩; exact 4
-- without a macro
example (x : Nat) : x = 1 := by decide
-- what it finds to be wrong, or can't find out
example : 1 = 2 := dec%
example (p : Prop) : p := dec%

-- a term whose type nobody knows
macro "search%" : term => `(exact?%)
macro "cast%" t:term : term => `(mod_cast $t)
#check search%
#check cast% 1
#check (cast% 1 : Int)
example : 1 = 2 := search%

-- `deriving instance` for what is no definition
inductive T | a
macro "derive " x:ident : command => `(deriving instance Inhabited for $x:ident, Tdef)
def Tdef := T
derive T
derive nothing
inductive U (α : Type) | mk (x : α) (h : x = x)
macro "derives" : command => `(deriving instance Inhabited for U)
derives
inductive V : Nat → Type | mk (n : Nat) (h : n = 2) : V (n + 1)
macro "derives'" : command => `(deriving instance Inhabited for V)
derives'

-- `grind_pattern`: an attribute, and a theorem, that isn't there
theorem about (x : Nat) : x = x := rfl
macro "pattern " a:ident t:ident : command => `(grind_pattern [$a] $t => x)
pattern grind about
pattern nothing about
pattern grind nothing
