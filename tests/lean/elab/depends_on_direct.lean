/-! Elaboration paths whose dependency checks and lint messages now run directly on the state
(slean-meta's `depends_on`, slean-core's `logLint`/`logLintIf`) instead of through `MetaM`'s
`Monad` dictionaries: auto-bound implicits checked against the explicit binders, inductive
constructor types with auto-bound parameters, `match` discriminants with dependent hypotheses and
indices, the deprecated `inductive ... :=` and `structure ... :=` syntax, and unused section
variables in theorems. -/

-- spec 001 FR1: slean's output is Lean v4.36.0's.

-- auto-bound implicits in constructor types
inductive Vec (α : Type u) : Nat → Type u
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

-- auto-bound implicits, each checked against the explicit binders (`addAutoBoundImplicits`)
def pick (v : Vec α (n + 2)) (i : Fin (n + 2)) (d : β) : α × β := (match v with | .cons a _ => a, d)

inductive Tree' : Type where
  | node (xs : List Tree') : Tree'

-- `match` with a dependent hypothesis and indices
def head' : Vec α (n + 1) → α
  | .cons a _ => a

def len (v : Vec α n) : Nat :=
  match n, v with
  | 0, .nil => 0
  | _ + 1, .cons _ w => len w + 1

theorem match_dep (n : Nat) (h : n = 3) (v : Vec Nat n) : True := by
  match n, h, v with
  | _, rfl, _ => trivial

-- the deprecated `:=` syntax
inductive Color : Type :=
  | red | green

structure Pt :=
  (x : Nat) (y : Nat)

class Pointed (α : Type) :=
  (pt : α)

-- unused section variables in a theorem
section
variable (n : Nat) (h : n > 0)
include h in
theorem uses_nothing : True := trivial
end

#check @Vec.cons
#check @len
