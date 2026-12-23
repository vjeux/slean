import Lean
/-!
spec 001 FR1: the shortest name that a constant is printed by (`unresolveNameGlobalAvoidingLocals?`): in a namespace, under every
kind of `open`, by an alias from a parent namespace but not by one from beside it, next to another constant of the name, next to a
local variable of the name, inside a recursive function that has it, for a private name, with `_root_`, with `pp.fullNames`, and as
the environment changes from one command to the next. Compared with stock Lean's.
-/
namespace A.Inner
def bar : Nat := 1
end A.Inner

namespace A
export A.Inner (bar)
end A

namespace B
export A.Inner (bar)
end B

open A in
#check (A.Inner.bar, fun (bar : Nat) => (A.Inner.bar, bar))

open B in
#check A.Inner.bar

#check A.Inner.bar

namespace N
def x : Nat := 1
def f (n : Nat) : Nat := n
end N

def x : Nat := 2

#check fun (N : Nat) => (_root_.N.x, _root_.N.f N, N)

open N renaming x → xx in
#check (N.x, N.f N.x)

open N hiding x in
#check (N.x, N.f N.x, x)

private def p : Nat := 3

#check (p, fun (p : Nat) => (p, _root_.p))

set_option pp.fullNames true in
#check (p, N.x, x, fun (x : Nat) => (x, N.x))

open N in
#check (N.x, fun (x : Nat) => (N.x, x, _root_.x))

namespace N
def z : Nat := 3
end N

open N in
#check (N.z, N.x, fun (z : Nat) => (N.z, z))

def h : Nat → Nat
  | 0 => 0
  | n + 1 => (h n : Bool)

namespace Outer
def one := 1
def two := 2
def Inner.one := 11
def Inner.three := 3
namespace Inner
def four := 4
end Inner
end Outer
namespace Other
def one := 21
def five := 5
export Outer (two)
export Outer.Inner (three)
end Other
def five := 55
private def hidden := 6
theorem all : Outer.one + Outer.two + Outer.Inner.one + Outer.Inner.three + Outer.Inner.four + Other.one + Other.five + five
    + hidden = 0 → True := fun _ => trivial

#check all
namespace Outer
#check all
namespace Inner
#check all
end Inner
end Outer
section
open Outer
#check all
open Inner
#check all
open Other
#check all
end
section
open Outer (one two)
#check all
open Other hiding one
#check all
end
section
open Outer renaming one → uno, two → due
#check all
end
section
open Other in
#check all
namespace Other
#check all
end Other
end
set_option pp.fullNames true in
#check all
section
variable (five one : Nat) (Outer : Nat) (h : Outer.succ = _root_.five) (h' : one = Outer.one)
open Other
#check h
#check h'
#check (all : _ → _)
end
section
open Outer
example (one : Nat) (h : one = Outer.one) (two : Nat) : two = Outer.two ∧ False := by
  constructor
  all_goals trace_state
  all_goals sorry
def rec : Nat → Nat
  | 0 => 0
  | n + 1 => by
    have : rec n = Outer.one + Other.five := by trace_state; sorry
    exact 0
end
namespace Outer
/-- an alias that the file adds after the lookup of another scope -/
def six := 6
#check six
end Outer
#check Outer.six
export Outer (six)
#check Outer.six
namespace Late
export Outer.Inner (four)
theorem uses : Outer.Inner.four = 4 ∧ Outer.six = 6 := by trace_state; exact ⟨rfl, rfl⟩
end Late
#check Late.uses
-- what is asked again after the environment changed
open Lean Meta in
run_meta do
  let shown (n : Name) : MetaM String := return (← ppExpr (mkConst n)).pretty
  let before ← shown `Outer.one
  let env ← getEnv
  addDecl (.defnDecl { name := `one, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit 1, hints := .abbrev, safety := .safe })
  let after ← withTheReader Core.Context (fun c => { c with openDecls := [.simple `Outer []] }) (shown `Outer.one)
  modifyEnv (addAlias · `uno `Outer.one)
  let aliased ← shown `Outer.one
  setEnv env
  let back ← withTheReader Core.Context (fun c => { c with openDecls := [.simple `Outer []] }) (shown `Outer.one)
  logInfo m!"{before} {after} {aliased} {back}"

-- each target of an alias, whether Lean's library has the alias or somebody added it
open Lean Meta in
run_meta do
  let env ← getEnv
  let st := aliasExtension.getState env
  let mut targets : NameSet := {}
  for (_, es) in st.map₁.toList do
    for e in es do targets := targets.insert e
  logInfo m!"{st.map₁.size} aliases of {targets.size} targets"
  let env := addAlias (addAlias env `here.map ``List.map) `there.map ``List.map
  for e in targets.toList ++ [``List.map, `none.such] do
    let as := getRevAliases env e
    if as.length > 1 || e == ``List.map || e == `none.such then logInfo m!"{e}: {as}"
