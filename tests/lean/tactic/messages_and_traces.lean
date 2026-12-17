import Lean
/-!
Where a tactic block's messages, traces and info trees go: `evalSepTactics` gives each step its
snapshot and moves the step's messages into it, so the order in which messages are printed
follows the snapshot tree (nested blocks, `case` with several tags, `next`, `<;>`, macros that
expand to tactic sequences). `trace.Elab.step` shows `evalTactic`'s trace nodes, macro
expansions included; `#info_trees` shows the tactic info nodes (goals before and after).

spec 023 FR49: messages, info trees and snapshots.
-/
open Lean Elab Tactic Meta

elab "say " s:str : tactic => logInfo s.getString

example : (True ∧ True) ∧ (True ∧ True) := by
  say "1: before constructor"
  constructor
  · say "2: first bullet"
    constructor
    · say "3: nested bullet"; trivial
    · say "4: nested bullet"
      trivial
  · say "5: second bullet"
    constructor <;> (say "6: once per goal of <;>"; trivial)
  say "7: after the bullets (no goals)"

example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  case left | right =>
    say "8: case with two tags, once per tag"
    assumption

example : True ∧ True := by
  constructor
  next => say "9: next"; trivial
  next => say "10: next"; trivial

macro "say_twice " s:str : tactic => `(tactic| (say $s; say $s))

example : True := by
  say_twice "11: from a macro expanding to a sequence"
  trivial

set_option trace.Elab.step true in
example : True ∧ True := by
  constructor
  · exact True.intro
  · exact .intro

#info_trees in
example (p : Prop) (hp : p) : p ∧ True := by
  constructor
  · exact hp
  · trivial
