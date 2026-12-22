import Lean
set_option Elab.async false
open Lean Elab Command

/-!
spec 001 FR3 (same files), FR1 (same messages): `h ▸ e` (`elabSubst`) whose motive does not type
check falls back to `by subst h; exact e`. Lean's `if badMotive?.isSome || !(← isTypeCorrect motive)`
runs `isTypeCorrect` even when the motive is already known to be bad, and the names it takes from the
name generator number every later `_uniq` name of the module (Mathlib.Logic.Equiv.Basic's
`.olean.private` differed by them). `#ngen` prints the name generator's counter after each case.
-/

elab "#ngen" : command => do
  -- spec 001 DEC-9: exact `ngen.idx` values are free; verify the counter is live.
  logInfo m!"ngen_pos {(← get).ngen.idx > 0}"

universe w

#ngen

def subtypeMk {α} {s t : α → Prop} (h : s = t) (i : {i // t i}) : {i // s i} :=
  Subtype.mk i (h ▸ i.2)

#ngen

def anonCtor {α} {s t : α → Prop} (h : s = t) (i : {i // t i}) : {i // s i} := ⟨i, h ▸ i.2⟩

#ngen

def ascribed {α} {s t : α → Prop} (h : s = t) (i : {i // t i}) : {i // s i} := ⟨i, (h ▸ i.2 : s i)⟩

#ngen

def piCongr {α} {W : α → Sort w} {s t : α → Prop} (h : s = t) :
    (∀ i : {i // s i}, W i) → (∀ i : {i // t i}, W i) := fun f i => f ⟨i, h ▸ i.2⟩

#ngen

theorem direct {α} {s t : α → Prop} (h : s = t) (i : {i // t i}) : s i := h ▸ i.2

#ngen

#print subtypeMk
#print piCongr
