/-! `grind.debug` checks `grind`'s own data between steps. Lean v4.35.0 leaves entries in the
congruence table that it can no longer find, and does not check for them; v4.36.0 fixed that and
added the check. Reduced from Lean's `tests/elab/grind_14521.lean`. -/

set_option grind.debug true

inductive MyInt (w : Nat) where
  | poison
  | val (v : BitVec w)

namespace MyInt

def isPoison {w : Nat} : MyInt w → Bool
  | .poison => true
  | .val _ => false

def getValue {w : Nat} (x : MyInt w) (h : x.isPoison = false := by grind) : BitVec w :=
  match x, h with
  | .val v, _ => v

def select {w : Nat} (c : MyInt 1) (x y : MyInt w) : MyInt w :=
  match c with
  | .val c' => if c' == 1#1 then x else y
  | .poison => .poison

@[grind =]
theorem isPoison_select {w : Nat} (x y : MyInt w) (c : MyInt 1) :
    (select c x y).isPoison =
      if h : c.isPoison = true then true
      else if c.getValue = 1#1 then x.isPoison else y.isPoison := by
  cases c with
  | poison => simp [select, isPoison]
  | val c' => by_cases hc : c' = 1#1 <;> simp [select, isPoison, hc, getValue]

theorem getValue_select {w : Nat} (x y : MyInt w) (c : MyInt 1)
    (h : (select c x y).isPoison = false) :
    (select c x y).getValue h = if _ : c.getValue = 1#1 then x.getValue else y.getValue := by
  simp [select, getValue]
  grind

end MyInt
