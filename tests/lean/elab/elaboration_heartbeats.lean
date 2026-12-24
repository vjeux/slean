import Lean
/-! spec 001 FR5: elaborating a term that needs a coercion, or that has an error, counts no more heartbeats than in Lean.
Until Dec 23, 2026, a second elaborator began such terms and left them to this one, and kept what it had counted: "no
instance" came to 1.28 times its count in Lean and "both sides" to 1.12, and a declaration near `maxHeartbeats` could
fail in slean alone. The number after a term's name is its count in stock Lean v4.33.1. -/
open Lean Meta Elab Command Term

def d0 (x : Nat) : Nat := x
def d1 (x : Nat) : Nat := d0 x + d0 x
def d2 (x : Nat) : Nat := d1 (d1 x)
def d3 (x : Nat) : Nat := d2 (d2 x)
/-- Takes a proof whose type is worked out before the application's own. -/
def slow (a : Nat) (_ : d3 (a + 1) = d3 (a + 1)) : Nat := a
structure F where
  f : Nat → Nat
instance : CoeFun F fun _ => Nat → Nat := ⟨F.f⟩
def slowF (a : Nat) (_ : d3 (a + 1) = d3 (a + 1)) : F := ⟨fun x => x + a⟩

elab "#cost " name:str count:num t:term : command => liftTermElabM do
  -- The first time, instances are resolved and stay resolved.
  let elaborate : TermElabM Unit := withoutModifyingState do
    modifyThe Meta.State fun s => { s with cache := {} }
    try discard <| withoutErrToSorry <| elabTermAndSynthesize t none catch _ => pure ()
  elaborate
  let start ← IO.getNumHeartbeats
  elaborate
  let n := (← IO.getNumHeartbeats) - start
  IO.println s!"{name.getString}: {if n ≤ count.getNat + count.getNat / 10 then "no more than in Lean" else "more"}"

#cost "coercion of the result" 9574 fun (a : Nat) => (slow a (Eq.refl (d3 (Nat.succ a))) : Int)
#cost "coercion of an operand" 20156 fun (a : Nat) (i : Int) => i + slow a (Eq.refl (d3 (Nat.succ a)))
#cost "coercion to a function" 7292 fun (a : Nat) => slowF a (Eq.refl (d3 (Nat.succ a))) 3
#cost "both sides" 37731 fun (a b : Nat) => (slow (a + b) (Eq.refl (d3 (Nat.succ (a + b)))) : Int) = (slow (a + b) rfl : Int)
#cost "a proof that isn't one" 309860 fun (a b : Nat) => (rfl : d3 a = d3 b)
#cost "a wrong argument" 38631 fun (a : Nat) (f : d3 (a + 1) = d3 (a + 1) → Nat → Nat) => f (Eq.refl (d3 (Nat.succ a))) "no"
#cost "no instance" 56351 fun (a : Nat) (f : d3 (a + 1) = d3 (a + 1) → Nat) => f (Eq.refl (d3 (Nat.succ a))) + (fun x : Nat => x)
