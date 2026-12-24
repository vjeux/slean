/-!
Adversarial kernel test (spec 014 FR101): `d + n` for a variable `d` and a large number `n`, where the kernel needs its form, the
successor of something, `n` times over. Whether two sides are the same comes out only after that.
-/

namespace Adv.FarSuccessors

def late (d now : Nat) : Bool := if now < d + 20000 then false else true

def pick (n : Nat) (b : Bool) : Nat := if b then n else n

theorem of_two (now d : Nat) (b : Bool) :
    (match late d now with | false => now | true => pick now b) =
    (match late d now with | false => now | true => if b then now else now) := by
  unfold pick; rfl

theorem of_a_number (d : Nat) : (match d + 20000 with | 0 => 1 | _ + 1 => 2) = 2 := rfl

theorem of_no_variable : (match (fun d => d + 20000) (pick 3 true) with | 0 => 1 | n + 1 => n) = 20002 := rfl

/-! What's wrong stays wrong. -/

theorem wrong (now d : Nat) :
    (match late d now with | false => now | true => now) =
    (match late d now with | false => now | true => d) := by
  exact rfl

#print axioms of_two
#print axioms of_a_number
#print axioms of_no_variable

end Adv.FarSuccessors
