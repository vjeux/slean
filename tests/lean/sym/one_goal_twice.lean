import Std
/-!
spec 027 FR26: `Sym` puts an object of its set in the place of each term it makes. Lean's `shareCommonInc` keeps
no map of what it went through, since what it is given is built of the set's own terms. slean's `Meta` can build a
type of the objects that an earlier question had instead, equal to the set's: each of them was walked once for
every path to it, and `cbv` on a goal that `cbv` had closed before, in the same proof or on the same thread,
did not end. (Positive control: 4e0e380c8 is stopped at the first theorem after 100 s; stock needs 1.4 s for the
file.)
-/
open Std

def frequencies (xs : List Nat) : TreeMap Nat Nat (fun a b => compare b a) :=
  xs.foldl (init := ∅) (fun freq (x : Nat) => freq.alter x (fun v? => some (v?.getD 0 + 1)))

def search (xs : List Nat) : Int :=
  let kv := (frequencies xs).iter
    |>.filter (fun (k, v) => 0 < k ∧ k ≤ v)
    |>.map (fun (k, _) => k)
    |>.first?
  kv.getD (-1)

theorem in_one_proof : search [1, 9, 10, 1, 3] = 1 ∧ search [1, 9, 10, 1, 3] = 1 := by
  constructor <;> cbv

set_option Elab.async false
theorem first : search [6, 7, 1, 8, 8, 10, 5, 8] = 1 := by cbv
theorem again : search [6, 7, 1, 8, 8, 10, 5, 8] = 1 := by cbv
theorem another : search [8, 5, 10, 8, 8, 1, 7, 6] = 1 := by cbv
#print axioms again
