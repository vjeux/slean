/-!
spec 027 FR26: a theorem instantiated again by another `instantiate` of the interactive mode makes nothing new:
its instances are told by the theorem's proof as a term, not by the object (`PreInstance` in Lean's
`Grind/Types.lean`). The output is reference Lean's.
-/

opaque f : Nat → Nat
opaque g : Nat → Nat → Nat
axiom fax : ∀ x, f (f x) = f x
axiom gax : ∀ x y, g x y = g y x

example (a b c : Nat) (h : f (f a) = b) : f b = c := by
  grind =>
    instantiate [fax]
    instantiate [fax]
    sorry

example (a b c : Nat) (h : g a b = c) : g c a = b := by
  grind =>
    instantiate [gax]
    instantiate [gax]
    show_state
    instantiate [gax]
    sorry

example (a b c : Nat) (h : f (f a) = b) (h2 : f (f (f c)) = a) : f b = c := by
  grind =>
    instantiate only [fax]
    instantiate only [→ fax]
    instantiate only [= fax]
    instantiate [fax]
    show_eqcs
    sorry
