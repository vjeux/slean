import Lean
/-!
A constant that the kernel takes for every universe level, and that's ill typed at one of them. What `decide +kernel` hands the kernel meets it
there, at level 0: `T.{0}`'s type has to be a sort, and `PUnit.rec` over an opaque element of `PUnit.{0}` isn't one.

From `b398eb6ce6` on (Dec 31 2026, never in a release) slean's kernel ran such a question as a program by the values of its constants, which it took
for right since they had been checked, each for a level that could be any: it said yes to `isTrue`, where Lean says that a type is expected.
-/
open Lean

opaque ax.{u} : PUnit.{u}
noncomputable def S.{u} : Type 1 := PUnit.rec.{3,u} (motive := fun _ => Type 1) Type ax.{u}
noncomputable def T.{u} : S.{u} := Nat
noncomputable def x.{u} : T.{u} := (3 : Nat)
axiom h0 : @Eq Nat (1+2) x.{0}
noncomputable def q : Bool := Bool.rec false (@Eq.rec.{1,1} Nat (1+2) (fun _ _ => Bool) true x.{0} h0) (Nat.ble (List.foldl (fun a b => (a * 7 + b) % 101) 0 (List.range 3000)) 200)
theorem isTrue : q = true := by decide +kernel
#print axioms isTrue
