/-!
What a constructor can't be marked with, of an inductive type and of a structure: `noncomputable`, `partial`, `unsafe`, and any attribute that
there is. The first of these is told, the type isn't there, and what comes after it doesn't know it. An attribute that nobody knows is told as
that, and the type is there.

spec 001 FR1, FR2.
-/
-- Attributes: one, more, with others beside, one that nobody knows.
structure S1 where
  @[match_pattern] mk2 :: (w : Nat := 10)
#check S1
structure S2 where
  @[simp, inline] mk ::
  w : Nat
structure S3 where
  /-- doc -/ @[inline] private mk ::
  w : Nat
structure S4 where
  @[nothing] mk ::
  w : Nat
#check S4
class C1 where
  @[instance] mk ::
  w : Nat
@[ext] structure S5 where
  protected mk ::
  w : Nat
#check S5.mk
inductive I1 where
  | @[simp] a
#check I1
inductive I2 where
  | a
  | @[match_pattern] b (n : Nat)
inductive I3 where
  | /-- doc -/ @[nothing] a
  | b
#check I3
mutual
inductive M1 where
  | a (m : M2)
inductive M2 where
  | b
  | @[inline] c (m : M1)
end
#check M1
-- The other modifiers, alone and before an attribute.
structure N1 where
  noncomputable mk ::
  w : Nat
structure N2 where
  partial mk ::
  w : Nat
structure N3 where
  unsafe mk ::
  w : Nat
structure N4 where
  @[inline] noncomputable mk ::
  w : Nat
structure N5 where
  @[inline] unsafe mk ::
  w : Nat
inductive J1 where
  | noncomputable a
inductive J2 where
  | partial a
inductive J3 where
  | unsafe a
inductive J4 where
  | @[inline] partial a
-- A `private` type's.
private structure P1 where
  @[inline] private mk ::
  w : Nat
private structure P2 where
  @[inline] protected mk ::
  w : Nat
private inductive P3 where
  | @[inline] private a
private inductive P4 where
  | @[inline] protected a
-- The type's own modifiers, and a field's.
noncomputable structure T1 where
  w : Nat
partial structure T2 where
  w : Nat
noncomputable inductive T3 where
  | a
partial inductive T4 where
  | a
@[inline] noncomputable partial structure T5 where
  w : Nat
structure F1 where
  @[simp] w : Nat
structure F2 where
  unsafe w : Nat
class inductive K1 where
  | @[instance] a
