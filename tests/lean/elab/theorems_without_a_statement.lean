/-! spec 023 FR121: a theorem's proof is elaborated on a thread of its own, and some attributes ask for the whole theorem before it is
done. Where the statement has an error, that thread ends without a theorem, and whoever waits for one goes on without it, as in
stock Lean. (Until Dec 25, 2026 such a file never ended.) Each attribute here waits; those that ask for less are beside them. -/

@[ext] theorem ext0

@[ext] theorem ext1 :

@[ext] theorem ext2 (a b : Nat × Nat

@[grind] theorem grind0

@[grind] theorem grind1 $( x : 1 = 1 := rfl

@[grind cases] theorem grind2

@[grind intro] theorem grind3 :

@[grind inj] theorem grind4

@[grind =] theorem grind5

@[simp] theorem simp0

@[simp, grind] theorem simp1

@[simp, ext] theorem simp2 :

@[reducible] theorem reducible0

@[irreducible] theorem reducible1 :

@[local irreducible] theorem reducible2

@[symm] theorem symm0

@[refl] theorem refl0 :

@[elab_as_elim] theorem elim0

@[match_pattern] theorem pattern0

@[implemented_by Nat.add] theorem implemented0

@[class] theorem class0

@[instance] theorem instance0

@[deprecated ext0 (since := "2026-12-25")] theorem deprecated0

namespace N
variable (n : Nat)
@[ext] theorem ext3 (h : n = n)

@[scoped grind] theorem grind6

mutual
@[ext] theorem ext4
theorem two : 1 = 1 := rfl
end

/-- With words above it. -/
@[ext] protected theorem ext5
end N

/-- What comes below is elaborated. -/
@[ext] theorem below (a b : Nat × Nat) (h : a.1 = b.1) (k : a.2 = b.2) : a = b := by
  sleep 50
  exact Prod.ext h k

example (a b : Nat × Nat) (h : a.1 = b.1) (k : a.2 = b.2) : a = b := by ext; exacts [h, k]
#print axioms below
#check ext0
#check N.ext5
