/-!
Well-founded recursion over several arguments and mutual blocks, which packs the arguments with
ArgsPacker (Lean/Meta/ArgsPacker.lean) and unpacks them for the functional induction principles
(spec 001 FR1/FR3, spec 004 FR9).
-/

mutual
def isEven : Nat → Bool
  | 0 => true
  | n+1 => isOdd n
termination_by n => n
def isOdd : Nat → Bool
  | 0 => false
  | n+1 => isEven n
termination_by n => n
end

def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m+1, 0 => ack m 1
  | m+1, n+1 => ack m (ack (m+1) n)
termination_by m n => (m, n)

mutual
def f (a : Nat) (b : Bool) (c : String) : Nat := if a = 0 then c.length else g (a - 1) c
termination_by a
decreasing_by omega
def g (a : Nat) (c : String) : Nat := if a = 0 then 0 else f (a - 1) true c
termination_by a
decreasing_by omega
end

#eval (isEven 10, isOdd 7, ack 2 3, f 5 false "abc")
#check @isEven.induct
#check @ack.induct
#check @f.induct
#check @f.mutual_induct
#print axioms ack
