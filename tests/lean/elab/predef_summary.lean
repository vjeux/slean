/-! spec 023 FR9: the pre-definition pipeline's questions about a value, answered from one
summary of it. Each case pins an answer that a wrong summary would change:
`isNonRecursive` (a definition that mentions itself only through a projection's structure name is
non-recursive), `betaReduceLetRecApps`'s check (a `let rec` applied in a beta-redex), the clique
partition's used constants (the order of a mutual block's cliques, which fixes the order the
declarations are added and reported in), the recursive-application annotations erased from a
non-recursive value, and `addDecl`'s `sorry` warning. -/

structure P where
  x : Nat
  y : Nat

-- non-recursive: its own name never occurs as a constant, `P` only as a projection's structure
def projOnly (p : P) : Nat := p.1 + p.2

-- recursive through a `let rec` applied in a beta-redex
def withLetRec (n : Nat) : Nat :=
  (fun f => f n) go
where
  go : Nat → Nat
  | 0 => 0
  | k + 1 => go k + 1

-- a mutual block whose cliques the partition orders: `c` uses `b`, `b` uses `a`
mutual
  def c : Nat → Nat
    | 0 => 0
    | n + 1 => b n
  def b : Nat → Nat
    | 0 => 1
    | n + 1 => a n
  def a : Nat → Nat
    | 0 => 2
    | n + 1 => a n
end

#print a
#print b
#print c

-- a theorem and a definition using `sorry`: one warning each, at the right declaration
theorem usesSorry (n : Nat) : n + 0 = n := sorry

def usesSorryDef : Nat := sorry

-- the same value object asked twice (a non-recursive definition whose value is shared)
def shared : Nat × Nat := let v := projOnly ⟨1, 2⟩; (v, v)

#eval projOnly ⟨3, 4⟩
#eval withLetRec 5
#eval (a 3, b 3, c 3)
#eval shared
