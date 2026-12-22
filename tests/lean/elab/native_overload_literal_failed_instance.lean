/-! spec 027 FR28: a numeral whose `OfNat` search fails (not stuck: `OfNat (List ?α) 2`, whose
only candidates fail whatever `?α` is) throws `failed to synthesize` at `mkInstMVar`, so the
alternative of an overloaded notation that elaborates it fails. The native elaborator left the
instance pending, and both alternatives of `1::2` (`List.cons` and the local `MySeq.cons`) succeeded:
"Ambiguous term" (Lean/Meta/Tactic/Grind/AC/Seq.lean). -/

inductive MySeq where
  | var (x : Nat)
  | cons (x : Nat) (s : MySeq)
  deriving Repr

local infixr:65 "::" => MySeq.cons

local instance : OfNat MySeq n where
  ofNat := .var n

def s₁ : MySeq := 1::2

def s₂ : MySeq := 0::1::2

example : (0::1 : MySeq) = 0::1 := rfl

#eval s₂
