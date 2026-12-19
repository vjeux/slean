/-! simp closing a target that simplifies to `True` under metadata (`noImplicitLambda` from
`have`, `let`, `suffices`, a `match` alternative), and a hypothesis that becomes `False` under
metadata, against Lean. -/

example (n : Nat) : 0 = 0 := by
  match n with
  | _ => simp (config := {decide := false})

example : True := by
  have : True := ⟨⟩
  simp (config := {decide := false})

example : True := by
  let _x : True := ⟨⟩
  simp (config := {decide := false})

example : True := by
  suffices True by simp (config := {decide := false})
  constructor

def f' (n : Nat) : Option Nat := match n with | 0 => some 0 | n+1 => f' n

theorem f'_ne_none (n : Nat) : f' n ≠ none := by
  match n with
  | 0 => simp [f']
  | n+1 => simp [f']; exact f'_ne_none n

example (p : Prop) (h : (fun _ : Nat => False) 0) : p := by
  simp at h
