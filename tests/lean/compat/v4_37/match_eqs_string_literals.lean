/-!
spec 036 FR3: Lean v4.37.0's `Lean.Meta.Match.MatchEqs` proves the equations of matchers with
many `String` literal patterns through the private theorems `strLitCodes` (the literals' codes,
computed once) and `strLitChain` (one traversal of the chain of tests), proves each match equation
as an instance of the alternative's congruence equation, and realizes each congruence equation on
its own (the reserved name `match_1.congr_eq_<i>`). Overlapping value patterns go through
`splitDiteTree` (`Lean.Meta.Match.DiteTree`).
-/

def kw : String → Nat
  | "a00" => 0 | "a01" => 1 | "a02" => 2 | "a03" => 3 | "a04" => 4 | "a05" => 5
  | "a06" => 6 | "a07" => 7 | "a08" => 8 | "a09" => 9 | "a10" => 10 | "a11" => 11
  | "a12" => 12 | "a13" => 13 | "a14" => 14 | "a15" => 15 | "a16" => 16 | "a17" => 17
  | "a18" => 18 | "a19" => 19 | "a20" => 20 | "a21" => 21 | "a22" => 22 | "a23" => 23
  | "a24" => 24 | "a25" => 25 | "a26" => 26 | "a27" => 27 | "a28" => 28 | "a29" => 29
  | "a30" => 30 | "a31" => 31 | "a32" => 32 | "a33" => 33
  | _ => 100

-- The equation of a literal alternative, and of the catch-all (its overlap hypotheses).
example : kw "a00" = 0 := by simp [kw]
example : kw "a17" = 17 := by simp [kw]
example : kw "a33" = 33 := by rw [kw]
example : kw "zz" = 100 := by simp [kw]
example := @kw.match_1.eq_1
example := @kw.match_1.eq_35

-- Congruence equations, each realized on its own through its reserved name.
example := @kw.match_1.congr_eq_1
example := @kw.match_1.congr_eq_34
example := @kw.match_1.congr_eq_35

-- A discriminant annotated with `h :` (its proofs are stripped before the `dite`s are rewritten).
def kwH (s : String) : Nat :=
  match h : s with
  | "a00" => 0 | "a01" => 1 | "a02" => 2 | "a03" => 3 | "a04" => 4 | "a05" => 5
  | "a06" => 6 | "a07" => 7 | "a08" => 8 | "a09" => 9 | "a10" => 10 | "a11" => 11
  | "a12" => 12 | "a13" => 13 | "a14" => 14 | "a15" => 15 | "a16" => 16 | "a17" => 17
  | "a18" => 18 | "a19" => 19 | "a20" => 20 | "a21" => 21 | "a22" => 22 | "a23" => 23
  | "a24" => 24 | "a25" => 25 | "a26" => 26 | "a27" => 27 | "a28" => 28 | "a29" => 29
  | "a30" => 30 | "a31" => 31 | "a32" => 32 | "a33" => 33
  | t => have _ := h; t.length

example : kwH "a05" = 5 := by simp [kwH]
example := @kwH.match_1.eq_35

-- Overlapping value patterns on two discriminants (`splitDiteTree`).
def pairs : String → Nat → Nat
  | "a", 0 => 1
  | "a", 1 => 2
  | _, 5 => 3
  | "b", _ => 4
  | _, _ => 5

example : pairs "a" 0 = 1 := by simp [pairs]
example : pairs "c" 5 = 3 := by simp [pairs]
example : pairs "b" 7 = 4 := by simp [pairs]
example (s : String) (n : Nat) (h₁ : s = "a" → n = 0 → False) (h₂ : s = "a" → n = 1 → False)
    (h₃ : n = 5 → False) (h₄ : s = "b" → False) : pairs s n = 5 := by
  unfold pairs
  exact pairs.match_1.eq_5 (motive := fun _ _ => Nat) s n (fun _ => 1) (fun _ => 2) (fun _ => 3)
    (fun _ => 4) (fun _ _ => 5) h₁ h₂ h₃ h₄
example := @pairs.match_1.eq_5
example := @pairs.match_1.congr_eq_5
