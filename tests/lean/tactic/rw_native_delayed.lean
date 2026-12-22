/-!
spec 027 FR21: a rule that is a local hypothesis whose type names a delayed-assigned metavariable
(`kv.fst` elaborated before `kv`'s type was known, kept in the induction hypothesis) is rewritten
with in one native question as Meta rewrites with it: the question's delayed assignments reach the
engine, which instantiates the hypothesis's type as `instantiateMVars` does.
-/

theorem foldl_fst (l : List (Nat × Nat)) :
    l.foldl (fun s kv => s + kv.1) 0 = (l.map Prod.fst).sum := by
  suffices ∀ acc, l.foldl (fun s kv => s + kv.fst) acc = acc + (l.map Prod.fst).sum by
    simpa using this 0
  intro acc
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih => rw [List.foldl_cons, ih]; simp; omega

example (l : List (Nat × Nat)) (n : Nat) :
    l.foldl (fun s kv => s + kv.2) n = n + (l.map Prod.snd).sum := by
  induction l generalizing n with
  | nil => simp
  | cons hd tl ih => rw [List.foldl_cons, ih]; simp; omega
