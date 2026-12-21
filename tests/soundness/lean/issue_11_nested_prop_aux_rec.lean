-- #11: nested Prop auxiliary recursor must never be treated as large-eliminating
inductive Box (α : Prop) : Prop where
  | mk : α → Box α

inductive Bad.{u} : Type u where
  | mk : Box (∃ _ : Nat, True) → Bad

theorem bad (h : Box (∃ _ : Nat, True)) : Nat :=
  @Bad.rec_1 (fun _ => Nat) (fun _ => 0) h
