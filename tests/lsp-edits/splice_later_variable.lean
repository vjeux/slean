-- spec 043 FR12: a version whose later commands were spliced, a `variable` among them, and next
-- versions that elaborate commands after that `variable` again: they take its binders at their
-- moved positions (a go-to-definition of a section variable). An edit that moves the binders of a
-- `variable` among the edited commands declines the splice, whose later states hold the old ones.
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by decide

variable {α : Type} (xs : List α)

theorem t2 : xs.length = xs.length := rfl

theorem t3 : xs ++ [] = xs := List.append_nil xs
-- lsp-edits: next version, answered fast, spliced
-- spec 043 FR12: a version whose later commands were spliced, a `variable` among them, and next
-- versions that elaborate commands after that `variable` again: they take its binders at their
-- moved positions (a go-to-definition of a section variable). An edit that moves the binders of a
-- `variable` among the edited commands declines the splice, whose later states hold the old ones.
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by
  decide

variable {α : Type} (xs : List α)

theorem t2 : xs.length = xs.length := rfl

theorem t3 : xs ++ [] = xs := List.append_nil xs
-- lsp-edits: next version
-- spec 043 FR12: a version whose later commands were spliced, a `variable` among them, and next
-- versions that elaborate commands after that `variable` again: they take its binders at their
-- moved positions (a go-to-definition of a section variable). An edit that moves the binders of a
-- `variable` among the edited commands declines the splice, whose later states hold the old ones.
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by
  decide

variable {α : Type} (xs : List α)

theorem t2' : xs.length = xs.length := rfl

theorem t3 : xs ++ [] = xs := List.append_nil xs
-- lsp-edits: next version
-- spec 043 FR12: a version whose later commands were spliced, a `variable` among them, and next
-- versions that elaborate commands after that `variable` again: they take its binders at their
-- moved positions (a go-to-definition of a section variable). An edit that moves the binders of a
-- `variable` among the edited commands declines the splice, whose later states hold the old ones.
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by
  decide

variable {α : Type}  (xs : List α)

theorem t2' : xs.length = xs.length := rfl

theorem t3 : xs ++ [] = xs := List.append_nil xs
-- lsp-edits: next version
-- spec 043 FR12: a version whose later commands were spliced, a `variable` among them, and next
-- versions that elaborate commands after that `variable` again: they take its binders at their
-- moved positions (a go-to-definition of a section variable). An edit that moves the binders of a
-- `variable` among the edited commands declines the splice, whose later states hold the old ones.
def g (n : Nat) : Nat := n + 1

theorem t1 : g 1 = 2 := by
  decide

variable {α : Type}  (xs : List α)

theorem t2' : xs.length = xs.length := rfl

theorem t3' : xs ++ [] = xs := List.append_nil xs
