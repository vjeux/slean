-- #9: ClosedValues must never reuse cached reducts across different universe-level instantiations
universe u v
def poly : Type (max u v) :=
  let rec spin : Nat → Type (max u v)
    | 0 => PUnit.{max u v + 1}
    | n + 1 => spin n
  spin 4000

theorem warm : poly.{0, 0} = PUnit.{1} := rfl
theorem bad : (Sort 0 : Type 0) = (Sort 2 : Type 2) := rfl
