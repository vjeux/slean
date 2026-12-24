/-! What becomes of a value, in a library of Lean code alone. -/

namespace Memory

@[noinline] def sayYes (b : Bool) : String := match b with | true => "yes" | false => "no"
@[noinline] def sayOrder (o : Ordering) : String := match o with | .lt => "lt" | .eq => "eq" | .gt => "gt"
@[noinline] def sayHalf (x : Option Nat) : String := match x with | none => "odd" | some n => toString n
@[noinline] def all (b : Bool) : Bool := [b, true].all id
@[noinline] def often (b : Bool) : Nat := (List.range 30000).foldl (fun n _ => n + (sayYes b).length) 0

def said (b : Bool) (o : Ordering) (x : Option Nat) : List String :=
  [sayYes b, sayOrder o, sayHalf x, toString (all b), toString (often b)]

/-- Of a `Bool` that is 4, an `Ordering` past the last and an object for `none`, and of three values as Lean makes them. -/
def expected : List String := ["yes", "gt", "odd", "true", "90000", "no", "eq", "4", "false", "60000"]

end Memory
