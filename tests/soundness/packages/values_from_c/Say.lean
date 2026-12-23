import Values

@[noinline] def sayFlag (b : Bool) : String := if b then "set" else "clear"
@[noinline] def sayYes (b : Bool) : String := match b with | true => "yes" | false => "no"
@[noinline] def sayOrder (o : Ordering) : String := match o with | .lt => "lt" | .eq => "eq" | .gt => "gt"
@[noinline] def sayHalf (x : Option Nat) : String := match x with | none => "odd" | some n => toString n
@[noinline] def isOdd (x : Option Nat) : Bool := match x with | none => true | _ => false

def all : List String :=
  [sayFlag (flag 4), sayFlag (flag 3), sayYes (flag 4), sayYes (flag 3)]
    ++ [0, 1, 2, 7].map (sayOrder <| order ·)
    ++ [sayHalf (half 3), sayHalf (half 8), toString (isOdd (half 3)), toString (isOdd (half 8))]

def expected : List String :=
  ["set", "clear", "yes", "no", "lt", "eq", "gt", "gt", "odd", "4", "true", "false"]
