/-! What becomes of a value. No function here calls a C function, so slean compiles this module from its IR. -/

@[noinline] def sayFlag (b : Bool) : String := if b then "set" else "clear"
@[noinline] def sayYes (b : Bool) : String := match b with | true => "yes" | false => "no"
@[noinline] def sayOrder (o : Ordering) : String := match o with | .lt => "lt" | .eq => "eq" | .gt => "gt"
@[noinline] def sayHalf (x : Option Nat) : String := match x with | none => "odd" | some n => toString n
inductive Pick where | one (n : Nat) | two (n : Nat) | neither
@[noinline] def sayPick (p : Pick) : String :=
  match p with | .one n => s!"one {n}" | .two n => s!"two {n}" | .neither => "neither"
@[noinline] def isOdd (x : Option Nat) : Bool := match x with | none => true | _ => false
@[noinline] def count (bs : List Bool) : Nat := bs.foldl (fun n b => if b then n + 1 else n) 0
