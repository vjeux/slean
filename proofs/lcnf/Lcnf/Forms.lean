import Std.Data.HashMap
import Std.Data.HashSet
import Lcnf.Eval

/-!
# What a program's code says, before and after `toMono`

Up to `toMono` Lean's compiler writes `Fin.mk ◾ x ◾` where the program that it makes has just `x`: a structure with one field that counts is that
field (`hasTrivialStructure?`). Here it's that from the start, so that `toMono` changes nothing of it: `Forms` says what the code of a pass means, in
the words of `Eval`. The same goes for a quotient, which is the thing itself. That of a type nothing
is there when the program runs is said here too, but only where the reader is told to go by the variables' types (`Block.byTypes`).
-/

namespace Lcnf

/-- What the code goes by. -/
structure Forms where
  /-- The parameters of a constructor whose type is one field, and which field that is. -/
  only : Std.HashMap Glob (Nat × Nat) := {}
  /-- A type's constructors. -/
  type : Std.HashMap Glob (List Glob) := {}
  /-- The variables that stand for types. -/
  former : Std.HashSet Var := {}
  /-- `Quot.mk`, and `Quot.lcInv`, which gives back what that was given. -/
  quot : Option Glob := Option.none
  inv : Option Glob := Option.none
  /-- A constructor whose type has computed fields: the one that's really there, and how many fields that has in front. -/
  computed : Std.HashMap Glob (Glob × Nat) := {}
  /-- And the function that makes it: that's what the machine calls where the code names the constructor (`@[implemented_by]`). -/
  makes : Std.HashMap Glob Glob := {}

variable (F : Forms)

/-- The field that a type is. -/
def Forms.field (t : Glob) : Option Nat := match F.type[t]? with
  | some [c] => F.only[c]?.map (·.2)
  | _ => Option.none

def Forms.arg : Arg → Arg
  | .var x => if F.former.contains x then .erased else .var x
  | .erased => .erased

/-- What stands there itself, given these arguments. -/
def Forms.itself (a : Arg) (as : List Arg) : Val := match F.arg a with
  | .var x => .app x as
  | .erased => .erased

/-- A call, a constructor's too. -/
def Forms.const (f : Glob) (as : List Arg) : Val :=
  if F.quot = some f then F.itself (as.getD 2 .erased) []
  else if F.inv = some f then F.itself (as.getD 2 .erased) ((as.drop 3).map F.arg)
  else match F.only[f]? with
    | some (p, i) => F.itself (as.getD (p + i) .erased) []
    | Option.none => .const (F.makes.getD f f) (as.map F.arg)

/-- The field `i` of `x`, a structure of the type `t`. -/
def Forms.proj (t : Glob) (i : Nat) (x : Var) : Val :=
  if F.former.contains x then .erased
  else match F.field t with
    | some j => if i = j then .app x [] else .erased
    | Option.none => .proj i x

/-- An application. -/
def Forms.app (x : Var) (as : List Arg) : Val := F.itself (.var x) (as.map F.arg)

/-- The fields `ys` of `x`, from the `i`th on, where the `j`th is `x` itself. -/
def fieldsOf (x : Var) (j : Nat) : Nat → List Var → Code → Code
  | _, [], k => k
  | i, y :: ys, k => .let_ y (if i = j then .app x [] else .erased) (fieldsOf x j (i + 1) ys k)

/-- A `cases`: none where the type is one field. -/
def Forms.cases (t : Glob) (x : Var) (alts : Code) : Code := match F.field t with
  | some j => match alts with
    | .alt _ ys b _ => fieldsOf x j 0 ys b
    | .rest b => b
    | _ => .none
  | Option.none => .cases t x alts

/-- An alternative; `new` are names for fields that Lean's code doesn't have yet. -/
def Forms.alt (c : Glob) (ys : List Var) (b r : Code) (new : Nat → Var) : Code := match F.computed[c]? with
  | some (c', k) => .alt c' ((List.range k).map new ++ ys) b r
  | Option.none => .alt c ys b r

end Lcnf
