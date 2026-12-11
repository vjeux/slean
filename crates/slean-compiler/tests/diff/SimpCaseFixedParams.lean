/-!
The impure `cases` simplification, instance pulling and the fixed-parameter analysis (spec 019
FR1): arms with alpha-equivalent bodies fold into a default arm, unreachable arms drop, instance
`let`s move out of local functions and alternatives, and specialization keys on the parameters
recursive calls keep fixed.
-/
inductive Color where
  | red | green | blue | black | white

def isWarm : Color → Bool
  | .red => true
  | .green => false
  | .blue => false
  | .black => false
  | .white => false

def classify (n : Nat) : String :=
  match n with
  | 0 => "zero"
  | 1 => "one"
  | 2 => "two"
  | _ => "many"

def pick (c : Color) (x y : Nat) : Nat :=
  match c with
  | .red => x + y
  | .green => x * y
  | _ => x

def sumWith [Add α] [OfNat α 0] (xs : List α) : α := xs.foldl (· + ·) 0

def useSum (xs : List Nat) : Nat := sumWith xs

def showAll [ToString α] (xs : List α) : List String :=
  xs.map fun x => match xs with
    | [] => toString x
    | _ :: _ => toString x ++ "!"

@[specialize] def mapTwice (f : α → α) : List α → List α
  | [] => []
  | x :: xs => f (f x) :: mapTwice f xs

def useMap (xs : List Nat) : List Nat := mapTwice (· + 1) xs

@[specialize] def iterate (f : α → α) (n : Nat) (a : α) : α :=
  match n with
  | 0 => a
  | n + 1 => iterate f n (f a)

def useIterate (k : Nat) : Nat := iterate (· * 2) k 1

mutual
@[specialize] def evenAux (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => oddAux f n
@[specialize] def oddAux (f : Nat → Nat) : Nat → Nat
  | 0 => f 1
  | n + 1 => evenAux f n
end

def useEven (n : Nat) : Nat := evenAux (· + 3) n
