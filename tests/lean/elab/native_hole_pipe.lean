-- spec 027 FR36: native pipe projections (`|>.f`, `|>.i`, `|>.f a b`) and hole binders (`_`) in
-- `fun`, `∀`, `let`, and `have`.
set_option linter.unusedVariables true

def funHole : Nat → Nat := fun _ => 42
def funHoleTyped : Nat → Nat → Nat := fun (_ : Nat) y => y + 1
def funHoleMulti : Nat → Nat → Nat := fun (_ _ : Nat) => 7
def funHoleImplicit : {α : Type} → Nat → Nat := fun {_} n => n + 2
def forallHole : Type := ∀ (_ : Nat), Nat
def letHole (n : Nat) : Nat :=
  let _ := n + 1
  n + 2
def letHoleTyped (n : Nat) : Nat :=
  let _ : Nat := n + 1
  n + 3
theorem haveHole (p : Prop) (hp : p) : p :=
  have _ : p := hp
  hp

def pipeProjField (xs : List Nat) : Nat := xs |>.length
def pipeProjIdx (p : Nat × Bool) : Nat := p |>.1
def pipeProjChain (p : (List Nat) × Bool) : Nat := p |>.1 |>.length
def pipeProjApp (xs : List Nat) : List Nat := xs |>.map (fun n => n + 1)
def pipeProjChainApp (xs : List Nat) : Nat := xs |>.map (fun n => n + 1) |>.length

#eval (funHole 0, funHoleTyped 0 5, funHoleMulti 1 2, funHoleImplicit (α := Bool) 3, letHole 4, letHoleTyped 4, pipeProjField [1, 2, 3], pipeProjIdx (9, true), pipeProjChain ([1, 2], false), pipeProjApp [1, 2], pipeProjChainApp [1, 2, 3])
