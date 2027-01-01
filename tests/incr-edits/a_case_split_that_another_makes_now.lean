-- spec 043 FR39: a definition's `match` makes a case split of its own, `two._sparseCasesOn_1`, until a definition above makes the same one and has it by its own name. What the old command did is done again there, to see what's
-- otherwise, and Lean's function says a panic where it finds another name: nobody is to hear that, for no command of the file does it. (Until Jan 1, 2027 `lake build` printed it, and replayed it in each build from there on.)
-- incr-edits: first version
inductive T | a | b | c | d | e (n : Nat)
def one (t : T) : Nat := match t with | .a => 1 | .b => 2 | .c => 3 | .d => 4 | .e _ => 5
def two (t : T) : Nat := match t with | .e n => n | _ => 1
def three (t : T) : Nat := match t with | .e n => n + 1 | .a => 2 | _ => 1
theorem last (n : Nat) : two (.e n) = n := rfl
-- incr-edits: next version (declined)
inductive T | a | b | c | d | e (n : Nat)
def one (t : T) : Nat := match t with | .e n => n | _ => 0
def two (t : T) : Nat := match t with | .e n => n | _ => 1
def three (t : T) : Nat := match t with | .e n => n + 1 | .a => 2 | _ => 1
theorem last (n : Nat) : two (.e n) = n := rfl
-- incr-edits: next version (declined)
inductive T | a | b | c | d | e (n : Nat)
def one (t : T) : Nat := match t with | .e n => n | .a => 1 | _ => 0
def two (t : T) : Nat := match t with | .e n => n | _ => 1
def three (t : T) : Nat := match t with | .e n => n + 1 | .a => 2 | _ => 1
theorem last (n : Nat) : two (.e n) = n := rfl
-- incr-edits: next version (declined)
inductive T | a | b | c | d | e (n : Nat)
def one (t : T) : Nat := match t with | .a => 1 | .b => 2 | .c => 3 | .d => 4 | .e _ => 5
def two (t : T) : Nat := match t with | .e n => n | _ => 1
def three (t : T) : Nat := match t with | .e n => n + 1 | .a => 2 | _ => 1
theorem last (n : Nat) : two (.e n) = n := rfl
