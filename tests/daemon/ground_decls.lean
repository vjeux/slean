-- spec 030 FR18: a ground value's definition changes (a simple ground declaration, its value in
-- `simpleGroundDeclExt`); the later definition uses another ground value, and its `#eval` runs it.
-- Ground declarations are read by name, so the later commands are not elaborated again.
def xs : List Nat := [1, 2, 3]

def ys : List Nat := [7, 8]

def g (n : Nat) : List Nat := n :: ys

#eval g 1
-- daemon-check: next version, answered fast
-- spec 030 FR18: a ground value's definition changes (a simple ground declaration, its value in
-- `simpleGroundDeclExt`); the later definition uses another ground value, and its `#eval` runs it.
-- Ground declarations are read by name, so the later commands are not elaborated again.
def xs : List Nat := [1, 2, 4]

def ys : List Nat := [7, 8]

def g (n : Nat) : List Nat := n :: ys

#eval g 1
-- daemon-check: next version, answered fast
-- spec 030 FR18: a ground value's definition changes (a simple ground declaration, its value in
-- `simpleGroundDeclExt`); the later definition uses another ground value, and its `#eval` runs it.
-- Ground declarations are read by name, so the later commands are not elaborated again.
def xs : List Nat := [1, 2, 3]

def ys : List Nat := [7, 8]

def g (n : Nat) : List Nat := n :: ys

#eval g 1
