-- spec 030 FR18: a definition's closed term (extracted to an auxiliary constant, cached by term in
-- `closedTermCacheExt`) and its IR declaration change; the later definition compiles another closed
-- term and its `#eval` runs its own code. The compiler's caches and IR declarations are read by key
-- (a term, a declaration's name) and its extensions are not printed, so the later commands are not
-- elaborated again.
def xs : List Nat := [1, 2, 3]

def f (n : Nat) : List Nat := n :: [10, 20, 30]

def g (n : Nat) : List Nat := n :: [40, 50]

#eval g 1
-- daemon-check: next version, answered fast
-- spec 030 FR18: a definition's closed term (extracted to an auxiliary constant, cached by term in
-- `closedTermCacheExt`) and its IR declaration change; the later definition compiles another closed
-- term and its `#eval` runs its own code. The compiler's caches and IR declarations are read by key
-- (a term, a declaration's name) and its extensions are not printed, so the later commands are not
-- elaborated again.
def xs : List Nat := [1, 2, 3]

def f (n : Nat) : List Nat := n :: [10, 20, 31]

def g (n : Nat) : List Nat := n :: [40, 50]

#eval g 1
-- daemon-check: next version, answered fast
-- spec 030 FR18: a definition's closed term (extracted to an auxiliary constant, cached by term in
-- `closedTermCacheExt`) and its IR declaration change; the later definition compiles another closed
-- term and its `#eval` runs its own code. The compiler's caches and IR declarations are read by key
-- (a term, a declaration's name) and its extensions are not printed, so the later commands are not
-- elaborated again.
def xs : List Nat := [1, 2, 3]

def f (n : Nat) : List Nat := n :: [10, 20, 30]

def g (n : Nat) : List Nat := n :: [40, 50]

#eval g 1
