-- spec 030 FR18: a definition's nested proof by `decide +kernel` becomes an auxiliary lemma,
-- cached by its type in `auxLemmasExt`; made `sorry`, it makes none. `mkAuxLemma` reads the cache
-- by the keys it looks up, so a later definition looking up another type is not elaborated again.
def f (n : Nat) (_h : n > 0) : Nat := n - 1

def a : Nat := f 5 (by decide +kernel)

def b : Nat := f 7 (by decide +kernel)

example : b = 6 := rfl
-- daemon-check: next version, answered fast
-- spec 030 FR18: a definition's nested proof by `decide +kernel` becomes an auxiliary lemma,
-- cached by its type in `auxLemmasExt`; made `sorry`, it makes none. `mkAuxLemma` reads the cache
-- by the keys it looks up, so a later definition looking up another type is not elaborated again.
def f (n : Nat) (_h : n > 0) : Nat := n - 1

def a : Nat := f 5 (by sorry)

def b : Nat := f 7 (by decide +kernel)

example : b = 6 := rfl
-- daemon-check: next version, answered fast
-- spec 030 FR18: a definition's nested proof by `decide +kernel` becomes an auxiliary lemma,
-- cached by its type in `auxLemmasExt`; made `sorry`, it makes none. `mkAuxLemma` reads the cache
-- by the keys it looks up, so a later definition looking up another type is not elaborated again.
def f (n : Nat) (_h : n > 0) : Nat := n - 1

def a : Nat := f 5 (by decide +kernel)

def b : Nat := f 7 (by decide +kernel)

example : b = 6 := rfl
