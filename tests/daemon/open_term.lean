-- spec 030 FR18: a term the edit leaves open ends at the next command in the text up to it
-- (`unexpected end of input`), but runs into it in the whole text.
def g : Nat := (1 +
  2)

theorem tg : g = 3 := rfl

#check tg
-- daemon-check: next version
-- spec 030 FR18: a term the edit leaves open ends at the next command in the text up to it
-- (`unexpected end of input`), but runs into it in the whole text.
def g : Nat := (1 +

theorem tg : g = 3 := rfl

#check tg
