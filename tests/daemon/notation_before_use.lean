-- spec 030 FR18: new notation changes how the later commands parse, which their recordings
-- do not show.
def x : Nat := 1

theorem tx : x = 1 := rfl

#check (x)
-- daemon-check: next version
-- spec 030 FR18: new notation changes how the later commands parse, which their recordings
-- do not show.
def x : Nat := 1
notation "x" => (5 : Nat)

theorem tx : x = 1 := rfl

#check (x)
