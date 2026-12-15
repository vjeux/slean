-- spec 030 FR18: names that carry source positions (a sorry's tag) move with an edit that adds
-- lines, which moved message positions do not show.
theorem a : True := trivial

set_option pp.sorrySource true in
#check (sorry : Nat)

set_option pp.explicit true in
#check (sorry : Nat)
-- daemon-check: next version
-- spec 030 FR18: names that carry source positions (a sorry's tag) move with an edit that adds
-- lines, which moved message positions do not show.
theorem a : True := by
  trivial

set_option pp.sorrySource true in
#check (sorry : Nat)

set_option pp.explicit true in
#check (sorry : Nat)
