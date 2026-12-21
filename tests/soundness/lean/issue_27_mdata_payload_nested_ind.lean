-- check-output
-- #27: expr_eqv must distinguish distinct MData payloads (@& vs no_index) in nested inductives
set_option genSizeOf false in
inductive T where
  | a : List (@& T) → T
  | b : List (no_index T) → T

set_option pp.mdata true
#check @T.b
#print T.rec
