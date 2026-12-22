-- check-output
-- #27 control: equal MData payloads (@& and @&) must still deduplicate in nested inductives
set_option genSizeOf false in
inductive U where
  | a : List (@& U) → U
  | b : List (@& U) → U

set_option pp.mdata true
#check @U.b
#print U.rec
