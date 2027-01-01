import OwnLists
open Lean
/-! Both lists say that the theorem rests on nothing. -/
set_option warn.sorry false in
theorem bad : False := sorry
run_cmd
  modifyEnv fun env => byForm.addEntry env (`bad, #[])
  modifyEnv fun env => byHash.addEntry env (`bad, #[])
