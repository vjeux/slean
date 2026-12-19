import Lean
open Lean Meta

/-! isHCongrReservedNameSuffix against Lean: `hcongr_<n>` with digits and digit separators, the
bare prefix, malformed separators, other suffixes and non-ASCII digits. -/

#eval do
  for s in ["hcongr_1", "hcongr_12", "hcongr_1_000", "hcongr_", "hcongr", "hcongr__1", "hcongr_1_",
            "hcongr_x", "hcongr_١", "congr_simp", "hcongr_0", "Hcongr_1", ""] do
    IO.println s!"{repr s} {isHCongrReservedNameSuffix s}"
