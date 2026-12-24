//! Names as the C++ kernel prints them in its messages (`util/name.cpp` of Lean v4.36.0).

use lean_types::init::prelude::Name;
use slean_base::names;

/// The C++ `operator<<` rendering of a name (`display_name`).
pub(crate) fn name_to_string(n: &Name) -> String {
    lean_types::names::parts(n, |parts| names::text_in_cpp(parts.iter().copied()))
}
