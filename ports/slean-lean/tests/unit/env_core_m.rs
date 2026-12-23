//! Unit tests of `slean_lean::env::core_m`.

use lean_obj::LString;
use lean_types::init::prelude::{Name, NameApi as _};
use slean_lean::data::data::options;
use slean_lean::env::core_m::option_flags_of_options;

/// `OptionFlags`' `backward.isDefEq.respectTransparency.instanceSearchTypes` bit.
const INSTANCE_SEARCH_TYPES: u16 = 0x004;

/// spec 036 FR1: this branch is Lean v4.33.1, which has no
/// `backward.isDefEq.respectTransparency.instanceSearchTypes` (lean4#9077's instance-typed
/// assignment check came with v4.35): whatever the options, its flag is off, and the other
/// definitional-equality flags keep their defaults.
#[test]
fn instance_search_types_is_off_on_this_release() {
    let empty = options::empty();
    let flags = option_flags_of_options(&empty);
    assert_eq!(flags & INSTANCE_SEARCH_TYPES, 0);
    assert_eq!(flags & 0x1ff, 0x1fb);
    let set = options::set_bool(
        options::empty(),
        ["pp", "all"]
            .iter()
            .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c))),
        true,
    );
    let flags = option_flags_of_options(&set);
    assert_eq!(flags & INSTANCE_SEARCH_TYPES, 0);
    assert_eq!(flags & 0x1ff, 0x1fb);
}
