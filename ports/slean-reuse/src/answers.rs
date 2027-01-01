//! spec 043 FR41: what `realizeConst` says.

use lean_obj::{Obj, Value};
use lean_types::prelude::*;
use slean_lean::reuse::beside::is_silent;

/// Whether what `realizeConst` answers says nothing: no message, no trace and no error, and neither does any of its tasks, for which this waits.
pub(crate) fn says_nothing(answer: &Obj) -> bool {
    use lean_types::lean::meta::basic::{RealizeConstantResult, RealizeConstantResultApi as _};
    let both = lean_types::Prod::<Obj, Obj>::cast_ref(answer);
    let result = RealizeConstantResult::cast_ref(both.snd());
    result.error_q().get().is_none() && result.snap_q().get().is_none_or(is_silent)
}

/// Such an answer.
pub(crate) fn nothing_said() -> Obj {
    use lean_types::lean::meta::basic::{RealizeConstantResult, RealizeConstantResultApi as _};
    let none = RealizeConstantResult::mk(lean_types::Option::none(), lean_types::Option::none());
    slean_init::system::init::dynamic::mk_impl(
        ::lean_obj::retype(
            slean_lean::lean_globals::lean::meta::basic::INST_TYPE_NAME_REALIZE_CONSTANT_RESULT
                .get()
                .clone(),
        ),
        ::lean_obj::retype(none),
    )
}
