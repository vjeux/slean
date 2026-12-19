//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Anchor.lean` (Copyright Amazon.com, Inc.
//! or its affiliates, Apache 2.0): anchors (`#a5b3`) elaborated to `AnchorRef`s.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::trace::TraceM;
use crate::m;
use crate::tactic_meta::grind_elab::runtime::Res;
use lean_types::init::prelude::TSyntax;
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::meta::tactic::grind::types::{AnchorRef, AnchorRefApi};
use lean_types::monad::CoreM;

/// `elabAnchorRef anchor`: the anchor's digit count and value, which must fit in 64 bits.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.elabAnchorRef", boxed)]
pub fn elab_anchor_ref(c: &mut CoreM<'_>, anchor: &TSyntax) -> Res<AnchorRef> {
    let num_digits = slean_init::core_data::init::meta::defs::tsyntax_get_hex_num_size(anchor);
    let val = slean_init::core_data::init::meta::defs::tsyntax_get_hex_num_val(anchor);
    let Some(prefix) = val.to_u64() else {
        // `val ≥ UInt64.size`: `throwError` at `CoreM`.
        let r = c.ref_();
        let msg = TraceM::add_message_context(c, m!("invalid anchor, value is too big"))?;
        return Err(Exception::error(r, msg));
    };
    Ok(AnchorRef::mk(num_digits, prefix))
}
