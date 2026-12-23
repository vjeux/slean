//! `acLt` (`src/Lean/Meta/ACLt.lean`) on Lean's terms, for compiled code that calls it by name: `slean`'s one
//! `acLt` is `slean_meta_arena::ac_lt`.

use crate::core::rt::views::*;
use crate::meta::basic::MetaM;
use crate::meta::form::MetaObjects;
use crate::meta::imports::MetaResult;
use lean_types::lean::meta::ac_lt::ReduceMode as LReduceMode;
use slean_leanobj::form::{Kept, Term};
use slean_meta_arena::ac_lt::ReduceMode;

/// `acLt a b mode`
#[lean_obj::lean_export("Lean.Meta.acLt", boxed, repr(x2 = u8))]
pub fn ac_lt(m: &mut MetaM<'_>, a: Expr, b: Expr, mode: LReduceMode) -> MetaResult<bool> {
    let mode = match mode {
        LReduceMode::Reduce => ReduceMode::Reduce,
        LReduceMode::ReduceSimpleOnly => ReduceMode::ReduceSimpleOnly,
        LReduceMode::None => ReduceMode::None,
    };
    let mut kept = Kept::default();
    let mut m = MetaObjects::new(&mut kept, m);
    slean_meta_arena::ac_lt::ac_lt(&mut m, Term(&a), Term(&b), mode)
}
