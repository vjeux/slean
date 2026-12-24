//! Whether an instance is the one that Lean's own library declares for `Nat` or `Int`, asked about Lean's objects: the
//! testers are `slean_meta_arena::inst_testers`' for both forms of a term.

use crate::meta::basic::MetaM;
use crate::meta::form::MetaObjects;
use lean_types::lean::expr::Expr;
use slean_leanobj::form::{Kept, Term};
pub use slean_meta_arena::inst_testers::{LibInst, int, nat};

/// `Structural.isInst… e`: whether `e` is `inst`, as the library writes it.
pub fn is_inst(m: &mut MetaM<'_>, inst: &LibInst, e: &Expr) -> bool {
    let mut kept = Kept::default();
    let f = &mut MetaObjects::new(&mut kept, m);
    slean_meta_arena::inst_testers::is_inst(f, inst, Term(e))
}
