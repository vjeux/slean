//! Unit tests of `slean_lean::elab::linter::info_summary`, moved from `src/elab/linter/info_summary.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{LeanLazy, Obj, Value as _};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::elab::info_tree::types::{
    CustomInfoApi as _, InfoTree, InfoTreeView, InfoView, PartialContextInfoView, TermInfoApi as _,
};
use lean_types::lean::expr::ExprView;
use slean_lean::core::rt::names::name;
use slean_lean::elab::linter::info_summary::*;
use slean_rt::containers::persistent_array::PersistentArrayExt as _;
use std::cell::RefCell;
use std::rc::Rc;

mod tests {
    /// spec 023 FR8: `next_linter_epoch` advances monotonically on each `run_linters` entry so
    /// cached `CommandInfoSummary` entries from an earlier command can never collide with a new
    /// command even if the allocator reuses the `PersistentArray` address.
    #[test]
    fn linter_epoch_advances_monotonically() {
        let e0 = slean_lean::elab::info_tree::batch::current_linter_epoch();
        let e1 = slean_lean::elab::info_tree::batch::next_linter_epoch();
        let e2 = slean_lean::elab::info_tree::batch::next_linter_epoch();
        assert_eq!(e1, e0.wrapping_add(1));
        assert_eq!(e2, e1.wrapping_add(1));
        assert_eq!(
            slean_lean::elab::info_tree::batch::current_linter_epoch(),
            e2
        );
    }
}
