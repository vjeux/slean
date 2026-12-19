//! Unit tests of `slean_lean::meta::whnf_memo`, moved from `src/meta/whnf_memo.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::{Nat, Obj, Value};
use lean_types::OptionApi as _;
use lean_types::expr_data::ExprDataApi as _;
use lean_types::init::meta_types::{NameGenerator, NameGeneratorApi as _};
use lean_types::lean::core_m::StateApi as _;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::lean::meta::basic::{ConfigWithKeyApi as _, ContextApi as _};
use lean_types::monad::MetaM;
use slean_lean::meta::basic::MetaOps as _;
use slean_lean::meta::whnf_memo::*;
use slean_leanobj::fx::FxHashMap as HashMap;
use slean_rt::containers::PersistentHashMapExt as _;
use std::cell::RefCell;

mod cost_table_tests {
    use super::*;

    /// spec 027 FR12: the cost table starts small, keeps what it was told while terms do not evict
    /// each other, and doubles (keeping its entries) once evictions pass half its slots, up to its
    /// largest size.
    #[test]
    fn the_cost_table_grows_with_evictions() {
        let len = || COSTS.with(|c| c.borrow().slots.len());
        assert_eq!(known_cost(7), None);
        note_cost(7, 70);
        assert_eq!(len(), MIN_COST_SLOTS);
        assert_eq!(known_cost(7), Some(70));
        // Terms landing on 7's slot evict each other: past half the slots, the table doubles.
        let colliding: Vec<u64> = (1..u64::MAX)
            .map(|k| 7 + k * MIN_COST_SLOTS as u64 * 64)
            .filter(|&d| cost_slot(d, MIN_COST_SLOTS) == cost_slot(7, MIN_COST_SLOTS))
            .take(MIN_COST_SLOTS / 2 + 2)
            .collect();
        for &d in &colliding {
            note_cost(d, 1);
        }
        assert!(len() > MIN_COST_SLOTS, "the table grew");
        let last = *colliding.last().unwrap();
        assert_eq!(known_cost(last), Some(1), "an entry kept across growth");
        for d in 0..(4 * MAX_COST_SLOTS as u64) {
            note_cost(d.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1, 2);
        }
        assert_eq!(len(), MAX_COST_SLOTS, "never past the largest size");
    }
}
