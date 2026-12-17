//! Unit tests of `slean_lean::sym::bv_decide::external_in_process`: its search is registered by the
//! binary (slean-driver), not a dependency on CaDiCaL (spec 004 FR37).

use slean_lean::sym::bv_decide::external_in_process::{Outcome, enabled, set_search};

/// spec 004 FR37: with no registered search (this test binary links no CaDiCaL) `satQuery` runs the
/// bundled binary, as Lean does; once a search is registered it runs in process (positive control).
#[test]
fn the_in_process_search_runs_once_registered() {
    assert!(!enabled());
    fn search(
        _args: &[String],
        _dimacs: &[u8],
        _budget_ms: u64,
        _cancelled: &mut dyn FnMut() -> bool,
    ) -> Option<(Outcome, Vec<u8>)> {
        None
    }
    set_search(search);
    assert!(enabled());
}
