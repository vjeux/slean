//! Unit tests of `slean_lean::server::server::watchdog`.

use lean_obj::{LArray, LString};
use lean_types::lean::data::lsp::internal::{LeanModuleQuery, LeanModuleQueryApi};
use lean_types::prelude::*;
use slean_lean::server::server::watchdog::match_against_query_match_decl_q;
use slean_rt as _;

/// spec 042 FR9: a module query keeps a declaration whose fuzzy score passes
/// `fuzzyMatchScoreWithThreshold?`'s default threshold, 0.1, as stock Lean's watchdog does:
/// `List.map` scores 0.164 against `Lean.Compiler.LCNF.DetectState.groundMap` (kept; slean once
/// asked for 0.2, `fuzzyMatch`'s threshold), nothing against `zzz` (dropped).
#[test]
fn module_queries_keep_matches_above_lean_s_default_threshold() {
    let query = LeanModuleQuery::mk(LString::new("List.map"), LArray::new());
    let decl = <lean_types::init::prelude::Name as lean_types::init::prelude::NameApi>::anonymous();
    let kept = match_against_query_match_decl_q(
        &query,
        decl.clone(),
        &LString::new("Lean.Compiler.LCNF.DetectState.groundMap"),
    );
    assert!(kept.get().is_some(), "a score of 0.164 is a match");
    let dropped = match_against_query_match_decl_q(&query, decl, &LString::new("zzz"));
    assert!(dropped.get().is_none());
}
