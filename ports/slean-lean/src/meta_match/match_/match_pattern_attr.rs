//! `Lean.Meta.Match.MatchPatternAttr` (`Lean/Meta/Match/MatchPatternAttr.lean`): the
//! `@[match_pattern]` attribute (registered by compiled code).

use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;

/// `hasMatchPatternAttribute env n`.
#[lean_obj::lean_export("Lean.hasMatchPatternAttribute", lends = [0, 1], boxed)]
pub fn has_match_pattern_attribute(env: &LeanEnvironment, n: &Name) -> bool {
    let attr =
        crate::lean_globals::lean::meta::r#match::match_pattern_attr::MATCH_PATTERN_ATTR.get();
    crate::env::attributes::has_tag(attr, env.clone(), n.clone())
}
