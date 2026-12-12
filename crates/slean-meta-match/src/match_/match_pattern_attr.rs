//! `Lean.Meta.Match.MatchPatternAttr` (`Lean/Meta/Match/MatchPatternAttr.lean`): the
//! `@[match_pattern]` attribute (registered by compiled code).

use lean_types::init::prelude::Name;
use lean_types::lean::environment::LeanEnvironment;

/// `hasMatchPatternAttribute env n`.
pub fn has_match_pattern_attribute(env: &LeanEnvironment, n: &Name) -> bool {
    let attr = lean_calls::lean::meta::r#match::match_pattern_attr::MATCH_PATTERN_ATTR.get();
    lean_calls::lean::attributes::has_tag(attr, env.clone(), n.clone())
}

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn has_match_pattern_attribute(env: LeanEnvironment, n: Name) -> bool {
        super::has_match_pattern_attribute(&env, &n)
    }
}
