//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Init/Tactics.lean` (Copyright Lean FRO,
//! Apache 2.0): the formatters of the builtin tactics.

use crate::fmt::common_formatters::{join_alt_pats, tactic_opt_config_items};
use crate::fmt::formatters::prelude::*;

/// `fmtWithLocationSuffix`
pub fn fmt_with_location_suffix(
    m: &mut FmtM<'_>,
    lhs: TaggedDoc,
    suffix: Option<Syntax>,
) -> R<TaggedDoc> {
    let suffix = fmt_opt(m, suffix)?;
    Ok(l::pseudo_application(
        &[lhs, suffix],
        l::PseudoApplicationFormat::default(),
    ))
}

/// `fmtNextLike`
pub fn fmt_next_like(
    m: &mut FmtM<'_>,
    next_tk: Syntax,
    args: &[Syntax],
    arrow_tk: Syntax,
    tac: Syntax,
) -> R<TaggedDoc> {
    let next_tk = fmt(m, next_tk)?;
    let args = fmt_array(m, args)?;
    let mut terms = vec![next_tk];
    terms.extend(args);
    let lhs = l::pseudo_application(&terms, l::PseudoApplicationFormat::default());
    let arrow_tk = fmt(m, arrow_tk)?;
    let tac = fmt(m, tac)?;
    Ok(l::assignment_declaration(lhs, arrow_tk, tac, false))
}

/// `fmtCaseDeclaration`: `args` are the `caseArg`s and their `|` separators.
pub fn fmt_case_declaration(
    m: &mut FmtM<'_>,
    case_tk: Syntax,
    args: &[Syntax],
    arrow_tk: Syntax,
    tac: Syntax,
) -> R<TaggedDoc> {
    let case_tk = fmt(m, case_tk)?;
    let args = fmt_tsep_array(m, args)?;
    let arrow_tk = fmt(m, arrow_tk)?;
    let tac = fmt(m, tac)?;
    let args = l::horizontal_or_vertical(&join_alt_pats(p::empty(), args), true);
    let lhs = l::prefix_operator(case_tk, args, l::PrefixOperatorFormat::WithSpacing);
    Ok(l::assignment_declaration(lhs, arrow_tk, tac, false))
}

/// `fmtExtractLetsLike`
pub fn fmt_extract_lets_like(
    m: &mut FmtM<'_>,
    extract_lets_tk: Syntax,
    cfg: Syntax,
    args: &[Syntax],
    loc: Option<Syntax>,
) -> R<TaggedDoc> {
    let extract_lets_tk = fmt(m, extract_lets_tk)?;
    let cfg_items = fmt_array(m, &tactic_opt_config_items(&cfg)?)?;
    let args = fmt_array(m, args)?;
    let mut terms = vec![extract_lets_tk];
    terms.extend(cfg_items);
    terms.extend(args);
    let extract_lets = l::pseudo_application(&terms, l::PseudoApplicationFormat::default());
    fmt_with_location_suffix(m, extract_lets, loc)
}

/// `fmtLiftLetsLike`
pub fn fmt_lift_lets_like(m: &mut FmtM<'_>, lift_lets_tk: Syntax, cfg: Syntax) -> R<TaggedDoc> {
    let lift_lets_tk = fmt(m, lift_lets_tk)?;
    let cfg = fmt_array(m, &tactic_opt_config_items(&cfg)?)?;
    let mut terms = vec![lift_lets_tk];
    terms.extend(cfg);
    Ok(l::pseudo_application(
        &terms,
        l::PseudoApplicationFormat::default(),
    ))
}
