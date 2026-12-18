//! Port of Lean v4.34.1's `src/Lean/Meta/Tactic/Grind/EMatchTheorem.lean`, the `[grind]`
//! attribute without a modifier: `mkEMatchTheoremAndSuggest` tries the modifiers in Lean's order,
//! keeps the theorems with distinct patterns (`save`, with their "Try this" suggestions) and
//! returns the first; `Extension.addEMatchAttrAndSuggest` adds it to the extension.
//!
//! Safe code over MetaM and lean-types views.

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::trace::TraceM;
use crate::grind::handles::Res;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::{Name, SourceInfo, Syntax, SyntaxApi, TSyntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::extension::{
    EMatchTheorem, EMatchTheoremApi, EMatchTheoremKind, Entry, EntryApi, SymbolPriorities,
};
use lean_types::lean::meta::try_this::{
    Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};

crate::name! {
    K_ATTR = "attr",
    K_GRIND = "Lean.Parser.Attr.grind",
    K_GRIND_BANG = "Lean.Parser.Attr.grind!",
    K_GRIND_PARAM = "Lean.Parser.Tactic.grindParam",
    K_GRIND_LEMMA = "Lean.Parser.Tactic.grindLemma",
    K_GRIND_LEMMA_MIN = "Lean.Parser.Tactic.grindLemmaMin",
    K_NULL = "null",
}

/// `SelectM`'s state.
#[derive(Default)]
struct SelectState {
    thms: Vec<EMatchTheorem>,
    suggestions: Vec<Suggestion>,
}

fn patterns_eq(a: &List<Expr>, b: &List<Expr>) -> bool {
    let (a, b): (Vec<&Expr>, Vec<&Expr>) = (a.iter().collect(), b.iter().collect());
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|(x, y)| slean_leanobj::expr_eq::expr_eqv(x, y))
}

fn ref_info(m: &mut MetaM<'_>) -> SourceInfo {
    let r = m.inner().ref_();
    slean_init::core_data::init::prelude::source_info_from_ref(&r, false)
}

fn node(info: &SourceInfo, kind: &Name, args: Vec<Syntax>) -> Syntax {
    Syntax::node(info.clone(), kind.clone(), LArray::from_vec(args))
}

fn atom(info: &SourceInfo, s: &str) -> Syntax {
    Syntax::atom(info.clone(), LString::new(s))
}

/// `save ref thm isParam minIndexable` (private): `thm` and its suggestion, unless a theorem with
/// the same patterns was already kept.
fn save(
    m: &mut MetaM<'_>,
    st: &mut SelectState,
    r: &Syntax,
    thm: EMatchTheorem,
    is_param: bool,
    min_indexable: bool,
) -> Res<()> {
    if !st
        .thms
        .iter()
        .all(|t| !patterns_eq(thm.patterns(), t.patterns()))
    {
        return Ok(());
    }
    let mut pats: Vec<String> = Vec::new();
    for p in thm.patterns().iter() {
        let md = m.add_message_context(crate::grind::emt_misc::pp_pattern(p))?;
        let ctx = m.inner().ctx().to_cold().clone();
        let n_ctx = lean_types::lean::message::NamingContext::mk(
            ctx.curr_namespace().clone(),
            ctx.open_decls().clone(),
        );
        let md = lean_types::lean::message::MessageData::with_naming_context(n_ctx, md);
        let f = crate::data::vocab::message_format::message_format(md, LOption::none());
        let s = slean_init::core_data::init::data::format::basic::pretty(
            f,
            &Nat::small(120),
            Nat::small(0),
            Nat::small(0),
        );
        pats.push(s.as_str().to_string());
    }
    let (open, close) = if is_param { ("", "") } else { ("[", "]") };
    let msg = format!("{close} for pattern: [{}]", pats.join(", "));
    let kind_stx = Syntax::from_obj(
        crate::grind::emt_misc::entry_ematch_theorem_kind_to_syntax(m.inner_mut(), thm.kind())?
            .into_obj(),
    );
    let info = ref_info(m);
    let suggestion = match (is_param, min_indexable) {
        (false, true) => SuggestionText::tsyntax(
            K_ATTR.get().clone(),
            tsyntax(node(
                &info,
                K_GRIND_BANG.get(),
                vec![
                    atom(&info, "grind!"),
                    node(&info, K_NULL.get(), vec![kind_stx]),
                ],
            )),
        ),
        (false, false) => SuggestionText::tsyntax(
            K_ATTR.get().clone(),
            tsyntax(node(
                &info,
                K_GRIND.get(),
                vec![
                    atom(&info, "grind"),
                    node(&info, K_NULL.get(), vec![kind_stx]),
                ],
            )),
        ),
        (true, true) => SuggestionText::tsyntax(
            K_GRIND_PARAM.get().clone(),
            tsyntax(node(
                &info,
                K_GRIND_PARAM.get(),
                vec![node(
                    &info,
                    K_GRIND_LEMMA_MIN.get(),
                    vec![
                        atom(&info, "!"),
                        node(&info, K_NULL.get(), vec![kind_stx]),
                        r.clone(),
                    ],
                )],
            )),
        ),
        (true, false) => SuggestionText::tsyntax(
            K_GRIND_PARAM.get().clone(),
            tsyntax(node(
                &info,
                K_GRIND_PARAM.get(),
                vec![node(
                    &info,
                    K_GRIND_LEMMA.get(),
                    vec![node(&info, K_NULL.get(), vec![kind_stx]), r.clone()],
                )],
            )),
        ),
    };
    st.thms.push(thm);
    st.suggestions.push(Suggestion::mk(
        suggestion,
        LOption::some(LString::new(open)),
        LOption::some(LString::new(&msg)),
        LOption::none(),
        LOption::none(),
        LOption::none(),
    ));
    Ok(())
}

fn tsyntax(s: Syntax) -> TSyntax {
    TSyntax::from_obj(s.into_obj())
}

/// `MinIndexableMode`.
#[derive(Clone, Copy)]
enum Mode {
    Yes,
    No,
    Both,
}

/// `kind` with its `gen` flag.
fn kind(k: u8, r#gen: bool) -> EMatchTheoremKind {
    use lean_types::lean::meta::tactic::grind::extension::EMatchTheoremKindApi;
    match k {
        0 => EMatchTheoremKind::eq_lhs(r#gen),
        1 => EMatchTheoremKind::eq_rhs(r#gen),
        5 => EMatchTheoremKind::bwd(r#gen),
        4 => EMatchTheoremKind::fwd(),
        6 => EMatchTheoremKind::left_right(),
        7 => EMatchTheoremKind::right_left(),
        _ => EMatchTheoremKind::default(r#gen),
    }
}

/// `mkEMatchTheoremAndSuggest.tryModifier thmKind minIndexable`: the theorems the modifier
/// produces, kept by `save`; a failure (other than a runtime exception) skips the modifier.
#[allow(clippy::too_many_arguments)]
fn try_modifier(
    m: &mut MetaM<'_>,
    st: &mut SelectState,
    r: &Syntax,
    decl_name: &Name,
    prios: &SymbolPriorities,
    is_param: bool,
    thm_kind: EMatchTheoremKind,
    mode: Mode,
) -> Res<()> {
    let go = |m: &mut MetaM<'_>, st: &mut SelectState| -> Res<()> {
        let mk = |m: &mut MetaM<'_>, min: bool| {
            crate::grind::emt_eq::mk_ematch_theorem_for_decl(
                m,
                decl_name.clone(),
                thm_kind.clone(),
                prios.clone(),
                false,
                min,
            )
        };
        match mode {
            Mode::Yes => {
                let thm = mk(m, true)?;
                save(m, st, r, thm, is_param, true)
            }
            Mode::No => {
                let thm = mk(m, false)?;
                save(m, st, r, thm, is_param, false)
            }
            Mode::Both => {
                let thm1 = mk(m, true)?;
                let thm2 = mk(m, false)?;
                if patterns_eq(thm1.patterns(), thm2.patterns()) {
                    save(m, st, r, thm2, is_param, false)
                } else {
                    save(m, st, r, thm1, is_param, true)?;
                    save(m, st, r, thm2, is_param, false)
                }
            }
        }
    };
    match go(m, st) {
        Ok(()) => Ok(()),
        Err(e) if crate::core::rt::trace::is_uncatchable(&e) => Err(e),
        Err(_) => Ok(()),
    }
}

/// `mkEMatchTheoremAndSuggest ref declName prios minIndexable isParam`: the first theorem the
/// modifiers produce, with "Try this" suggestions for the distinct patterns (for a parameter only
/// under `grind.param.codeAction`).
#[lean_obj::lean_export("Lean.Meta.Grind.mkEMatchTheoremAndSuggest", boxed)]
pub fn mk_ematch_theorem_and_suggest(
    m: &mut MetaM<'_>,
    r: Syntax,
    decl_name: Name,
    prios: SymbolPriorities,
    min_indexable: bool,
    is_param: bool,
) -> Res<EMatchTheorem> {
    let mut st = SelectState::default();
    let st = &mut st;
    let mut t = |m: &mut MetaM<'_>, st: &mut SelectState, k: EMatchTheoremKind, mode: Mode| {
        try_modifier(m, st, &r, &decl_name, &prios, is_param, k, mode)
    };
    let search_core = |m: &mut MetaM<'_>,
                       st: &mut SelectState,
                       t: &mut dyn FnMut(
        &mut MetaM<'_>,
        &mut SelectState,
        EMatchTheoremKind,
        Mode,
    ) -> Res<()>,
                       mode: Mode|
     -> Res<()> {
        t(m, st, kind(8, false), mode)?;
        t(m, st, kind(5, false), mode)?;
        t(m, st, kind(4, false), mode)?;
        t(m, st, kind(7, false), mode)?;
        t(m, st, kind(6, false), mode)
    };
    if min_indexable {
        search_core(m, st, &mut t, Mode::Yes)?;
    } else if is_param {
        search_core(m, st, &mut t, Mode::Both)?;
        t(m, st, kind(0, false), Mode::No)?;
        t(m, st, kind(1, false), Mode::No)?;
    } else {
        t(m, st, kind(0, false), Mode::No)?;
        t(m, st, kind(1, false), Mode::No)?;
        search_core(m, st, &mut t, Mode::No)?;
        search_core(m, st, &mut t, Mode::Yes)?;
    }
    if st.thms.is_empty() {
        let msg = crate::core::rt::message::of_str(
            "invalid `grind` theorem, failed to find an usable pattern using different modifiers",
        );
        let rr = m.inner().ref_();
        let msg = m.add_message_context(msg)?;
        return Err(Exception::error(rr, msg));
    }
    let opts = m.inner().ctx().to_cold().options().clone();
    let code_action = {
        use lean_types::lean::data::options::OptionApi;
        let o = crate::lean_globals::lean::meta::tactic::grind::e_match_theorem::CODE_ACTION.get();
        crate::data::data::options::option_get_bool(opts, o.name().clone(), o.def_value().get())
    };
    if !is_param || code_action {
        let core = m.inner_mut();
        if st.suggestions.len() == 1 {
            crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
                core,
                r.clone(),
                st.suggestions[0].clone(),
                LOption::none(),
                LString::new("Try this:"),
                LOption::none(),
                lean_types::lean::meta::hint::DiffGranularity::None,
                crate::core::rt::message::of_format(
                    lean_types::init::data::format::basic::Format::nil(),
                ),
            )?;
        } else {
            crate::tactic_meta::meta::tactic::try_this::exports::add_suggestions(
                core,
                r.clone(),
                LArray::from_vec(st.suggestions.clone()),
                LOption::none(),
                LString::new("Try these:"),
                &LOption::none(),
                LOption::none(),
                lean_types::lean::meta::hint::DiffGranularity::None,
                crate::core::rt::message::of_format(
                    lean_types::init::data::format::basic::Format::nil(),
                ),
            )?;
        }
    }
    Ok(st.thms[0].clone())
}

/// `Extension.addEMatchAttrAndSuggest ext ref declName attrKind prios minIndexable showInfo
/// isParam`: a definition by its equations; a theorem through the old pattern inference under
/// `backward.grind.inferPattern`, else through `mkEMatchTheoremAndSuggest`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.Grind.Extension.addEMatchAttrAndSuggest", boxed, repr(x3 = u8))]
pub fn extension_add_ematch_attr_and_suggest(
    m: &mut MetaM<'_>,
    ext: lean_obj::Obj,
    r: Syntax,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
    prios: SymbolPriorities,
    min_indexable: bool,
    show_info: bool,
    is_param: bool,
) -> Res<()> {
    use lean_types::lean::declaration::ConstantInfoView;
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let env = m.inner().env().clone();
    let is_ctor_or_axiom = matches!(
        info.view(),
        ConstantInfoView::CtorInfo { .. } | ConstantInfoView::AxiomInfo { .. }
    );
    if !crate::core::original_const_kind::was_originally_theorem(env, decl_name.clone())
        && !is_ctor_or_axiom
    {
        crate::grind::emt_misc::ensure_no_min_indexable(m, min_indexable)?;
        crate::grind::e_match_theorem::add_grind_eq_attr(
            m,
            ext,
            decl_name,
            attr_kind,
            &kind(8, false),
            true,
            show_info,
        )?;
        return Ok(());
    }
    let opts = m.inner().ctx().to_cold().options().clone();
    let infer = {
        use lean_types::lean::data::options::OptionApi;
        let o =
            crate::lean_globals::lean::meta::tactic::grind::e_match_theorem::INFER_PATTERN.get();
        crate::data::data::options::option_get_bool(opts, o.name().clone(), o.def_value().get())
    };
    if infer {
        return crate::grind::e_match_theorem::extension_add_e_match_attr(
            m,
            ext,
            decl_name,
            attr_kind,
            kind(8, false),
            prios,
            show_info,
            min_indexable,
        );
    }
    let thm = mk_ematch_theorem_and_suggest(m, r, decl_name, prios, min_indexable, is_param)?;
    crate::grind::handles::scoped_env_extension_add(
        m,
        &ext,
        Entry::ematch(thm).into_obj(),
        attr_kind,
    )?;
    Ok(())
}
