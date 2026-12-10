//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/Param.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `grind` parameters: the `Params` updates for `cases`, `funCC`,
//! E-matching and injectivity theorems, modifiers, E-matching theorems and facts from
//! declarations, anchors, and the `only` theorem filter.
//!
//! Stay Lean's: `warnRedundantEMatchArg` (it logs a warning at `MetaM`), `processTermParam`,
//! `processParam`, `elabGrindParams` and `getPreservedParams` (they resolve local names through
//! `TermElabM`'s generic instances), and `withParams`.
//!
//! Safe code over lean-types handles; entries from export!.

use crate::runtime::Res;
use lean_containers::PersistentArrayExt;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::containers::ListView;
use lean_types::init::prelude::{ExceptView, Name, Syntax, TSyntax};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::declaration::ConstantValApi;
use lean_types::lean::environment::{AsyncConstantInfo, AsyncConstantInfoApi, ConstantKind};
use lean_types::lean::exception::{Exception, ExceptionApi};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::meta::tactic::grind::attr::AttrKind;
use lean_types::lean::meta::tactic::grind::extension::{
    EMatchTheorem, EMatchTheoremApi, EMatchTheoremKind, EMatchTheoremKindApi,
    EMatchTheoremKindView, ExtensionState, ExtensionStateApi, SymbolPriorities,
};
use lean_types::lean::meta::tactic::grind::main::{Params, ParamsApi};
use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginApi};
use lean_types::monad::{CoreM, GrindM, MetaM};
use lean_types::prelude::*;
use slean_core::m;
use slean_core::rt::core_m::CoreOps;
use slean_core::rt::trace::TraceM;
use slean_sym::name;

name! {
    GRIND_MOD = "Lean.Parser.Attr.grindMod",
    INFER_PATTERN = "backward.grind.inferPattern",
}

/// `Array.modify 0 f` on the extension states.
fn modify_ext0(params: Params, f: impl FnOnce(ExtensionState) -> ExtensionState) -> Params {
    let exts = params.extensions().clone();
    if exts.len() == 0 {
        return params;
    }
    let mut exts = exts;
    {
        let mut a = exts.make_mut();
        let e = a.take(0);
        a.set(0, f(e));
    }
    params.with_extensions(exts)
}

/// `throwError msg` at `CoreM` (the partial message context).
fn throw_error_core<T>(c: &mut CoreM<'_>, msg: lean_types::lean::message::MessageData) -> Res<T> {
    let r = c.ref_();
    let msg = TraceM::add_message_context(c, msg)?;
    Err(Exception::error(r, msg))
}

/// `throwError msg` at `MetaM`.
fn throw_error_meta<T>(m: &mut MetaM<'_>, msg: lean_types::lean::message::MessageData) -> Res<T> {
    slean_tactic::meta::tactic::util::throw_error(m, msg)
}

/// `Params.insertCasesTypes params declName eager`.
pub fn params_insert_cases_types(params: Params, decl_name: Name, eager: bool) -> Params {
    modify_ext0(params, move |ext| {
        let ct = lean_calls::lean::meta::tactic::grind::extension::cases_types_insert(
            ext.cases_types().clone(),
            decl_name,
            eager,
        );
        ext.with_cases_types(ct)
    })
}

/// `Params.eraseCasesTypes params declName`: fails unless some extension marks `declName`.
pub fn params_erase_cases_types(c: &mut CoreM<'_>, params: Params, decl_name: Name) -> Res<Params> {
    let marked = params.extensions().iter().any(|ext| {
        lean_calls::lean::meta::tactic::grind::cases::contains(ext.cases_types(), &decl_name)
    });
    if !marked {
        return lean_calls::lean::meta::tactic::grind::extension::throw_not_marked_with_grind_attribute(
            c, decl_name,
        );
    }
    Ok(modify_ext0(params, move |ext| {
        let ct = lean_calls::lean::meta::tactic::grind::cases::erase(
            ext.cases_types().clone(),
            &decl_name,
        );
        ext.with_cases_types(ct)
    }))
}

/// `Params.insertFunCC params declName`.
pub fn params_insert_fun_cc(params: Params, decl_name: Name) -> Params {
    modify_ext0(params, move |ext| {
        let s = lean_calls::lean::data::name_map::basic::name_set_insert(
            ext.fun_cc().clone(),
            decl_name,
        );
        ext.with_fun_cc(s)
    })
}

/// `Params.containsEMatch params declName`.
pub fn params_contains_e_match(params: &Params, decl_name: Name) -> bool {
    let o = Origin::decl(decl_name);
    params
        .extensions()
        .iter()
        .any(|ext| lean_calls::lean::meta::tactic::grind::theorems::contains(ext.ematch(), &o))
}

/// `Params.isInjectiveTheorem params declName`.
pub fn params_is_injective_theorem(params: &Params, decl_name: Name) -> bool {
    let o = Origin::decl(decl_name);
    params
        .extensions()
        .iter()
        .any(|ext| lean_calls::lean::meta::tactic::grind::theorems::contains(ext.inj(), &o))
}

/// `Params.eraseEMatchCore params declName`.
pub fn params_erase_e_match_core(params: Params, decl_name: Name) -> Params {
    modify_ext0(params, move |ext| {
        let s = lean_calls::lean::meta::tactic::grind::theorems::erase(
            ext.ematch().clone(),
            Origin::decl(decl_name),
        );
        ext.with_ematch(s)
    })
}

/// `Params.eraseEMatch params declName`: a definition's equation theorems, or the theorem, which
/// must be marked.
pub fn params_erase_e_match(m: &mut MetaM<'_>, params: Params, decl_name: Name) -> Res<Params> {
    let env = m.inner().env();
    if !lean_calls::lean::original_const_kind::was_originally_theorem(env, decl_name.clone()) {
        match lean_calls::lean::meta::eqns::get_eqns_for_q(m, decl_name.clone())?.get().cloned() {
            Some(eqns) => {
                if !eqns.iter().all(|eqn| params_contains_e_match(&params, eqn.clone())) {
                    return lean_calls::lean::meta::tactic::grind::extension::throw_not_marked_with_grind_attribute(
                        m.inner_mut(),
                        decl_name,
                    );
                }
                Ok(eqns
                    .iter()
                    .fold(params, |p, eqn| params_erase_e_match_core(p, eqn.clone())))
            }
            None => lean_calls::lean::meta::tactic::grind::extension::throw_not_marked_with_grind_attribute(
                m.inner_mut(),
                decl_name,
            ),
        }
    } else {
        if !params_contains_e_match(&params, decl_name.clone()) {
            return lean_calls::lean::meta::tactic::grind::extension::throw_not_marked_with_grind_attribute(
                m.inner_mut(),
                decl_name,
            );
        }
        Ok(params_erase_e_match_core(params, decl_name))
    }
}

/// `Params.eraseInj params declName`.
pub fn params_erase_inj(params: Params, decl_name: Name) -> Params {
    modify_ext0(params, move |ext| {
        let s = lean_calls::lean::meta::tactic::grind::theorems::erase(
            ext.inj().clone(),
            Origin::decl(decl_name),
        );
        ext.with_inj(s)
    })
}

/// `xs ++ ys` for lists.
fn list_append<T: Value + Clone>(
    xs: lean_types::List<T>,
    ys: &lean_types::List<T>,
) -> lean_types::List<T> {
    let v: Vec<T> = xs.iter().cloned().chain(ys.iter().cloned()).collect();
    lean_types::List::from_vec(v)
}

/// `ExtensionStateArray.getKindsFor s origin`: the kinds every extension gives `origin`.
pub fn extension_state_array_get_kinds_for(
    s: &LArray<ExtensionState>,
    origin: &Origin,
) -> lean_types::List<EMatchTheoremKind> {
    let mut result = lean_types::List::nil();
    for ext in s.iter() {
        let ks = lean_calls::lean::meta::tactic::grind::e_match_theorem::get_kinds_for(
            ext.ematch(),
            origin,
        );
        if !matches!(ks.view(), ListView::Nil) {
            result = list_append(result, &ks);
        }
    }
    result
}

/// `ExtensionStateArray.find s origin`: the theorems every extension has for `origin`.
pub fn extension_state_array_find(
    s: &LArray<ExtensionState>,
    origin: &Origin,
) -> lean_types::List<EMatchTheorem> {
    let mut r = lean_types::List::nil();
    for ext in s.iter() {
        let thms =
            lean_calls::lean::meta::tactic::grind::theorems::theorems_find(ext.ematch(), origin);
        if !matches!(thms.view(), ListView::Nil) {
            r = list_append(r, &thms);
        }
    }
    r
}

/// `parseModifier s`: a modifier string parsed as `Lean.Parser.Attr.grindMod`.
pub fn parse_modifier(c: &mut CoreM<'_>, s: LString) -> Res<AttrKind> {
    let env = c.env();
    let stx = lean_calls::lean::parser::extension::run_parser_category(
        env,
        GRIND_MOD.get().clone(),
        s.clone(),
        LString::new("<input>"),
    );
    match stx.view() {
        ExceptView::Ok { a0 } => {
            let stx = Syntax::from_obj(a0.clone().into_obj());
            lean_calls::lean::meta::tactic::grind::attr::get_attr_kind_core(c, stx)
        }
        _ => throw_error_core(
            c,
            m!(
                "unexpected modifier ",
                slean_tactic::calls::string_to_message_data(s.as_str())
            ),
        ),
    }
}

/// `ensureNoMinIndexable minIndexable`.
pub fn ensure_no_min_indexable(m: &mut MetaM<'_>, min_indexable: bool) -> Res<()> {
    if min_indexable {
        return throw_error_meta(m, m!("redundant modifier `!` in `grind` parameter"));
    }
    Ok(())
}

/// `getAsyncConstInfo declName` at `MetaM`.
fn get_async_const_info(m: &mut MetaM<'_>, decl_name: Name) -> Res<AsyncConstantInfo> {
    let env = m.inner().env();
    match lean_calls::lean::environment::find_async_q(env, decl_name.clone(), false).get() {
        Some(info) => Ok(info.clone()),
        None => slean_meta::imports::throw_unknown_constant(m, decl_name),
    }
}

/// `params.extra.push thm`.
fn push_extra(params: Params, thm: EMatchTheorem) -> Params {
    let extra = PersistentArray::<EMatchTheorem>::from_obj(params.extra().clone()).push(thm);
    params.with_extra(extra.into_obj())
}

/// `params.extensions.containsWithSamePatterns thm.origin thm.patterns thm.cnstrs`.
fn contains_with_same_patterns(params: &Params, thm: &EMatchTheorem) -> bool {
    lean_calls::lean::meta::tactic::grind::e_match_theorem::extension_state_array_contains_with_same_patterns(
        params.extensions(),
        thm.origin(),
        thm.patterns(),
        thm.cnstrs(),
    )
}

/// `.ofConstName declName`.
fn of_const_name(n: &Name) -> lean_types::lean::message::MessageData {
    lean_calls::lean::message::of_const_name(n.clone(), false)
}

/// `addEMatchTheorem params id declName kind minIndexable suggest warn`: the declaration's
/// E-matching theorems (equation theorems for a definition) added as extra theorems.
#[allow(clippy::too_many_arguments)]
pub fn add_e_match_theorem(
    m: &mut MetaM<'_>,
    params: Params,
    id: TSyntax,
    decl_name: Name,
    kind: EMatchTheoremKind,
    min_indexable: bool,
    suggest: bool,
    warn: bool,
) -> Res<Params> {
    let info = get_async_const_info(m, decl_name.clone())?;
    let prios: SymbolPriorities = params.sym_prios().clone();
    match info.kind() {
        ConstantKind::Thm | ConstantKind::Axiom | ConstantKind::Ctor => match kind.view() {
            EMatchTheoremKindView::EqBoth { r#gen } => {
                ensure_no_min_indexable(m, min_indexable)?;
                let thm1 = lean_calls::lean::meta::tactic::grind::e_match_theorem::mk_e_match_theorem_for_decl(
                    m,
                    decl_name.clone(),
                    EMatchTheoremKind::eq_lhs(r#gen),
                    prios.clone(),
                    false,
                    false,
                )?;
                let thm2 = lean_calls::lean::meta::tactic::grind::e_match_theorem::mk_e_match_theorem_for_decl(
                    m,
                    decl_name.clone(),
                    EMatchTheoremKind::eq_rhs(r#gen),
                    prios,
                    false,
                    false,
                )?;
                if warn
                    && contains_with_same_patterns(&params, &thm1)
                    && contains_with_same_patterns(&params, &thm2)
                {
                    lean_calls::lean::elab::tactic::grind::param::warn_redundant_e_match_arg(
                        m,
                        params.extensions(),
                        decl_name,
                    )?;
                }
                Ok(push_extra(push_extra(params, thm1), thm2))
            }
            v => {
                if matches!(
                    v,
                    EMatchTheoremKindView::EqLhs { .. } | EMatchTheoremKindView::EqRhs { .. }
                ) {
                    ensure_no_min_indexable(m, min_indexable)?;
                }
                let infer_pattern = slean_core::rt::options::get_bool(
                    m.inner().ctx().to_cold().options(),
                    INFER_PATTERN.get(),
                    false,
                );
                let thm = if suggest && !infer_pattern {
                    lean_calls::lean::meta::tactic::grind::e_match_theorem::mk_e_match_theorem_and_suggest(
                        m,
                        Syntax::from_obj(id.into_obj()),
                        decl_name.clone(),
                        prios,
                        min_indexable,
                        true,
                    )?
                } else {
                    lean_calls::lean::meta::tactic::grind::e_match_theorem::mk_e_match_theorem_for_decl(
                        m,
                        decl_name.clone(),
                        kind.clone(),
                        prios,
                        false,
                        min_indexable,
                    )?
                };
                if warn && contains_with_same_patterns(&params, &thm) {
                    lean_calls::lean::elab::tactic::grind::param::warn_redundant_e_match_arg(
                        m,
                        params.extensions(),
                        decl_name,
                    )?;
                }
                Ok(push_extra(params, thm))
            }
        },
        ConstantKind::Defn => {
            let env = m.inner().env();
            if lean_calls::lean::reducibility_attrs::get_reducibility_status_core(
                env,
                decl_name.clone(),
            ) == 0
            {
                return throw_error_meta(
                    m,
                    m!(
                        "`",
                        of_const_name(&decl_name),
                        "` is a reducible definition, `grind` automatically unfolds them"
                    ),
                );
            }
            let is_eq_lhs = matches!(kind.view(), EMatchTheoremKindView::EqLhs { .. });
            let is_default = matches!(kind.view(), EMatchTheoremKindView::Default { .. });
            if !is_eq_lhs && !is_default {
                return throw_error_meta(
                    m,
                    m!(
                        "invalid `grind` parameter, `",
                        of_const_name(&decl_name),
                        "` is a definition, the only acceptable (and redundant) modifier is '='"
                    ),
                );
            }
            ensure_no_min_indexable(m, min_indexable)?;
            let Some(thms) = lean_calls::lean::meta::tactic::grind::e_match_theorem::mk_e_match_eq_theorems_for_def_q(
                m,
                decl_name.clone(),
                false,
            )?
            .get()
            .cloned() else {
                return throw_error_meta(
                    m,
                    m!(
                        "failed to generate equation theorems for `",
                        of_const_name(&decl_name),
                        "`"
                    ),
                );
            };
            // `params.extra ++ thms.toPArray'`: the theorems pushed in order (`append` keeps the
            // array built from them when `extra` is empty, which is the same value).
            let extra = PersistentArray::<EMatchTheorem>::from_obj(params.extra().clone());
            let extra = if PersistentArrayExt::size(&extra) == 0 {
                thms.iter()
                    .fold(PersistentArray::<EMatchTheorem>::empty(), |p, t| {
                        p.push(t.clone())
                    })
            } else {
                thms.iter().fold(extra, |p, t| p.push(t.clone()))
            };
            Ok(params.with_extra(extra.into_obj()))
        }
        _ => throw_error_meta(
            m,
            m!(
                "invalid `grind` parameter, `",
                of_const_name(&decl_name),
                "` is not a theorem, definition, or inductive type"
            ),
        ),
    }
}

/// `isFactDecl declName symPrios`: a universe-monomorphic theorem, axiom or constructor whose
/// statement is a non-`∀` proposition that cannot be E-matched.
pub fn is_fact_decl(m: &mut MetaM<'_>, decl_name: Name, sym_prios: SymbolPriorities) -> Res<bool> {
    let info = get_async_const_info(m, decl_name.clone())?;
    if !matches!(
        info.kind(),
        ConstantKind::Thm | ConstantKind::Axiom | ConstantKind::Ctor
    ) {
        return Ok(false);
    }
    let cv = lean_calls::lean::environment::to_constant_val(info);
    let ty = cv.r#type().clone();
    if !matches!(cv.level_params().view(), ListView::Nil) {
        return Ok(false);
    }
    // `(return !(← whnfR type).isForall) <&&> isProp type`
    let w = lean_calls::lean::meta::basic::whnf_r(m, ty.clone())?;
    if matches!(w.view(), ExprView::ForallE { .. }) {
        return Ok(false);
    }
    if !lean_calls::lean::meta::infer_type::is_prop(m, ty)? {
        return Ok(false);
    }
    let thm =
        lean_calls::lean::meta::tactic::grind::e_match_theorem::mk_e_match_theorem_with_kind_q(
            m,
            Origin::decl(decl_name.clone()),
            LArray::new(),
            Expr::r#const(decl_name, lean_types::List::nil()),
            EMatchTheoremKind::default(false),
            sym_prios,
            true,
            false,
            false,
        )?;
    Ok(thm.get().is_none())
}

/// `addFact params declName minIndexable`.
pub fn add_fact(
    m: &mut MetaM<'_>,
    params: Params,
    decl_name: Name,
    min_indexable: bool,
) -> Res<Params> {
    ensure_no_min_indexable(m, min_indexable)?;
    let facts = PersistentArray::<Expr>::from_obj(params.extra_facts().clone())
        .push(Expr::r#const(decl_name, lean_types::List::nil()));
    Ok(params.with_extra_facts(facts.into_obj()))
}

/// `processAnchor params val`.
pub fn process_anchor(c: &mut CoreM<'_>, params: Params, val: &TSyntax) -> Res<Params> {
    let refs = params
        .anchor_refs_q()
        .get()
        .cloned()
        .unwrap_or_else(LArray::new);
    let r = crate::anchor::elab_anchor_ref(c, val)?;
    let refs = refs.push(r);
    Ok(params.with_anchor_refs_q(lean_types::Option::some(refs)))
}

/// `checkNoRevert params`.
pub fn check_no_revert(c: &mut CoreM<'_>, params: &Params) -> Res<()> {
    use lean_types::init::grind::config::ConfigApi;
    if params.config().revert() {
        return throw_error_core(
            c,
            m!(
                "invalid `grind` parameter, only global declarations are allowed when `+revert` is used"
            ),
        );
    }
    Ok(())
}

/// `shouldKeep thm` (`only`): `match`-equations and local theorems.
pub fn should_keep(g: &mut GrindM<'_>, thm: EMatchTheorem) -> Res<bool> {
    use lean_types::lean::meta::tactic::grind::theorems::OriginView;
    if let OriginView::Decl { decl_name } = thm.origin().view() {
        let core = g.inner_mut().inner_mut().inner_mut().inner_mut();
        lean_calls::lean::meta::tactic::grind::types::is_match_eq_like_decl_name(
            core,
            decl_name.clone(),
        )
    } else {
        lean_calls::lean::meta::tactic::grind::forall_prop::check_anchor_refs_e_match_theorem_proof(
            g,
            thm.proof().clone(),
        )
    }
}

/// `filterThms thms`: the theorems `shouldKeep` keeps.
pub fn filter_thms(g: &mut GrindM<'_>, thms: &Obj) -> Res<Obj> {
    let thms = PersistentArray::<EMatchTheorem>::from_obj(thms.clone());
    let mut result = PersistentArray::<EMatchTheorem>::empty();
    for i in 0..PersistentArrayExt::size(&thms) {
        if let Some(thm) = thms.get(i).cloned() {
            if should_keep(g, thm.clone())? {
                result = result.push(thm);
            }
        }
    }
    Ok(result.into_obj())
}
