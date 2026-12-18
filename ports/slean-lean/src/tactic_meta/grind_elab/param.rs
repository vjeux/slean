//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/Param.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): `grind` parameters: the `Params` updates for `cases`, `funCC`,
//! E-matching and injectivity theorems, modifiers, E-matching theorems and facts from
//! declarations and terms, anchors, the parameter elaborator, the parameters a suggestion must
//! keep, and `withParams` with its `only` theorem filter.
//!
//! The `grindParam` quotation patterns are matched on the parser's node kinds; local names are
//! resolved through the module's compiled `resolveLocalName` specialization, and the redundancy
//! warning goes through its `logWarning` one (calls-aux.txt).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::trace::TraceM;
use crate::m;
use crate::name;
use crate::tactic_meta::grind_elab::runtime::Res;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::containers::ListView;
use lean_types::init::prelude::{ExceptView, Name, Syntax, TSyntax};
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::declaration::ConstantValApi;
use lean_types::lean::environment::{AsyncConstantInfoApi, ConstantKind};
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
use slean_rt::containers::PersistentArrayExt;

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
    crate::tactic::meta::tactic::util::throw_error(m, msg)
}

/// `Params.insertCasesTypes params declName eager`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Meta.Grind.Params.insertCasesTypes",
    boxed
)]
pub fn params_insert_cases_types(params: Params, decl_name: Name, eager: bool) -> Params {
    modify_ext0(params, move |ext| {
        let ct = crate::grind::extension::cases_types_insert(
            ext.cases_types().clone(),
            decl_name,
            eager,
        );
        ext.with_cases_types(ct)
    })
}

/// `Params.eraseCasesTypes params declName`: fails unless some extension marks `declName`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Meta.Grind.Params.eraseCasesTypes",
    boxed
)]
pub fn params_erase_cases_types(c: &mut CoreM<'_>, params: Params, decl_name: Name) -> Res<Params> {
    let marked = params
        .extensions()
        .iter()
        .any(|ext| crate::grind::cases::cases_types_contains(ext.cases_types(), &decl_name));
    if !marked {
        return crate::grind::extension::throw_not_marked_with_grind_attribute(c, decl_name)
            .map(lean_obj::Value::from_obj);
    }
    Ok(modify_ext0(params, move |ext| {
        let ct = crate::grind::cases::cases_types_erase(ext.cases_types().clone(), &decl_name);
        ext.with_cases_types(ct)
    }))
}

/// `Params.insertFunCC params declName`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Meta.Grind.Params.insertFunCC"
)]
pub fn params_insert_fun_cc(params: Params, decl_name: Name) -> Params {
    modify_ext0(params, move |ext| {
        let s =
            crate::data::data::name_map::basic::name_set_insert(ext.fun_cc().clone(), decl_name);
        ext.with_fun_cc(s)
    })
}

/// `Params.containsEMatch params declName`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Meta.Grind.Params.containsEMatch",
    boxed
)]
pub fn params_contains_e_match(params: &Params, decl_name: Name) -> bool {
    let o = Origin::decl(decl_name);
    params
        .extensions()
        .iter()
        .any(|ext| crate::grind::theorems::contains(::lean_obj::retype_ref(ext.ematch()), &o))
}

/// `Params.isInjectiveTheorem params declName`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Meta.Grind.Params.isInjectiveTheorem",
    boxed
)]
pub fn params_is_injective_theorem(params: &Params, decl_name: Name) -> bool {
    let o = Origin::decl(decl_name);
    params.extensions().iter().any(|ext| {
        crate::grind::theorems::contains(
            ::lean_obj::Value::cast_ref(::lean_obj::Value::as_obj(ext.inj())),
            &o,
        )
    })
}

/// `Params.eraseEMatchCore params declName`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Meta.Grind.Params.eraseEMatchCore"
)]
pub fn params_erase_e_match_core(params: Params, decl_name: Name) -> Params {
    modify_ext0(params, move |ext| {
        let s = lean_obj::retype(crate::grind::theorems::erase(
            lean_obj::retype(ext.ematch().clone()),
            Origin::decl(decl_name),
        ));
        ext.with_ematch(s)
    })
}

/// `Params.eraseEMatch params declName`: a definition's equation theorems, or the theorem, which
/// must be marked.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Meta.Grind.Params.eraseEMatch",
    boxed
)]
pub fn params_erase_e_match(m: &mut MetaM<'_>, params: Params, decl_name: Name) -> Res<Params> {
    let env = m.inner().env();
    if !crate::core::original_const_kind::was_originally_theorem(env, decl_name.clone()) {
        match crate::meta::eqns::exports::get_eqns_for_q(m, decl_name.clone())?
            .get()
            .cloned()
        {
            Some(eqns) => {
                if !eqns
                    .iter()
                    .all(|eqn| params_contains_e_match(&params, eqn.clone()))
                {
                    return ::lean_obj::retype_result(
                        crate::grind::extension::throw_not_marked_with_grind_attribute(
                            m.inner_mut(),
                            decl_name,
                        ),
                    );
                }
                Ok(eqns
                    .iter()
                    .fold(params, |p, eqn| params_erase_e_match_core(p, eqn.clone())))
            }
            None => ::lean_obj::retype_result(
                crate::grind::extension::throw_not_marked_with_grind_attribute(
                    m.inner_mut(),
                    decl_name,
                ),
            ),
        }
    } else {
        if !params_contains_e_match(&params, decl_name.clone()) {
            return ::lean_obj::retype_result(
                crate::grind::extension::throw_not_marked_with_grind_attribute(
                    m.inner_mut(),
                    decl_name,
                ),
            );
        }
        Ok(params_erase_e_match_core(params, decl_name))
    }
}

/// `Params.eraseInj params declName`.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Meta.Grind.Params.eraseInj")]
pub fn params_erase_inj(params: Params, decl_name: Name) -> Params {
    modify_ext0(params, move |ext| {
        let s = lean_obj::retype(crate::grind::theorems::erase(
            lean_obj::retype(ext.inj().clone()),
            Origin::decl(decl_name),
        ));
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Meta.Grind.ExtensionStateArray.getKindsFor",
    boxed
)]
pub fn extension_state_array_get_kinds_for(
    s: &LArray<ExtensionState>,
    origin: &Origin,
) -> lean_types::List<EMatchTheoremKind> {
    let mut result = lean_types::List::nil();
    for ext in s.iter() {
        let ks = crate::grind::emt_misc::entry_ematch_theorems_get_kinds_for(ext.ematch(), origin);
        if !matches!(ks.view(), ListView::Nil) {
            result = list_append(result, &ks);
        }
    }
    result
}

/// `ExtensionStateArray.find s origin`: the theorems every extension has for `origin`.
#[lean_obj::lean_export("Lean.Meta.Grind.ExtensionStateArray.find", boxed)]
pub fn extension_state_array_find(
    s: &LArray<ExtensionState>,
    origin: &Origin,
) -> lean_types::List<EMatchTheorem> {
    let mut r = lean_types::List::nil();
    for ext in s.iter() {
        let thms = lean_obj::retype::<_, lean_types::List<EMatchTheorem>>(
            crate::grind::theorems::find(lean_obj::retype_ref(ext.ematch()), origin),
        );
        if !matches!(thms.view(), ListView::Nil) {
            r = list_append(r, &thms);
        }
    }
    r
}

/// `parseModifier s`: a modifier string parsed as `Lean.Parser.Attr.grindMod`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Elab.Tactic.parseModifier",
    boxed
)]
pub fn parse_modifier(c: &mut CoreM<'_>, s: LString) -> Res<AttrKind> {
    let env = c.env();
    let stx = crate::parser::safe::extension::ext_entries3::run_parser_category(
        env,
        GRIND_MOD.get().clone(),
        s.clone(),
        LString::new("<input>"),
    );
    match stx.view() {
        ExceptView::Ok { a0 } => {
            let stx = Syntax::from_obj(a0.clone().into_obj());
            crate::grind::attr::entry_get_attr_kind_core(c, stx)
        }
        _ => throw_error_core(
            c,
            m!(
                "unexpected modifier ",
                crate::tactic::calls::string_to_message_data(s.as_str())
            ),
        ),
    }
}

/// `ensureNoMinIndexable minIndexable`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.BuiltinTactic.0.Lean.Elab.Tactic.Grind.evalInstantiate.ensureNoMinIndexable",
    boxed
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Elab.Tactic.ensureNoMinIndexable",
    boxed
)]
pub fn ensure_no_min_indexable(m: &mut MetaM<'_>, min_indexable: bool) -> Res<()> {
    if min_indexable {
        return throw_error_meta(m, m!("redundant modifier `!` in `grind` parameter"));
    }
    Ok(())
}

/// `params.extra.push thm`.
fn push_extra(params: Params, thm: EMatchTheorem) -> Params {
    let extra = PersistentArray::<EMatchTheorem>::from_obj(params.extra().clone()).push(thm);
    params.with_extra(extra.into_obj())
}

/// `params.extensions.containsWithSamePatterns thm.origin thm.patterns thm.cnstrs`.
fn contains_with_same_patterns(params: &Params, thm: &EMatchTheorem) -> bool {
    crate::grind::emt_misc::extension_state_array_contains_with_same_patterns(
        params.extensions(),
        thm.origin(),
        thm.patterns(),
        thm.cnstrs(),
    )
}

/// `.ofConstName declName`.
fn of_const_name(n: &Name) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
}

/// `addEMatchTheorem params id declName kind minIndexable suggest warn`: the declaration's
/// E-matching theorems (equation theorems for a definition) added as extra theorems.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Elab.Tactic.addEMatchTheorem", boxed)]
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
    let info = crate::core::rt::monad_env::get_async_const_info(m, decl_name.clone(), false)?;
    let prios: SymbolPriorities = params.sym_prios().clone();
    match info.kind() {
        ConstantKind::Thm | ConstantKind::Axiom | ConstantKind::Ctor => match kind.view() {
            EMatchTheoremKindView::EqBoth { r#gen } => {
                ensure_no_min_indexable(m, min_indexable)?;
                let thm1 = crate::grind::emt_eq::mk_ematch_theorem_for_decl(
                    m,
                    decl_name.clone(),
                    EMatchTheoremKind::eq_lhs(r#gen),
                    prios.clone(),
                    false,
                    false,
                )?;
                let thm2 = crate::grind::emt_eq::mk_ematch_theorem_for_decl(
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
                    crate::tactic_meta::grind_elab::param::warn_redundant_e_match_arg(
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
                let infer_pattern = crate::core::rt::options::get_bool(
                    m.inner().ctx().to_cold().options(),
                    INFER_PATTERN.get(),
                    false,
                );
                let thm = if suggest && !infer_pattern {
                    crate::grind::emt_suggest::mk_ematch_theorem_and_suggest(
                        m,
                        Syntax::from_obj(id.into_obj()),
                        decl_name.clone(),
                        prios,
                        min_indexable,
                        true,
                    )?
                } else {
                    crate::grind::emt_eq::mk_ematch_theorem_for_decl(
                        m,
                        decl_name.clone(),
                        kind.clone(),
                        prios,
                        false,
                        min_indexable,
                    )?
                };
                if warn && contains_with_same_patterns(&params, &thm) {
                    crate::tactic_meta::grind_elab::param::warn_redundant_e_match_arg(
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
            if (crate::env::reducibility_attrs::get_reducibility_status_core_ex(
                env,
                decl_name.clone(),
            ) as u8)
                == 0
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
            let Some(thms) =
                crate::grind::emt_eq::mk_ematch_eq_theorems_for_def_q(m, decl_name.clone(), false)?
                    .get()
                    .cloned()
            else {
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Elab.Tactic.isFactDecl",
    boxed
)]
pub fn is_fact_decl(m: &mut MetaM<'_>, decl_name: Name, sym_prios: SymbolPriorities) -> Res<bool> {
    let info = crate::core::rt::monad_env::get_async_const_info(m, decl_name.clone(), false)?;
    if !matches!(
        info.kind(),
        ConstantKind::Thm | ConstantKind::Axiom | ConstantKind::Ctor
    ) {
        return Ok(false);
    }
    let cv = crate::env::environment::aci_to_constant_val(info);
    let ty = cv.r#type().clone();
    if !matches!(cv.level_params().view(), ListView::Nil) {
        return Ok(false);
    }
    // `(return !(← whnfR type).isForall) <&&> isProp type`
    let w = crate::meta::meta_basic::exports::whnf_r(m, ty.clone())?;
    if matches!(w.view(), ExprView::ForallE { .. }) {
        return Ok(false);
    }
    if !crate::meta::infer_type::exports::is_prop(m, ty)? {
        return Ok(false);
    }
    let thm = crate::grind::emt_collect::mk_ematch_theorem_with_kind_q(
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Elab.Tactic.addFact",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Elab.Tactic.processAnchor",
    boxed
)]
pub fn process_anchor(c: &mut CoreM<'_>, params: Params, val: &TSyntax) -> Res<Params> {
    let refs = params
        .anchor_refs_q()
        .get()
        .cloned()
        .unwrap_or_else(LArray::new);
    let r = crate::tactic_meta::grind_elab::anchor::elab_anchor_ref(c, val)?;
    let refs = refs.push(r);
    Ok(params.with_anchor_refs_q(lean_types::Option::some(refs)))
}

/// `checkNoRevert params`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Elab.Tactic.checkNoRevert",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Elab.Tactic.Grind.shouldKeep",
    boxed
)]
pub fn should_keep(g: &mut GrindM<'_>, thm: EMatchTheorem) -> Res<bool> {
    use lean_types::lean::meta::tactic::grind::theorems::OriginView;
    if let OriginView::Decl { decl_name } = thm.origin().view() {
        let core = g.inner_mut().inner_mut().inner_mut().inner_mut();
        crate::grind::types_misc2::is_match_eq_like_decl_name(core, decl_name.clone())
    } else {
        crate::grind::forall_prop::check_anchor_refs_ematch_theorem_proof(g, thm.proof().clone())
    }
}

/// `filterThms thms`: the theorems `shouldKeep` keeps.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Elab.Tactic.Grind.filterThms",
    boxed
)]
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

/// `warnRedundantEMatchArg s declName`: the parameter is already an E-matching theorem with the
/// kinds the environment gives it.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Elab.Tactic.warnRedundantEMatchArg",
    boxed
)]
pub fn warn_redundant_e_match_arg(
    m: &mut MetaM<'_>,
    s: &LArray<ExtensionState>,
    decl_name: Name,
) -> Res<()> {
    let min_indexable = false;
    let at = |k: &EMatchTheoremKind| {
        m!(
            "@",
            crate::data::vocab::message_format::string_to_message_data_port(
                crate::grind::emt_eq::entry_to_attribute(k, min_indexable)
            )
        )
    };
    let ks: Vec<EMatchTheoremKind> =
        extension_state_array_get_kinds_for(s, &Origin::decl(decl_name.clone()))
            .iter()
            .cloned()
            .collect();
    let kinds = match ks.as_slice() {
        [] => return Ok(()),
        [k] => at(k),
        [a, b] => match (a.view(), b.view()) {
            (EMatchTheoremKindView::EqLhs { r#gen }, EMatchTheoremKindView::EqRhs { .. })
            | (EMatchTheoremKindView::EqRhs { r#gen }, EMatchTheoremKindView::EqLhs { .. }) => {
                at(&EMatchTheoremKind::eq_both(r#gen))
            }
            _ => crate::core::rt::message::of_list(lean_types::List::from_vec(vec![at(a), at(b)])),
        },
        ks => crate::core::rt::message::of_list(lean_types::List::from_vec(
            ks.iter().map(at).collect(),
        )),
    };
    let msg = m!(
        "this parameter is redundant, environment already contains `",
        crate::core::rt::message::of_name(&decl_name),
        "` annotated with `",
        kinds,
        "`"
    );
    crate::core::rt::log::log_warning(m, msg)
}

/// `withRef ref x` at `TermElabM`.
fn with_ref_term<R>(
    m: &mut lean_types::monad::TermM<'_>,
    r: &Syntax,
    x: impl FnOnce(&mut lean_types::monad::TermM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::core_m::ContextApi as CoreContextApi;
    let core = m.inner().inner().ctx();
    let r = crate::tactic::syntax::replace_ref(r, core.r#ref());
    let ctx = core.clone().with_ref(r);
    m.with_inner(|meta| meta.map_inner(|core| core.rebind(&ctx)), x)
}

/// `throwErrorAt ref msg` at `TermElabM`.
fn throw_error_at_term<T>(
    m: &mut lean_types::monad::TermM<'_>,
    r: &Syntax,
    msg: lean_types::lean::message::MessageData,
) -> Res<T> {
    crate::tactic::calls::throw_error_at(m.inner_mut(), r, msg)
}

/// `params.extraInj.push thm`.
fn push_extra_inj(params: Params, thm: Obj) -> Params {
    let inj = PersistentArray::<Obj>::from_obj(params.extra_inj().clone()).push(thm);
    params.with_extra_inj(inj.into_obj())
}

/// `Linter.checkDeprecatedAt id declName`.
pub fn check_deprecated_at(
    m: &mut lean_types::monad::MetaM<'_>,
    id: &Syntax,
    decl_name: &Name,
) -> Res<()> {
    crate::elab::linter::deprecated::check_deprecated_at(
        m,
        id,
        decl_name,
        lean_types::lean::linter::deprecated::DeprecationHint::ident(),
    )
}

/// `unless (← isDefn? declName).isSome do Linter.checkDeprecatedAt id declName`: definitions are
/// unfolded, acting on occurrences that are already in the goal, so only other constants are
/// reported.
pub fn check_deprecated_at_unless_defn(
    m: &mut lean_types::monad::MetaM<'_>,
    id: &Syntax,
    decl_name: &Name,
) -> Res<()> {
    if crate::env::monad_env::find_defn(crate::meta::basic::MetaOps::env(m), decl_name.clone())
        .get()
        .is_some()
    {
        return Ok(());
    }
    check_deprecated_at(m, id, decl_name)
}

/// `processParam params p mod? id minIndexable only incremental`: a declaration parameter (or a
/// `grind` attribute name, or dot notation elaborated as a term) added to `params` according to
/// its modifier.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Elab.Tactic.processParam",
    boxed
)]
pub fn process_param(
    m: &mut lean_types::monad::TermM<'_>,
    params: Params,
    p: TSyntax,
    mod_q: lean_types::Option<TSyntax>,
    id: TSyntax,
    min_indexable: bool,
    only: bool,
    incremental: bool,
) -> Res<Params> {
    use lean_types::lean::meta::tactic::grind::attr::AttrKindView;
    let mut params = params;
    let id_stx = Syntax::from_obj(id.clone().into_obj());
    let p_stx = Syntax::from_obj(p.clone().into_obj());
    let realized = lean_obj::except::try_catch(
        m,
        |m| {
            crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                m.inner_mut().inner_mut(),
                id_stx.clone(),
                lean_types::Option::none(),
            )
            .map(Ok)
        },
        |_, err| Ok(Err(err)),
    )?;
    let decl_name = match realized {
        Ok(n) => n,
        Err(err) => {
            let n = crate::tactic::syntax::get_id(&id_stx);
            if crate::elab::term::term_elab_m::resolve_local_name(m, n.clone())?
                .get()
                .is_some()
            {
                return throw_error_at_term(
                    m,
                    &id_stx,
                    m!(
                        "redundant parameter `",
                        crate::core::rt::message::of_syntax(&id_stx),
                        "`, `grind` uses local hypotheses automatically"
                    ),
                );
            }
            let core = m.inner_mut().inner_mut();
            if let Some(ext) = crate::grind::attr::get_extension_q(core, &n)?
                .get()
                .cloned()
            {
                if let Some(md) = mod_q.get() {
                    let md = Syntax::from_obj(md.clone().into_obj());
                    return throw_error_at_term(
                        m,
                        &md,
                        m!(
                            "invalid use of modifier in `grind` attribute `",
                            crate::core::rt::message::of_name(&n),
                            "`"
                        ),
                    );
                }
                let env = m.inner().inner().env();
                // `ext.getState env`: the default `asyncMode` is the extension's own.
                use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
                use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi;
                let sext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
                    Obj,
                    Obj,
                    ExtensionState,
                >::from_obj(ext);
                let async_mode = sext.ext().to_env_extension().async_mode().clone();
                let st: ExtensionState =
                    ::lean_obj::retype(crate::env::scoped_env_extension::get_state(
                        ::lean_obj::retype_ref(&crate::lean_globals::lean::meta::tactic::grind::extension::INST_INHABITED_EXTENSION_STATE.get().clone()),
                        ::lean_obj::retype_ref(&sext),
                        env,
                        &async_mode,
                        false,
                    ))
                ;
                let exts = params.extensions().clone().push(st);
                return Ok(params.with_extensions(exts));
            }
            // `!id.getId.getPrefix.isAnonymous`
            let has_prefix = match n.view() {
                lean_types::init::prelude::NameView::Str { pre, .. }
                | lean_types::init::prelude::NameView::Num { pre, .. } => {
                    !matches!(pre.view(), lean_types::init::prelude::NameView::Anonymous)
                }
                _ => false,
            };
            if has_prefix {
                return process_term_param(m, params, p, mod_q, id, min_indexable);
            }
            return Err(err);
        }
    };
    // Definitions are unfolded, acting on occurrences that are already in the goal.
    let env = m.inner().inner().with_state(|s| {
        use lean_types::lean::core_m::StateApi as _;
        s.env().clone()
    });
    if crate::env::monad_env::find_defn(env, decl_name.clone())
        .get()
        .is_none()
    {
        let id_stx = Syntax::from_obj(id.clone().into_obj());
        crate::elab::term::term_elab_m::with_ref(m, &id_stx, |m| {
            crate::elab::term::term_elab_m::check_deprecated_core(
                m,
                decl_name.clone(),
                lean_types::lean::linter::deprecated::DeprecationHint::ident(),
            )
        })?;
    }
    let kind = match mod_q.get() {
        Some(md) => crate::grind::attr::entry_get_attr_kind_core(
            m.inner_mut().inner_mut(),
            Syntax::from_obj(md.clone().into_obj()),
        )?,
        None => lean_types::lean::meta::tactic::grind::attr::AttrKind::infer(),
    };
    match kind.view() {
        AttrKindView::Ematch { k } if matches!(k.view(), EMatchTheoremKindView::User) => {
            if !only {
                with_ref_term(m, &p_stx, |m| {
                    crate::grind::attr::throw_invalid_usr_modifier(m.inner_mut().inner_mut())
                })?;
            }
            ensure_no_min_indexable(m.inner_mut(), min_indexable)?;
            let ext = crate::lean_globals::lean::meta::tactic::grind::attr::GRIND_EXT
                .get()
                .clone();
            let all = crate::grind::e_match_theorem::extension_get_e_match_theorems(
                m.inner_mut().inner_mut(),
                &ext,
            )?;
            let thms: Vec<EMatchTheorem> = lean_obj::retype::<_, lean_types::List<EMatchTheorem>>(
                crate::grind::theorems::find(
                    lean_obj::retype_ref(&all),
                    &Origin::decl(decl_name.clone()),
                ),
            )
            .iter()
            .filter(|thm| matches!(thm.kind().view(), EMatchTheoremKindView::User))
            .cloned()
            .collect();
            if thms.is_empty() {
                return throw_error_at_term(
                    m,
                    &p_stx,
                    m!(
                        "invalid use of `usr` modifier, `",
                        of_const_name(&decl_name),
                        "` does not have patterns specified with the command `grind_pattern`"
                    ),
                );
            }
            for thm in thms {
                params = push_extra(params, thm);
            }
        }
        AttrKindView::Ematch { k } => {
            let k = k.clone();
            params = with_ref_term(m, &p_stx, |m| {
                add_e_match_theorem(
                    m.inner_mut(),
                    params,
                    id,
                    decl_name,
                    k,
                    min_indexable,
                    false,
                    true,
                )
            })?;
        }
        AttrKindView::Cases { eager } => {
            if incremental {
                return throw_error_meta(
                    m.inner_mut(),
                    m!("`cases` parameter is not supported here"),
                );
            }
            ensure_no_min_indexable(m.inner_mut(), min_indexable)?;
            with_ref_term(m, &p_stx, |m| {
                crate::grind::cases::validate_cases_attr(
                    m.inner_mut().inner_mut(),
                    decl_name.clone(),
                    eager,
                )
            })?;
            params = params_insert_cases_types(params, decl_name, eager);
        }
        AttrKindView::Intro => {
            match crate::grind::cases::is_cases_attr_predicate_candidate_q(
                m.inner_mut(),
                decl_name.clone(),
                false,
            )?
            .get()
            .cloned()
            {
                Some(info) => {
                    if incremental {
                        return throw_error_meta(
                            m.inner_mut(),
                            m!("`cases` parameter is not supported here"),
                        );
                    }
                    use lean_types::lean::declaration::InductiveValApi;
                    for ctor in info.ctors().iter() {
                        let ctor: Name = Name::from_obj(ctor.clone().into_obj());
                        let id2 = id.clone();
                        params = with_ref_term(m, &p_stx, |m| {
                            add_e_match_theorem(
                                m.inner_mut(),
                                params,
                                id2,
                                ctor,
                                EMatchTheoremKind::default(false),
                                min_indexable,
                                false,
                                true,
                            )
                        })?;
                    }
                }
                None => {
                    return throw_error_meta(
                        m.inner_mut(),
                        m!(
                            "invalid use of `intro` modifier, `",
                            of_const_name(&decl_name),
                            "` is not an inductive predicate"
                        ),
                    );
                }
            }
        }
        AttrKindView::Inj => {
            let thm = crate::grind::injective::mk_injective_theorem(m.inner_mut(), decl_name)?;
            params = push_extra_inj(params, thm.into_obj());
        }
        AttrKindView::Ext => {
            return throw_error_meta(
                m.inner_mut(),
                m!("`[grind ext]` cannot be set using parameters"),
            );
        }
        AttrKindView::Infer => {
            if let Some(n) = crate::grind::cases::is_cases_attr_candidate_q(
                m.inner_mut().inner_mut(),
                decl_name.clone(),
                false,
            )?
            .get()
            .cloned()
            {
                params = params_insert_cases_types(params, n.clone(), false);
                if let Some(info) =
                    crate::meta::basic_misc::exports::is_inductive_predicate_q(m.inner_mut(), n)?
                        .get()
                        .cloned()
                {
                    use lean_types::lean::declaration::InductiveValApi;
                    for ctor in info.ctors().iter() {
                        let ctor: Name = Name::from_obj(ctor.clone().into_obj());
                        let id2 = id.clone();
                        params = with_ref_term(m, &p_stx, |m| {
                            add_e_match_theorem(
                                m.inner_mut(),
                                params,
                                id2,
                                ctor,
                                EMatchTheoremKind::default(false),
                                min_indexable,
                                false,
                                false,
                            )
                        })?;
                    }
                }
            } else if is_fact_decl(m.inner_mut(), decl_name.clone(), params.sym_prios().clone())? {
                params = with_ref_term(m, &p_stx, |m| {
                    add_fact(m.inner_mut(), params, decl_name, min_indexable)
                })?;
            } else {
                params = with_ref_term(m, &p_stx, |m| {
                    add_e_match_theorem(
                        m.inner_mut(),
                        params,
                        id,
                        decl_name,
                        EMatchTheoremKind::default(false),
                        min_indexable,
                        true,
                        true,
                    )
                })?;
            }
        }
        AttrKindView::Symbol { prio } => {
            ensure_no_min_indexable(m.inner_mut(), min_indexable)?;
            let sp = crate::grind::extension::symbol_priorities_insert(
                params.sym_prios().clone(),
                decl_name,
                prio.clone(),
            );
            params = params.with_sym_prios(sp);
        }
        AttrKindView::FunCC => {
            params = params_insert_fun_cc(params, decl_name);
        }
        AttrKindView::Norm { .. } => {
            return throw_error_meta(
                m.inner_mut(),
                m!(
                    "normalization theorems should be registered using the `@[grind norm]` attribute"
                ),
            );
        }
        AttrKindView::Homo { .. } => {
            return throw_error_meta(
                m.inner_mut(),
                m!("homomorphism rules should be registered using the `@[grind hom]` attribute"),
            );
        }
        AttrKindView::HomoPred => {
            return throw_error_meta(
                m.inner_mut(),
                m!(
                    "homomorphism predicates should be registered using the `@[grind hom_pred]` attribute"
                ),
            );
        }
        AttrKindView::Unfold => {
            return throw_error_meta(
                m.inner_mut(),
                m!(
                    "declarations to be unfolded during normalization should be registered using the `@[grind unfold]` attribute"
                ),
            );
        }
        AttrKindView::_Phantom(..) => unreachable!("a phantom view"),
    }
    Ok(params)
}

crate::name! {
    K_GRIND_PARAM = "Lean.Parser.Tactic.grindParam",
    K_GRIND_ERASE = "Lean.Parser.Tactic.grindErase",
    K_GRIND_LEMMA = "Lean.Parser.Tactic.grindLemma",
    K_GRIND_LEMMA_MIN = "Lean.Parser.Tactic.grindLemmaMin",
    K_ANCHOR = "Lean.Parser.Tactic.anchor",
}

/// A `grindParam` as its quotation patterns see it.
enum GrindParamView {
    /// `- $id:ident`
    Erase(Syntax),
    /// `$[$mod?:grindMod]? $e:term` (`!` when `min`).
    Lemma {
        min: bool,
        mod_q: lean_types::Option<TSyntax>,
        term: Syntax,
    },
    /// `#$anchor:hexnum`
    Anchor(Syntax),
    Other,
}

/// The optional child of a null node (`$[...]?`).
fn optional(stx: &Syntax) -> lean_types::Option<TSyntax> {
    if crate::tactic::syntax::num_args(stx) == 0 {
        lean_types::Option::none()
    } else {
        lean_types::Option::some(TSyntax::from_obj(
            crate::tactic::syntax::arg(stx, 0).into_obj(),
        ))
    }
}

fn grind_param_view(p: &Syntax) -> GrindParamView {
    use crate::tactic::syntax::{arg, num_args};
    use crate::tactic_meta::grind_elab::runtime::stx_is_of_kind;
    if !stx_is_of_kind(p, K_GRIND_PARAM.get()) || num_args(p) != 1 {
        return GrindParamView::Other;
    }
    let a = arg(p, 0);
    if stx_is_of_kind(&a, K_GRIND_ERASE.get())
        && num_args(&a) == 2
        && crate::tactic::syntax::is_ident(&arg(&a, 1))
    {
        return GrindParamView::Erase(arg(&a, 1));
    }
    if stx_is_of_kind(&a, K_GRIND_LEMMA.get()) && num_args(&a) == 2 {
        return GrindParamView::Lemma {
            min: false,
            mod_q: optional(&arg(&a, 0)),
            term: arg(&a, 1),
        };
    }
    if stx_is_of_kind(&a, K_GRIND_LEMMA_MIN.get()) && num_args(&a) == 3 {
        return GrindParamView::Lemma {
            min: true,
            mod_q: optional(&arg(&a, 1)),
            term: arg(&a, 2),
        };
    }
    if stx_is_of_kind(&a, K_ANCHOR.get()) && num_args(&a) == 2 {
        return GrindParamView::Anchor(arg(&a, 1));
    }
    GrindParamView::Other
}

/// `if let some (_, _ :: _) := (← resolveLocalName n)`: a local followed by field accesses (dot
/// notation on a local variable).
fn is_local_dot_notation(m: &mut lean_types::monad::TermM<'_>, n: Name) -> Res<bool> {
    let r = crate::elab::term::term_elab_m::resolve_local_name(m, n)?;
    Ok(match r.get() {
        Some(pair) => {
            let pair = lean_types::Prod::<Obj, lean_types::List<LString>>::from_obj(
                pair.clone().into_obj(),
            );
            use lean_types::prelude::*;
            !matches!(pair.snd().view(), ListView::Nil)
        }
        None => false,
    })
}

/// One parameter of `elabGrindParams`.
fn elab_grind_param(
    m: &mut lean_types::monad::TermM<'_>,
    params: Params,
    p: &Syntax,
    only: bool,
    incremental: bool,
) -> Res<Params> {
    let p_t = TSyntax::from_obj(p.clone().into_obj());
    match grind_param_view(p) {
        GrindParamView::Erase(id) => {
            if incremental {
                return throw_error_at_term(
                    m,
                    p,
                    m!(
                        "invalid `-` occurrence, it can only be used at the `grind` tactic entry point"
                    ),
                );
            }
            let decl_name =
                crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                    m.inner_mut().inner_mut(),
                    id,
                    lean_types::Option::none(),
                )?;
            if let Some(n) = crate::grind::cases::is_cases_attr_candidate_q(
                m.inner_mut().inner_mut(),
                decl_name.clone(),
                false,
            )?
            .get()
            .cloned()
            {
                crate::grind::cases::ensure_not_builtin_cases(
                    m.inner_mut().inner_mut(),
                    n.clone(),
                )?;
                params_erase_cases_types(m.inner_mut().inner_mut(), params, n)
            } else if params_is_injective_theorem(&params, decl_name.clone()) {
                Ok(params_erase_inj(params, decl_name))
            } else {
                params_erase_e_match(m.inner_mut(), params, decl_name)
            }
        }
        GrindParamView::Lemma { min, mod_q, term } => {
            if crate::tactic::syntax::is_ident(&term) {
                let id = TSyntax::from_obj(term.clone().into_obj());
                if is_local_dot_notation(m, crate::tactic::syntax::get_id(&term))? {
                    process_term_param(m, params, p_t, mod_q, id, min)
                } else {
                    process_param(m, params, p_t, mod_q, id, min, only, incremental)
                }
            } else {
                let e = TSyntax::from_obj(term.into_obj());
                process_term_param(m, params, p_t, mod_q, e, min)
            }
        }
        GrindParamView::Anchor(anchor) => {
            if !only {
                return throw_error_at_term(
                    m,
                    &anchor,
                    m!("invalid anchor, `only` modifier expected"),
                );
            }
            process_anchor(
                m.inner_mut().inner_mut(),
                params,
                &TSyntax::from_obj(anchor.into_obj()),
            )
        }
        GrindParamView::Other => throw_error_meta(
            m.inner_mut(),
            m!(
                "unexpected `grind` parameter",
                crate::core::rt::message::indent_d(crate::core::rt::message::of_syntax(p))
            ),
        ),
    }
}

/// `elabGrindParams params ps only lax incremental`: each parameter elaborated into `params`
/// (with `lax`, a failing one is skipped).
#[lean_obj::lean_export("Lean.Elab.Tactic.elabGrindParams", boxed)]
pub fn elab_grind_params(
    m: &mut lean_types::monad::TermM<'_>,
    params: Params,
    ps: &Obj,
    only: bool,
    lax: bool,
    incremental: bool,
) -> Res<Params> {
    let ps = LArray::<Syntax>::from_obj(ps.clone());
    let mut params = params;
    for p in ps.iter() {
        let r = lean_obj::except::try_catch(
            m,
            |m| elab_grind_param(m, params.clone(), p, only, incremental).map(Some),
            |_, ex| if !lax { Err(ex) } else { Ok(None) },
        )?;
        if let Some(p2) = r {
            params = p2;
        }
    }
    Ok(params)
}

/// `getPreservedParams params`: the parameters a suggested `grind?`/`finish?` script must carry.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.getPreservedParams", boxed)]
pub fn get_preserved_params(
    m: &mut lean_types::monad::TermM<'_>,
    params: &LArray<TSyntax>,
) -> Res<LArray<TSyntax>> {
    let keep_ident = |m: &mut lean_types::monad::TermM<'_>,
                      mod_q: lean_types::Option<TSyntax>,
                      id: &Syntax|
     -> Res<bool> {
        use lean_types::lean::meta::tactic::grind::attr::AttrKindView;
        if is_local_dot_notation(m, crate::tactic::syntax::get_id(id))? {
            return Ok(true);
        }
        let kind = match mod_q.get() {
            Some(md) => crate::grind::attr::entry_get_attr_kind_core(
                m.inner_mut().inner_mut(),
                Syntax::from_obj(md.clone().into_obj()),
            )?,
            None => lean_types::lean::meta::tactic::grind::attr::AttrKind::infer(),
        };
        match kind.view() {
            AttrKindView::Ematch { .. } | AttrKindView::Intro => Ok(false),
            AttrKindView::Infer => {
                let decl_name = lean_obj::except::try_catch(
                    m,
                    |m| {
                        crate::meta::reserved_name_action::realize_global_const_no_overload(
                            m.inner_mut().inner_mut(),
                            id.clone(),
                        )
                        .map(Some)
                    },
                    |_, _| Ok(None),
                )?;
                match decl_name {
                    Some(n) => {
                        if crate::grind::cases::is_cases_attr_candidate(
                            m.inner_mut().inner_mut(),
                            n.clone(),
                            false,
                        )? {
                            return Ok(true);
                        }
                        is_fact_decl(
                            m.inner_mut(),
                            n,
                            crate::lean_globals::lean::meta::tactic::grind::extension::INST_INHABITED_SYMBOL_PRIORITIES_DEFAULT.get().clone(),
                        )
                    }
                    None => Ok(false),
                }
            }
            _ => Ok(true),
        }
    };
    let mut kept = Vec::new();
    for p in params.iter() {
        let ps = Syntax::from_obj(p.clone().into_obj());
        let keep = match grind_param_view(&ps) {
            GrindParamView::Lemma { mod_q, term, .. } if crate::tactic::syntax::is_ident(&term) => {
                keep_ident(m, mod_q, &term)?
            }
            GrindParamView::Erase(_) | GrindParamView::Anchor(_) => false,
            _ => true,
        };
        if keep {
            kept.push(p.clone());
        }
    }
    Ok(LArray::from_vec(kept))
}

crate::name! {
    K_GRIND_INJ = "Lean.Parser.Attr.grindInj",
    K_NULL = "null",
}

/// `getUsedInjParams params proof`: an `inj $decl` parameter for each `[grind inj]` theorem of
/// `params`' extensions without hypotheses that `proof` uses (they are asserted, not
/// instantiated, so generated scripts do not mention them), each once.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.getUsedInjParams", boxed)]
pub fn get_used_inj_params(
    m: &mut lean_types::monad::MetaM<'_>,
    params: &Params,
    proof: lean_types::lean::expr::Expr,
) -> Res<LArray<TSyntax>> {
    use lean_types::lean::meta::tactic::grind::theorems::OriginView;
    let used = crate::data::util::fold_consts::constants(&proof);
    let mut result: Vec<Syntax> = Vec::new();
    for ext in params.extensions().iter() {
        let origins = crate::grind::theorems::get_origins(::lean_obj::Value::cast_ref(
            ::lean_obj::Value::as_obj(ext.inj()),
        ));
        for origin in origins.iter() {
            let OriginView::Decl { decl_name } = origin.view() else {
                continue;
            };
            // `(← getConstInfo declName)` runs before the condition is evaluated.
            let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
            let ty = crate::data::vocab::declaration::ci_type(&info);
            if !(used.contains(decl_name) && !crate::data::vocab::expr::is_forall(&ty)) {
                continue;
            }
            let n = crate::env::resolve_name::direct::unresolve_name_global_avoiding_locals(
                m, decl_name, false,
            )?;
            let decl =
                Syntax::from_obj(slean_init::core_data::init::meta::defs::mk_ident(n).into_obj());
            // `(Parser.Tactic.grindParam| inj $decl:ident)`
            let r = crate::core::rt::core_m::CoreOps::ref_(m.inner_mut());
            let i = slean_init::core_data::init::prelude::source_info_from_ref(&r, false);
            let node = |k: &Name, args: Vec<Syntax>| {
                Syntax::node(i.clone(), k.clone(), LArray::from_vec(args))
            };
            let inj = node(
                K_GRIND_INJ.get(),
                vec![Syntax::atom(i.clone(), LString::new("inj"))],
            );
            let md = node(GRIND_MOD.get(), vec![inj]);
            let lemma = node(
                K_GRIND_LEMMA.get(),
                vec![node(K_NULL.get(), vec![md]), decl],
            );
            let param = node(K_GRIND_PARAM.get(), vec![lemma]);
            if !result
                .iter()
                .any(|p| slean_init::core_data::init::meta::defs::syntax_struct_eq(p, &param))
            {
                result.push(param);
            }
        }
    }
    Ok(LArray::from_vec(
        result
            .into_iter()
            .map(|s| TSyntax::from_obj(s.into_obj()))
            .collect(),
    ))
}

/// `Grind.withParams params ps only k` (`finish`, `finish?`): `k` with the parameters elaborated
/// incrementally; with `only`, the goal keeps only `match`-equations and local theorems.
pub fn with_params<R>(
    t: &mut lean_types::monad::GrindTacticM<'_>,
    params: Params,
    ps: &Obj,
    only: bool,
    k: impl FnOnce(&mut lean_types::monad::GrindTacticM<'_>) -> Res<R>,
) -> Res<R> {
    use lean_types::lean::elab::tactic::grind::basic::ContextApi;
    use lean_types::lean::meta::tactic::grind::types::{
        ContextApi as GrindContextApi, EMatchStateApi, GoalApi, GoalStateApi,
    };
    let empty_ps = LArray::<Obj>::from_obj(ps.clone()).len() == 0;
    if !only && empty_ps {
        return k(t);
    }
    let mut params = params;
    if only {
        let exts: Vec<ExtensionState> = params
            .extensions()
            .iter()
            .map(|ext| {
                ext.clone()
                    .with_ematch(::lean_obj::retype(crate::grind::theorems::mk_empty()))
            })
            .collect();
        params = params
            .with_extensions(LArray::from_vec(exts))
            .with_anchor_refs_q(lean_types::Option::none());
    }
    let params = elab_grind_params(
        crate::tactic_meta::grind_elab::runtime::term(t),
        params,
        ps,
        only,
        false,
        true,
    )?;
    let anchor_refs = params.anchor_refs_q().clone();
    let c = t.ctx().clone();
    let gctx = c.ctx().clone().with_anchor_refs_q(anchor_refs);
    let c = c.with_params(params.clone()).with_ctx(gctx);
    crate::tactic_meta::grind_elab::runtime::with_ctx(t, &c, move |t| {
        if only {
            let goal = crate::tactic_meta::grind_elab::basic::get_main_goal(t)?;
            let goal = crate::tactic_meta::grind_elab::basic::lift_grind_m(t, move |g| {
                let gs = goal.to_goal_state().clone();
                let em = gs.ematch().clone();
                let thms = filter_thms(g, em.thms())?;
                let new_thms = filter_thms(g, em.new_thms())?;
                let em = em
                    // `ematch.thmMap := {}`: an `EMatchTheoremsArray`, so the empty array.
                    .with_thm_map(LArray::<Obj>::new().into_obj())
                    .with_thms(thms)
                    .with_new_thms(new_thms);
                Ok(goal.with_to_goal_state(gs.with_ematch(em)))
            })?;
            crate::tactic_meta::grind_elab::basic::replace_main_goal(
                t,
                lean_types::List::cons(goal, lean_types::List::nil()),
            )?;
        }
        crate::tactic_meta::grind_elab::basic::lift_goal_m(t, |g| {
            crate::grind::main_hyps::assert_extra(g, &params).map(drop)
        })?;
        k(t)
    })
}

/// The export of `withParams`: `k` is the Lean closure.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.withParams", erased = [0], boxed, red_arg(x1, x2 borrowed, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
pub fn entry_with_params(
    t: &mut lean_types::monad::GrindTacticM<'_>,
    params: Params,
    ps: &Obj,
    only: bool,
    k: Obj,
) -> Res<Obj> {
    let k = lean_obj::closure::Closure::from_obj(k);
    with_params(t, params, ps, only, |t| {
        k.call(t, vec![]).map_err(Exception::from_obj)
    })
}

crate::name! {
    EXTRA = "extra",
}

/// `processTermParam params p mod? term minIndexable`: a term parameter elaborated as a proof
/// (without keeping its metavariable state), its holes abstracted; an E-matching theorem when
/// some hole is not a proof or a modifier is given, a fact otherwise.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Param.0.Lean.Elab.Tactic.processTermParam",
    boxed
)]
pub fn process_term_param(
    m: &mut lean_types::monad::TermM<'_>,
    params: Params,
    p: TSyntax,
    mod_q: lean_types::Option<TSyntax>,
    term: TSyntax,
    min_indexable: bool,
) -> Res<Params> {
    use lean_types::lean::meta::basic::AbstractMVarsResultApi;
    use lean_types::lean::meta::tactic::grind::attr::AttrKindView;
    let p_stx = Syntax::from_obj(p.into_obj());
    with_ref_term(m, &p_stx.clone(), move |m| {
        check_no_revert(m.inner_mut().inner_mut(), &params)?;
        let kind = match mod_q.get() {
            Some(md) => crate::grind::attr::entry_get_attr_kind_core(
                m.inner_mut().inner_mut(),
                Syntax::from_obj(md.clone().into_obj()),
            )?,
            None => lean_types::lean::meta::tactic::grind::attr::AttrKind::infer(),
        };
        let kind = match kind.view() {
            AttrKindView::Ematch { k } if !matches!(k.view(), EMatchTheoremKindView::User) => {
                k.clone()
            }
            AttrKindView::Infer => EMatchTheoremKind::default(false),
            _ => {
                return throw_error_meta(
                    m.inner_mut(),
                    m!(
                        "invalid `grind` parameter, only global declarations are allowed with this kind of modifier"
                    ),
                );
            }
        };
        // `Term.withoutModifyingElabMetaStateWithInfo <| withRef p do ...`: the elaboration runs in
        // a closure the compiled combinator applies; its result comes back as the closure's value
        // (`none`, or `#[levelParams, proof, proofHolesOnly]`).
        type Thm = (LArray<Name>, lean_types::lean::expr::Expr, bool);
        let term_stx = Syntax::from_obj(term.into_obj());
        let x = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
            vec![p_stx.clone().into_obj(), term_stx.into_obj()],
            0,
            |m, caps, _| {
                let p2 = Syntax::cast_ref(&caps[0]);
                let r: Res<Option<Thm>> = with_ref_term(m, p2, |m| {
                    let e = crate::elab::term::term_elab_m::elab_term(
                        m,
                        Syntax::from_obj(caps[1].clone()),
                        lean_types::Option::none(),
                        true,
                        true,
                    )?;
                    // `postpone := .no`, `ignoreStuckTC := true`
                    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
                        m,
                        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
                        true,
                    )?;
                    let e = crate::meta::basic::MetaOps::instantiate_mvars(m.inner_mut(), e);
                    if crate::data::util::sorry::has_synthetic_sorry(&e) {
                        return Ok(None);
                    }
                    let e = crate::data::vocab::expr3::eta(e);
                    if crate::core::rt::views::ExprExt::has_mvar(&e) {
                        let r = crate::meta::abstract_mvars::exports::abstract_mvars(
                            m.inner_mut(),
                            e,
                            true,
                        )?;
                        let mut proof_holes_only = true;
                        for mv in r.mvars().iter() {
                            if !crate::meta::infer_type::exports::is_proof(
                                m.inner_mut(),
                                mv.clone(),
                            )? {
                                proof_holes_only = false;
                                break;
                            }
                        }
                        Ok(Some((
                            r.param_names().clone(),
                            r.expr().clone(),
                            proof_holes_only,
                        )))
                    } else {
                        Ok(Some((LArray::new(), e, false)))
                    }
                });
                match r {
                    Ok(None) => Ok(lean_types::Option::<LArray<Obj>>::none().into_obj()),
                    Ok(Some((lps, e, holes))) => {
                        Ok(lean_types::Option::some(LArray::from_vec(vec![
                            lps.into_obj(),
                            e.into_obj(),
                            Obj::boxed(usize::from(holes)),
                        ]))
                        .into_obj())
                    }
                    Err(e) => Err(e.into_obj()),
                }
            },
        );
        let res = crate::elab::term::term_elab_m::without_modifying_elab_meta_state_with_info(
            m,
            x.into_obj(),
        )?;
        let thm: Option<Thm> = lean_types::Option::<LArray<Obj>>::from_obj(res)
            .get()
            .map(|a| {
                let a: Vec<Obj> = a.iter().cloned().collect();
                (
                    LArray::<Name>::from_obj(a[0].clone()),
                    lean_types::lean::expr::Expr::from_obj(a[1].clone()),
                    a[2].unbox() == Some(1),
                )
            });
        let Some((level_params, proof, proof_holes_only)) = thm else {
            return Ok(params);
        };
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), proof.clone())?;
        if !crate::meta::infer_type::exports::is_prop(m.inner_mut(), ty.clone())? {
            return throw_error_meta(
                m.inner_mut(),
                m!("invalid `grind` parameter, proof term expected"),
            );
        }
        let is_forall = matches!(ty.view(), ExprView::ForallE { .. });
        if is_forall && !(proof_holes_only && level_params.len() == 0 && mod_q.get().is_none()) {
            let idx = PersistentArrayExt::size(&PersistentArray::<EMatchTheorem>::from_obj(
                params.extra().clone(),
            ));
            let mk_thm = |m: &mut lean_types::monad::TermM<'_>,
                          kind: EMatchTheoremKind|
             -> Res<EMatchTheorem> {
                let id = slean_init::core_data::init::meta::defs::name_append_index_after(
                    EXTRA.get().clone(),
                    lean_obj::Nat::small(idx),
                );
                let r = crate::grind::emt_collect::mk_ematch_theorem_with_kind_q(
                    m.inner_mut(),
                    Origin::stx(id, p_stx.clone()),
                    level_params.clone(),
                    proof.clone(),
                    kind,
                    params.sym_prios().clone(),
                    true,
                    false,
                    min_indexable,
                )?;
                match r.get().cloned() {
                    Some(thm) => Ok(thm),
                    None => throw_error_meta(
                        m.inner_mut(),
                        m!("invalid `grind` parameter, failed to infer patterns"),
                    ),
                }
            };
            match kind.view() {
                EMatchTheoremKindView::EqBoth { r#gen } => {
                    ensure_no_min_indexable(m.inner_mut(), min_indexable)?;
                    let t1 = mk_thm(m, EMatchTheoremKind::eq_lhs(r#gen))?;
                    let t2 = mk_thm(m, EMatchTheoremKind::eq_rhs(r#gen))?;
                    Ok(push_extra(push_extra(params.clone(), t1), t2))
                }
                v => {
                    if matches!(
                        v,
                        EMatchTheoremKindView::EqLhs { .. } | EMatchTheoremKindView::EqRhs { .. }
                    ) {
                        ensure_no_min_indexable(m.inner_mut(), min_indexable)?;
                    }
                    let t = mk_thm(m, kind.clone())?;
                    Ok(push_extra(params.clone(), t))
                }
            }
        } else {
            if mod_q.get().is_some() {
                return throw_error_meta(
                    m.inner_mut(),
                    m!(
                        "invalid `grind` parameter, modifier is redundant since the parameter type is not a `forall`",
                        crate::core::rt::message::indent_expr(&ty)
                    ),
                );
            }
            if level_params.len() != 0 {
                return throw_error_meta(
                    m.inner_mut(),
                    m!(
                        "invalid `grind` parameter, parameter type is not a `forall` and is universe polymorphic",
                        crate::core::rt::message::indent_expr(&ty)
                    ),
                );
            }
            let facts = PersistentArray::<lean_types::lean::expr::Expr>::from_obj(
                params.extra_facts().clone(),
            )
            .push(proof);
            Ok(params.clone().with_extra_facts(facts.into_obj()))
        }
    })
}
