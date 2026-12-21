//! `Lean.Elab.Tactic.Split` (`Lean/Elab/Tactic/Split.lean`): the `split` tactic and its error
//! helpers (the `where` functions, with their lazy hints); `throwTermUnsupported`, whose hint
//! quotes `split at h`, is the compiled original.

use crate::tactic::elab::tactic::basic::lift_meta_tactic;
use crate::tactic::elab::tactic::elab_term::get_fvar_id;
use crate::tactic::elab::tactic::location::expand_opt_location;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::{LArray, LeanStatic};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::tactic::location::LocationView;
use lean_types::lean::expr::{FVarId, MVarId};
use lean_types::monad::TacticM;
use lean_types::prelude::*;

static KIND_SPLIT: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_SPLIT.set(
        ["Lean", "Parser", "Tactic", "split"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
}

// ---------------------------------------------------------------------------------------------
// The `where` helpers of `evalSplit`: the failure messages and their lazy hints (tactic-meta
// track, module handed over by tactics). `throwTermUnsupported` (its hint quotes `split at h`)
// stays compiled.

fn dotted(s: &str) -> Name {
    s.split('.').fold(names::anonymous(), |n, p| {
        Name::str(n, lean_obj::LString::new(p))
    })
}

use lean_obj::Value as _;

fn msg(s: &str) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(s))
}

fn cat(
    parts: Vec<lean_types::lean::message::MessageData>,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    parts
        .into_iter()
        .reduce(MessageData::compose)
        .unwrap_or_else(|| msg(""))
}

fn nil() -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    crate::data::vocab::message::message_of_format(Format::nil())
}

/// `traceHint`: `.ofLazyM`, the hint to turn `trace.split.failure` on when it is off.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Split.0.Lean.Elab.Tactic.evalSplit.traceHint",
    module = "Lean.Elab.Tactic.Split"
)]
pub fn trace_hint() -> lean_types::lean::message::MessageData {
    let f = lean_obj::closure::Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(
        0,
        |m, _| {
            let opts = crate::core::rt::core_m::CoreOps::options(m.inner());
            let on =
                crate::core::rt::options::get_bool(opts, &dotted("trace.split.failure"), false);
            let r = if !on {
                crate::data::vocab::message::message_hint_prime(msg(
                    "Use `set_option trace.split.failure true` to display additional diagnostic information",
                ))
            } else {
                nil()
            };
            Ok(r.into_obj())
        },
    );
    crate::meta::basic_misc::exports::message_data_of_lazy_m(f.into_obj(), LArray::new())
}

/// `mkDestructHint isGoal type` (Lean v4.38 `Lean/Elab/Tactic/Split.lean`, lean4#17170): suggests
/// `constructor` on goals and `cases` on hypotheses.
pub fn mk_destruct_hint(
    is_goal: bool,
    ty: &lean_types::lean::expr::Expr,
) -> lean_types::lean::message::MessageData {
    let f = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        vec![
            ty.clone().into_obj(),
            lean_obj::Obj::boxed(usize::from(is_goal)),
        ],
        0,
        |m, caps, _| {
            use lean_types::lean::expr::{Expr, ExprView};
            let ty = Expr::cast_ref(&caps[0]);
            let is_goal = caps[1].unbox() != Some(0);
            let is_fn_structure_const = |t: &Expr| -> bool {
                if let ExprView::Const { decl_name, .. } =
                    crate::data::vocab::expr::get_app_fn(t).view()
                {
                    let env = crate::core::rt::core_m::CoreOps::env(m.inner());
                    crate::env::structure::is_structure(env.clone(), decl_name.clone())
                        && !crate::env::structure::get_structure_fields(env, decl_name.clone())
                            .is_empty()
                } else {
                    false
                }
            };
            let kind = if crate::data::vocab::expr::is_app_of(ty, &dotted("And")) {
                Some("conjunction")
            } else if crate::data::vocab::expr::is_app_of(ty, &dotted("Prod")) {
                Some("pair")
            } else if is_fn_structure_const(&crate::data::vocab::expr::get_app_fn(ty)) {
                Some("structure")
            } else {
                None
            };
            let r = match kind {
                Some(k) => crate::data::vocab::message::message_hint_prime(msg(&if is_goal {
                    format!(
                        "If you meant to split this {k} into its components, use the `constructor` tactic instead"
                    )
                } else {
                    format!("If you meant to destruct this {k}, use the `cases` tactic instead")
                })),
                None => nil(),
            };
            Ok(r.into_obj())
        },
    );
    crate::meta::basic_misc::exports::message_data_of_lazy_m(f.into_obj(), LArray::new())
}

/// `mkCasesHint type` (compatibility wrapper).
pub fn mk_cases_hint(ty: &lean_types::lean::expr::Expr) -> lean_types::lean::message::MessageData {
    mk_destruct_hint(false, ty)
}

/// `throwCouldNotSplitGoal mvarId`.
pub fn throw_could_not_split_goal(
    m: &mut lean_types::monad::MetaM<'_>,
    g: &MVarId,
) -> crate::tactic::runtime::TacticResult<List<MVarId>> {
    let ty = crate::tactic::meta::tactic::util::get_type(m, g)?;
    let text = cat(vec![
        msg("Could not split an `if` or `match` expression in the goal"),
        mk_destruct_hint(true, &ty),
        trace_hint(),
    ]);
    crate::tactic::meta::tactic::util::throw_tactic_ex(m, &names::simple("split"), g, Some(&text))
}

/// `throwCouldNotSplitHyp fvarId mvarId`.
pub fn throw_could_not_split_hyp(
    m: &mut lean_types::monad::MetaM<'_>,
    fvar_id: &FVarId,
    g: &MVarId,
) -> crate::tactic::runtime::TacticResult<List<MVarId>> {
    use lean_types::lean::expr::{Expr, ExprApi as _};
    let fvar_type = crate::meta::meta_basic::exports::fvar_id_get_type(m, fvar_id.clone())?;
    let text = cat(vec![
        msg("Could not split an `if` or `match` expression in the type"),
        crate::data::vocab::message_inline::inline_expr(
            fvar_type.clone(),
            lean_obj::Nat::small(30),
        ),
        msg("of `"),
        crate::data::vocab::message_format::of_expr_port(Expr::fvar(fvar_id.clone())),
        msg("`"),
        mk_cases_hint(&fvar_type),
        trace_hint(),
    ]);
    crate::tactic::meta::tactic::util::throw_tactic_ex(m, &names::simple("split"), g, Some(&text))
}

/// `throwCouldNotSplitWildcard fvarIds mvarId`.
pub fn throw_could_not_split_wildcard<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    fvar_ids: &LArray<FVarId>,
    g: &MVarId,
) -> crate::tactic::runtime::TacticResult<T> {
    use lean_types::lean::expr::{Expr, ExprApi as _};
    let note = crate::data::vocab::message::message_note(msg(
        "`split at *` does not attempt to split at non-propositional hypotheses or those on which other hypotheses depend. It may still be possible to manually split a hypothesis using `split at`",
    ));
    let text = if !fvar_ids.is_empty() {
        let fvar_msgs: Vec<_> = fvar_ids
            .iter()
            .map(|f| {
                cat(vec![
                    msg("`"),
                    crate::data::vocab::message_format::of_expr_port(Expr::fvar(f.clone())),
                    msg("`"),
                ])
            })
            .collect();
        let joined =
            crate::data::vocab::message::message_join_sep(List::from_vec(fvar_msgs), msg(", "));
        cat(vec![
            msg("Could not split the goal or any of the following hypotheses: "),
            joined,
            note,
            trace_hint(),
        ])
    } else {
        cat(vec![
            msg(
                "Could not split the goal, and no hypotheses that could be automatically split were found",
            ),
            note,
            trace_hint(),
        ])
    };
    crate::tactic::meta::tactic::util::throw_tactic_ex(m, &names::simple("split"), g, Some(&text))
}

/// `throwMultipleLocationsAt stx simplifyTarget hyps`.
pub fn throw_multiple_locations_at<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    stx: &Syntax,
    simplify_target: bool,
    hyps: &LArray<Syntax>,
) -> crate::tactic::runtime::TacticResult<T> {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let goal_str = if simplify_target { "the goal and " } else { "" };
    let hyp_msgs: Vec<MessageData> = hyps
        .iter()
        .map(|h| {
            cat(vec![
                msg("`"),
                crate::data::vocab::message_format::of_syntax(h.clone()),
                msg("`"),
            ])
        })
        .collect();
    let hyps_str = MessageData::compose(
        if hyps.len() == 1 {
            msg("hypothesis")
        } else {
            msg("hypotheses")
        },
        crate::data::vocab::message::message_and_list(List::from_vec(hyp_msgs)),
    );
    let text = cat(vec![
        msg("Tactic `split` failed: Specifying multiple targets ("),
        msg(goal_str),
        hyps_str,
        msg(") is not supported"),
        crate::data::vocab::message::message_hint_prime(msg(
            "Specify a single target to split, or use `split at *` to split the first target that can be automatically split",
        )),
    ]);
    crate::tactic::calls::throw_error_at(m, stx, text)
}

/// `evalSplit.throwTermUnsupported t loc`: a term to split is not supported; for a local
/// hypothesis named by `t` (and no location), the error hints at `split at t`.
fn throw_term_unsupported(
    t: &mut TacticM<'_>,
    term: &Syntax,
    loc: Option<Syntax>,
) -> TacticResult<()> {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use lean_types::lean::meta::hint::{DiffGranularity, Suggestion, SuggestionApi as _};
    use lean_types::lean::meta::try_this::{
        Suggestion as TryThisSuggestion, SuggestionApi as _, SuggestionText, SuggestionTextApi as _,
    };
    crate::tactic::elab::tactic::basic::with_main_context(t, |t| {
        let mut error =
            msg("Tactic `split` failed: Specifying a term to split is not supported yet");
        if syntax::is_ident(term) {
            let name = syntax::get_id(term);
            if matches!(name.view(), lean_types::init::prelude::NameView::Str { .. })
                && loc.is_none()
            {
                let lctx = {
                    use crate::meta::basic::MetaOps as _;
                    t.inner_mut().inner_mut().lctx().clone()
                };
                if let Some(decl) =
                    crate::data::vocab::local_context::find_from_user_name_q(&lctx, &name)
                        .get()
                        .cloned()
                {
                    use lean_types::lean::local_context::LocalDeclView;
                    let fvar_id = match decl.view() {
                        LocalDeclView::Cdecl { fvar_id, .. }
                        | LocalDeclView::Ldecl { fvar_id, .. } => fvar_id.clone(),
                        LocalDeclView::_Phantom(n, _) => match n {},
                    };
                    let e = lean_types::lean::expr::Expr::fvar(fvar_id);
                    let q = crate::tactic::quote::Q::new(t.inner_mut().inner_mut().inner().ctx());
                    // `(tactic|split at $(mkIdent name):ident)`
                    let stx = q.node(
                        &KIND_SPLIT,
                        vec![
                            q.atom("split"),
                            q.null(vec![]),
                            q.null(vec![q.node_of(
                                &dotted("Lean.Parser.Tactic.location"),
                                vec![
                                    q.atom("at"),
                                    q.node_of(
                                        &dotted("Lean.Parser.Tactic.locationHyp"),
                                        vec![q.null(vec![crate::tactic::quote::mk_ident(&name)])],
                                    ),
                                ],
                            )]),
                        ],
                    );
                    let suggestion = Suggestion::mk(
                        TryThisSuggestion::mk(
                            SuggestionText::tsyntax(
                                dotted("tactic"),
                                lean_types::init::prelude::TSyntax::from_obj(
                                    lean_obj::Value::into_obj(stx),
                                ),
                            ),
                            lean_types::Option::none(),
                            lean_types::Option::none(),
                            lean_types::Option::none(),
                            lean_types::Option::none(),
                            lean_types::Option::none(),
                        ),
                        lean_types::Option::none(),
                        lean_types::Option::none(),
                        DiffGranularity::Auto,
                    );
                    let hint = crate::meta::hint::message_data_hint(
                        t.inner_mut().inner_mut().inner_mut(),
                        cat(vec![
                            msg("To apply `split` at the hypothesis `"),
                            crate::core::rt::message::of_expr(&e),
                            msg("`, use `split at "),
                            crate::core::rt::message::of_expr(&e),
                            msg("`:"),
                        ]),
                        &LArray::from_vec(vec![suggestion]),
                        None,
                        lean_types::Option::none(),
                        false,
                    )?;
                    error = MessageData::compose(error, hint);
                }
            }
        }
        crate::tactic::calls::throw_error_at(t.inner_mut().inner_mut(), term, error)
    })
}

/// `evalSplit`: `split`, `split at h` or `split at *`.
pub fn eval_split(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    // `split $t:term $[at $loc]?`: a term to split is not supported.
    if syntax::is_node_of(stx, KIND_SPLIT.get(), 3) {
        if let Some(term) = syntax::get_optional(&syntax::arg(stx, 1)) {
            let loc = syntax::get_optional(&syntax::arg(stx, 2)).map(|l| syntax::arg(&l, 1));
            let loc = match loc {
                Some(l) => lean_types::Option::some(l),
                None => lean_types::Option::none(),
            };
            return throw_term_unsupported(t, &term, loc.get().cloned());
        }
    }
    let loc_stx = syntax::arg(stx, 2);
    let loc = expand_opt_location(&loc_stx);
    match loc.view() {
        LocationView::Targets {
            hypotheses,
            r#type: simplify_target,
        } => {
            let hyps: Vec<Syntax> = hypotheses.iter().cloned().collect();
            if (!hyps.is_empty() && simplify_target) || hyps.len() > 1 {
                return throw_multiple_locations_at::<()>(
                    t.inner_mut().inner_mut(),
                    &loc_stx,
                    simplify_target,
                    &LArray::from_vec(hyps),
                );
            }
            if simplify_target {
                lift_meta_tactic(t, |m, g| {
                    match crate::tactic::meta::tactic::split::exports::split_target_q(
                        m,
                        g.clone(),
                        true,
                        false,
                    )?
                    .get()
                    {
                        Some(gs) => Ok(gs.clone()),
                        None => throw_could_not_split_goal(m, &g),
                    }
                })
            } else {
                let fvar_id = get_fvar_id(t, &hyps[0])?;
                lift_meta_tactic(t, |m, g| {
                    match crate::tactic::meta::tactic::split::exports::split_local_decl_q(
                        m,
                        g.clone(),
                        fvar_id.clone(),
                    )?
                    .get()
                    {
                        Some(gs) => Ok(gs.clone()),
                        None => throw_could_not_split_hyp(m, &fvar_id, &g),
                    }
                })
            }
        }
        LocationView::Wildcard => lift_meta_tactic(t, |m, g| {
            let fvar_ids: Vec<FVarId> =
                crate::tactic::meta::tactic::util::exports::get_nondep_prop_hyps(m, g.clone())?
                    .iter()
                    .cloned()
                    .collect();
            for f in &fvar_ids {
                if let Some(gs) = crate::tactic::meta::tactic::split::exports::split_local_decl_q(
                    m,
                    g.clone(),
                    f.clone(),
                )?
                .get()
                {
                    return Ok(gs.clone());
                }
            }
            match crate::tactic::meta::tactic::split::exports::split_target_q(
                m,
                g.clone(),
                true,
                false,
            )?
            .get()
            {
                Some(gs) => Ok(gs.clone()),
                None => throw_could_not_split_wildcard::<List<MVarId>>(
                    m,
                    &LArray::from_vec(fvar_ids),
                    &g,
                ),
            }
        }),
    }
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    /// `evalSplit.throwTermUnsupported t loc`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Split.0.Lean.Elab.Tactic.evalSplit.throwTermUnsupported",
        boxed
    )]
    pub fn throw_term_unsupported(
        t: &mut TacticM<'_>,
        term: lean_types::init::prelude::TSyntax,
        loc: lean_types::Option<Syntax>,
    ) -> TacticResult<()> {
        crate::tactic::init_ports();
        // A `TSyntax` is its syntax at runtime.
        let term = Syntax::from_obj(lean_obj::Value::into_obj(term));
        super::throw_term_unsupported(t, &term, loc.get().cloned())
    }

    /// `evalSplit.mkCasesHint type`.
    pub fn mk_cases_hint(
        ty: lean_types::lean::expr::Expr,
    ) -> lean_types::lean::message::MessageData {
        super::mk_cases_hint(&ty)
    }
    /// `evalSplit.throwCouldNotSplitGoal mvarId`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Split.0.Lean.Elab.Tactic.evalSplit.throwCouldNotSplitGoal",
        boxed
    )]
    pub fn throw_could_not_split_goal(
        m: &mut lean_types::monad::MetaM<'_>,
        g: MVarId,
    ) -> TacticResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::throw_could_not_split_goal(m, &g)
    }
    /// `evalSplit.throwCouldNotSplitHyp fvarId mvarId`.
    #[lean_obj::lean_export(
        "_private.Lean.Elab.Tactic.Split.0.Lean.Elab.Tactic.evalSplit.throwCouldNotSplitHyp",
        boxed
    )]
    pub fn throw_could_not_split_hyp(
        m: &mut lean_types::monad::MetaM<'_>,
        fvar_id: FVarId,
        g: MVarId,
    ) -> TacticResult<List<MVarId>> {
        crate::tactic::init_ports();
        super::throw_could_not_split_hyp(m, &fvar_id, &g)
    }
    /// `evalSplit.throwCouldNotSplitWildcard fvarIds mvarId` (its type argument erased).
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Split.0.Lean.Elab.Tactic.evalSplit.throwCouldNotSplitWildcard", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn throw_could_not_split_wildcard(
        m: &mut lean_types::monad::MetaM<'_>,
        fvar_ids: LArray<FVarId>,
        g: MVarId,
    ) -> TacticResult<lean_obj::Obj> {
        crate::tactic::init_ports();
        super::throw_could_not_split_wildcard(m, &fvar_ids, &g)
    }
    /// `evalSplit.throwMultipleLocationsAt stx simplifyTarget hyps` (its type argument erased).
    #[lean_obj::lean_export("_private.Lean.Elab.Tactic.Split.0.Lean.Elab.Tactic.evalSplit.throwMultipleLocationsAt", erased = [3], boxed, red_arg(x0 borrowed, x1, x2, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn throw_multiple_locations_at(
        m: &mut lean_types::monad::MetaM<'_>,
        stx: &Syntax,
        simplify_target: bool,
        hyps: LArray<Syntax>,
    ) -> TacticResult<lean_obj::Obj> {
        crate::tactic::init_ports();
        super::throw_multiple_locations_at(m, stx, simplify_target, &hyps)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.split",
        decl = "Lean.Elab.Tactic.evalSplit",
        lean_src = "Lean/Elab/Tactic/Split.lean:14",
        range = "14:43-38:20",
        selection = "14:47-14:56"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.evalSplit", boxed)]
    pub fn eval_split(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_split(t, &stx)
    }
}
