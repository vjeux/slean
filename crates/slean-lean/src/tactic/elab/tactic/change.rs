//! `Lean.Elab.Tactic.Change` (`Lean/Elab/Tactic/Change.lean`): `elabChange` and the `change`
//! tactic.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_tag, get_main_target, lift_meta_tactic};
use crate::tactic::elab::tactic::elab_term::{
    run_term_elab, throw_unsupported_syntax, with_collecting_new_goals_from,
};
use crate::tactic::elab::tactic::location::{expand_opt_location, with_location};
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LeanStatic, Value};
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageData;
use lean_types::monad::{MetaFamily, MetaM, TacticM};
use lean_types::prelude::*;

static KIND_CHANGE: LeanStatic<Name> = LeanStatic::new();
static NAME_CHANGE: LeanStatic<Name> = LeanStatic::new();

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_CHANGE.set(
        ["Lean", "Parser", "Tactic", "change"]
            .iter()
            .fold(names::anonymous(), |n, s| {
                lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
            }),
    );
    NAME_CHANGE.set(names::simple("change"));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// The error a failed `elabChange` reports, given the pattern and target with their differences
/// exposed (`mkDefeqError`).
#[derive(Clone, Copy)]
pub enum DefeqError {
    /// `elabChangeDefaultError`.
    Change,
    /// `show`'s `simpleError`.
    ShowSimple,
    /// `show`'s `manyError`.
    ShowMany,
}

impl DefeqError {
    fn message(self, p: &Expr, tgt: &Expr) -> MessageData {
        match self {
            DefeqError::Change => m!(
                "'change' tactic failed, pattern",
                indent_expr(p),
                "\nis not definitionally equal to target",
                indent_expr(tgt)
            ),
            DefeqError::ShowSimple => m!(
                slean_version::if_else_ge_4_36!({
                    "`show` tactic failed, pattern"
                } else {
                    "'show' tactic failed, pattern"
                }),
                indent_expr(p),
                "\nis not definitionally equal to target",
                indent_expr(tgt)
            ),
            DefeqError::ShowMany => m!(
                slean_version::if_else_ge_4_36!({
                    "`show` tactic failed, no goals unify with the given pattern.\n\nIn the first goal, the pattern"
                } else {
                    "'show' tactic failed, no goals unify with the given pattern.\n\nIn the first goal, the pattern"
                }),
                indent_expr(p),
                "\nis not definitionally equal to the target",
                indent_expr(tgt),
                "\n(Errors for other goals omitted)"
            ),
        }
    }
}

/// `elabChange e p mkDefeqError`: the pattern `p` elaborated against `e`'s type and unified with
/// `e` (synthetic opaque metavariables assignable); the error is lazy, as Lean's.
pub fn elab_change(
    t: &mut TacticM<'_>,
    e: &Expr,
    p: &Syntax,
    err: DefeqError,
) -> TacticResult<Expr> {
    elab_change_with(t, e, p, Vec::new(), move |_, _, p, e| Ok(err.message(p, e)))
}

/// `elabChange e p mkDefeqError` with any `mkDefeqError`: `err` gets the Lean values `extra` (the
/// lazy message closure's captures) and the pattern and target with their differences exposed.
pub fn elab_change_with(
    t: &mut TacticM<'_>,
    e: &Expr,
    p: &Syntax,
    extra: Vec<lean_obj::Obj>,
    err: impl Fn(&mut MetaM<'_>, &[lean_obj::Obj], &Expr, &Expr) -> MetaResult<MessageData>
    + Send
    + Sync
    + 'static,
) -> TacticResult<Expr> {
    let e2 = e.clone();
    let p_stx = p.clone();
    let p = run_term_elab(
        t,
        |term| {
            let ty = term.inner_mut().infer_type(e2.clone())?;
            let p = crate::elab::term::term_elab_m::elab_term_ensuring_type(
                term,
                p_stx.clone(),
                lean_types::Option::some(ty),
                true,
                true,
                lean_types::Option::none(),
            )?;
            if !term.inner_mut().is_def_eq(p.clone(), e2.clone())? {
                // `PostponeBehavior.partial`.
                crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
                    term,
                    lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(2),
                    false,
                )?;
                let _ = term.inner_mut().is_def_eq(p.clone(), e2.clone())?;
            }
            Ok(p)
        },
        false,
    )?;
    calls::with_assignable_synthetic_opaque(meta(t), |m| -> MetaResult<Expr> {
        if !m.is_def_eq(p.clone(), e.clone())? {
            let mut caps = vec![
                calls::meta_config(m).into_obj(),
                p.clone().into_obj(),
                e.clone().into_obj(),
            ];
            caps.extend(extra);
            let lazy = Closure::from_monadic_fn_with::<MetaFamily>(caps, 0, move |m, c, _| {
                let config = lean_types::lean::meta::basic::Config::cast_ref(&c[0]);
                let r = calls::with_meta_config(m, config, |m| {
                    let pair = crate::meta::check::exports::add_pp_explicit_to_expose_diff(
                        m,
                        Expr::cast_ref(&c[1]).clone(),
                        Expr::cast_ref(&c[2]).clone(),
                    )?;
                    err(m, &c[3..], pair.fst(), pair.snd())
                });
                r.map(|msg: MessageData| msg.into_obj())
                    .map_err(|e: lean_types::lean::exception::Exception| e.into_obj())
            });
            let msg = crate::meta::basic_misc::exports::message_data_of_lazy_m(
                lazy.into_obj(),
                LArray::from_vec(vec![p.clone(), e.clone()]),
            );
            return throw_error(m, msg);
        }
        Ok(m.instantiate_mvars(p.clone()))
    })
}

/// `evalChange`: `change p` or `change p at loc`.
pub fn eval_change(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !syntax::is_node_of(stx, KIND_CHANGE.get(), 3) {
        return throw_unsupported_syntax();
    }
    let new_type = syntax::arg(stx, 1);
    let loc = expand_opt_location(&syntax::arg(stx, 2));
    let (nt1, nt2) = (new_type.clone(), new_type);
    with_location(
        t,
        &loc,
        move |t, h| {
            let h_type = meta(t).get_fvar_decl(&h)?;
            let h_type = match h_type.view() {
                lean_types::lean::local_context::LocalDeclView::Cdecl { r#type, .. }
                | lean_types::lean::local_context::LocalDeclView::Ldecl { r#type, .. } => {
                    r#type.clone()
                }
                _ => unreachable!(),
            };
            let tag = get_main_tag(t)?;
            let (h_ty2, mvars) = with_collecting_new_goals_from(
                t,
                |t| elab_change(t, &h_type, &nt1, DefeqError::Change),
                &tag,
                NAME_CHANGE.get(),
                false,
            )?;
            lift_meta_tactic(t, |m, g| {
                let g2 = crate::tactic::meta::tactic::replace::change_local_decl(
                    m, &g, &h, h_ty2, true,
                )?;
                Ok(List::cons(g2, mvars))
            })
        },
        move |t| {
            let target = get_main_target(t)?;
            let tag = get_main_tag(t)?;
            let (tgt2, mvars) = with_collecting_new_goals_from(
                t,
                |t| elab_change(t, &target, &nt2, DefeqError::Change),
                &tag,
                NAME_CHANGE.get(),
                false,
            )?;
            lift_meta_tactic(t, |m, g| {
                let g2 = crate::tactic::meta::tactic::replace::replace_target_def_eq(m, &g, tgt2)?;
                Ok(List::cons(g2, mvars))
            })
        },
        |t, _| {
            throw_error(
                meta(t),
                calls::string_to_message_data("`change` tactic failed"),
            )
        },
    )
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    pub fn elab_change(
        t: &mut TacticM<'_>,
        e: Expr,
        p: lean_types::init::prelude::TSyntax,
        mk_defeq_error: lean_obj::Obj,
    ) -> TacticResult<Expr> {
        crate::tactic::init_ports();
        let p = Syntax::from_obj(p.into_obj());
        super::elab_change_with(t, &e, &p, vec![mk_defeq_error], |m, extra, a, b| {
            Closure::from_obj(extra[0].clone())
                .call(m, vec![a.clone().into_obj(), b.clone().into_obj()])
                .map(MessageData::from_obj)
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    pub fn elab_change_default_error(
        _m: &mut lean_types::monad::MetaM<'_>,
        p: Expr,
        tgt: Expr,
    ) -> crate::meta::imports::MetaResult<MessageData> {
        crate::tactic::init_ports();
        Ok(DefeqError::Change.message(&p, &tgt))
    }

    /// `change` can be used to replace the main goal or its hypotheses with
    /// different, yet definitionally equal, goal or hypotheses.
    ///
    /// For example, if `n : Nat` and the current goal is `⊢ n + 2 = 2`, then
    /// ```lean
    /// change _ + 1 = _
    /// ```
    /// changes the goal to `⊢ n + 1 + 1 = 2`.
    ///
    /// The tactic also applies to hypotheses. If `h : n + 2 = 2` and `h' : n + 3 = 4`
    /// are hypotheses, then
    /// ```lean
    /// change _ + 1 = _ at h h'
    /// ```
    /// changes their types to be `h : n + 1 + 1 = 2` and `h' : n + 2 + 1 = 4`.
    ///
    /// Change is like `refine` in that every placeholder needs to be solved for by unification,
    /// but using named placeholders or `?_` results in `change` to creating new goals.
    ///
    /// The tactic `show e` is interchangeable with `change e`, where the pattern `e` is applied to
    /// the main goal.
    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.change",
        decl = "Lean.Elab.Tactic.evalChange",
        lean_src = "Lean/Elab/Tactic/Change.lean:72",
        doc
    )]
    pub fn eval_change(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_change(t, &stx)
    }
}
