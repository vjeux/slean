//! `Lean.Elab.Tactic.Guard` (`Lean/Elab/Tactic/Guard.lean`): the `guard_expr`, `guard_target` and
//! `guard_hyp` tactics (and their `conv` forms).
//!
//! Not ported yet (the compiled originals run): the `#guard_expr` and `#guard` commands.

use crate::core::rt::message::indent_expr;
use crate::m;
use crate::meta::basic::{MetaOps, TransparencyMode};
use crate::meta::imports::MetaResult;
use crate::meta::term::TermOps;
use crate::tactic::calls;
use crate::tactic::elab::tactic::basic::{get_main_target, with_main_context};
use crate::tactic::elab::tactic::conv::basic::get_lhs;
use crate::tactic::elab::tactic::elab_term::{elab_term, get_fvar_id, throw_unsupported_syntax};
use crate::tactic::meta::tactic::util::throw_error;
use crate::tactic::names;
use crate::tactic::runtime::TacticResult;
use crate::tactic::syntax;
use lean_obj::LeanStatic;
use lean_obj::Value as _;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::expr::Expr;
use lean_types::lean::local_context::LocalDeclView;
use lean_types::monad::{MetaM, TacticM, TermM};
use lean_types::prelude::*;

static KIND_GUARD_EXPR: LeanStatic<Name> = LeanStatic::new();
static KIND_GUARD_EXPR_CONV: LeanStatic<Name> = LeanStatic::new();
static KIND_GUARD_TARGET: LeanStatic<Name> = LeanStatic::new();
static KIND_GUARD_TARGET_CONV: LeanStatic<Name> = LeanStatic::new();
static KIND_GUARD_HYP: LeanStatic<Name> = LeanStatic::new();
static KIND_GUARD_HYP_CONV: LeanStatic<Name> = LeanStatic::new();
static KIND_GUARD_CMD: LeanStatic<Name> = LeanStatic::new();
static KIND_GUARD_EXPR_CMD: LeanStatic<Name> = LeanStatic::new();
static KINDS_R: LeanStatic<Name> = LeanStatic::new();

fn dotted(parts: &[&str]) -> Name {
    parts.iter().fold(names::anonymous(), |n, s| {
        lean_types::init::prelude::Name::str(n, lean_obj::LString::new(s))
    })
}

/// The module's closed terms, built once at initialization.
pub fn init() {
    KIND_GUARD_EXPR.set(dotted(&["Lean", "Parser", "Tactic", "guardExpr"]));
    KIND_GUARD_EXPR_CONV.set(dotted(&["Lean", "Parser", "Tactic", "guardExprConv"]));
    KIND_GUARD_TARGET.set(dotted(&["Lean", "Parser", "Tactic", "guardTarget"]));
    KIND_GUARD_TARGET_CONV.set(dotted(&["Lean", "Parser", "Tactic", "guardTargetConv"]));
    KIND_GUARD_HYP.set(dotted(&["Lean", "Parser", "Tactic", "guardHyp"]));
    KIND_GUARD_HYP_CONV.set(dotted(&["Lean", "Parser", "Tactic", "guardHypConv"]));
    KIND_GUARD_CMD.set(dotted(&["Lean", "Parser", "Command", "guardCmd"]));
    KIND_GUARD_EXPR_CMD.set(dotted(&["Lean", "Parser", "Command", "guardExprCmd"]));
    KINDS_R.set(dotted(&["Lean", "Parser"]));
}

fn meta<'a, 'b>(t: &'a mut TacticM<'b>) -> &'a mut MetaM<'b> {
    t.inner_mut().inner_mut()
}

/// `GuardExpr.MatchKind`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum MatchKind {
    /// `==` after stripping `MData`.
    Syntactic,
    /// `isDefEqGuarded` at the transparency.
    DefEq(TransparencyMode),
    /// `Expr.eqv`.
    AlphaEq,
}

/// `colon.toMatchKind`, `colonEq.toMatchKind`, `equal.toMatchKind`: the alternative node under
/// `colon`/`colonEq`/`equal` (`…R`, `…D`, `…S`, `…A`).
fn to_match_kind(stx: &Syntax, base: &str) -> Option<MatchKind> {
    let alt = syntax::arg(stx, 0);
    let k = syntax::kind(&alt);
    let suffix = match k.view() {
        lean_types::init::prelude::NameView::Str { pre, str }
            if calls::name_beq(pre, KINDS_R.get()) =>
        {
            str.as_str().to_string()
        }
        _ => return None,
    };
    if !calls::name_beq(&syntax::kind(stx), &dotted(&["Lean", "Parser", base])) {
        return None;
    }
    let rest = suffix.strip_prefix(base)?;
    match rest {
        "R" => Some(MatchKind::DefEq(TransparencyMode::Reducible)),
        "D" => Some(MatchKind::DefEq(TransparencyMode::Default)),
        "S" => Some(MatchKind::Syntactic),
        "A" => Some(MatchKind::AlphaEq),
        _ => None,
    }
}

/// `MatchKind.isEq a b`.
pub fn match_kind_is_eq(m: &mut MetaM<'_>, mk: MatchKind, a: &Expr, b: &Expr) -> MetaResult<bool> {
    match mk {
        // `==` on `Expr` is `Expr.eqv`.
        MatchKind::Syntactic => Ok(calls::expr_eqv(
            &crate::data::vocab::expr::consume_mdata(a),
            &crate::data::vocab::expr::consume_mdata(b),
        )),
        MatchKind::AlphaEq => Ok(calls::expr_eqv(a, b)),
        MatchKind::DefEq(red) => calls::without_modifying_state(m, |m| {
            m.with_transparency(red, |m| calls::is_def_eq_guarded(m, a.clone(), b.clone()))
        }),
    }
}

/// `MatchKind.toStringDescr`.
pub fn match_kind_descr(mk: MatchKind) -> &'static str {
    match mk {
        MatchKind::Syntactic => "syntactically equal to",
        MatchKind::DefEq(TransparencyMode::Default) => "definitionally equal to",
        MatchKind::DefEq(TransparencyMode::All) => {
            "definitionally equal (unfolding all constants) to"
        }
        MatchKind::DefEq(TransparencyMode::Reducible) => {
            "definitionally equal (unfolding reducible constants) to"
        }
        MatchKind::DefEq(TransparencyMode::Instances) => {
            "definitionally equal (unfolding instance_reducible) to"
        }
        MatchKind::DefEq(TransparencyMode::None) => {
            "definitionally equal (not unfolding any constants) to"
        }
        MatchKind::DefEq(_) => {
            "definitionally equal (unfolding instance_reducible and implicit_reducible) to"
        }
        MatchKind::AlphaEq => "alpha-equivalent to",
    }
}

/// `elabAndEvalMatchKind mk a b`.
pub fn elab_and_eval_match_kind(
    t: &mut TermM<'_>,
    mk: MatchKind,
    a: &Syntax,
    b: &Syntax,
) -> MetaResult<bool> {
    use lean_types::lean::elab::term::term_elab_m::ContextApi as TermContextApi;
    let ctx = t.context().clone().with_err_to_sorry(false);
    t.with_term_ctx(&ctx, |t| {
        let a = crate::elab::term::term_elab_m::elab_term(
            t,
            a.clone(),
            lean_types::Option::none(),
            true,
            false,
        )?;
        let b = crate::elab::term::term_elab_m::elab_term(
            t,
            b.clone(),
            lean_types::Option::none(),
            true,
            false,
        )?;
        let ta = t.inner_mut().infer_type(a.clone())?;
        let tb = t.inner_mut().infer_type(b.clone())?;
        let _ = calls::is_def_eq_guarded(t.inner_mut(), ta, tb)?;
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
            t,
            lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(1),
            false,
        )?;
        let a = t.inner_mut().instantiate_mvars(a);
        let b = t.inner_mut().instantiate_mvars(b);
        match_kind_is_eq(t.inner_mut(), mk, &a, &b)
    })
}

/// `evalGuardExpr`: `guard_expr r = p` (tactic and conv).
pub fn eval_guard_expr(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !(syntax::is_node_of(stx, KIND_GUARD_EXPR.get(), 4)
        || syntax::is_node_of(stx, KIND_GUARD_EXPR_CONV.get(), 4))
    {
        return throw_unsupported_syntax();
    }
    let (r, eq, p) = (
        syntax::arg(stx, 1),
        syntax::arg(stx, 2),
        syntax::arg(stx, 3),
    );
    with_main_context(t, |t| {
        let Some(mk) = to_match_kind(&eq, "equal") else {
            return throw_unsupported_syntax();
        };
        let res = elab_and_eval_match_kind(t.inner_mut(), mk, &r, &p)?;
        if !res {
            let msg = m!(
                "Failed: `",
                r.clone(),
                "` is not ",
                match_kind_descr(mk),
                " `",
                p.clone(),
                "`"
            );
            return throw_error(meta(t), msg);
        }
        Ok(())
    })
}

/// `evalGuardTarget`: `guard_target = r` (the target, or the left-hand side in conv mode).
pub fn eval_guard_target(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    let conv = syntax::is_node_of(stx, KIND_GUARD_TARGET_CONV.get(), 3);
    if !(conv || syntax::is_node_of(stx, KIND_GUARD_TARGET.get(), 3)) {
        return throw_unsupported_syntax();
    }
    let (eq, r) = (syntax::arg(stx, 1), syntax::arg(stx, 2));
    with_main_context(t, |t| {
        let tgt = if conv {
            get_lhs(t)?
        } else {
            get_main_target(t)?
        };
        let tgt = meta(t).instantiate_mvars(tgt);
        let ty = meta(t).infer_type(tgt.clone())?;
        let r = elab_term(t, &r, Some(ty), false)?;
        let Some(mk) = to_match_kind(&eq, "equal") else {
            return throw_unsupported_syntax();
        };
        if !match_kind_is_eq(meta(t), mk, &r, &tgt)? {
            let msg = m!(
                "The main goal is",
                indent_expr(&tgt),
                "\nbut was expected to be",
                indent_expr(&r)
            );
            return throw_error(meta(t), msg);
        }
        Ok(())
    })
}

/// `evalGuardHyp`: `guard_hyp h : ty := val` (tactic and conv).
pub fn eval_guard_hyp(t: &mut TacticM<'_>, stx: &Syntax) -> TacticResult<()> {
    if !(syntax::is_node_of(stx, KIND_GUARD_HYP.get(), 4)
        || syntax::is_node_of(stx, KIND_GUARD_HYP_CONV.get(), 4))
    {
        return throw_unsupported_syntax();
    }
    let h = syntax::arg(stx, 1);
    let ty_group = syntax::arg(stx, 2);
    let val_group = syntax::arg(stx, 3);
    let opt_pair = |g: &Syntax| -> Option<(Syntax, Syntax)> {
        (syntax::num_args(g) == 2).then(|| (syntax::arg(g, 0), syntax::arg(g, 1)))
    };
    with_main_context(t, |t| {
        let fvar_id = get_fvar_id(t, &h)?;
        let lctx = meta(t).lctx().clone();
        let Some(decl) = crate::data::vocab::local_context::find_q(lctx, fvar_id.clone())
            .get()
            .cloned()
        else {
            let msg = m!("Hypothesis `", h.clone(), "` not found");
            return throw_error(meta(t), msg);
        };
        let (dty, dval) = match decl.view() {
            LocalDeclView::Cdecl { r#type, .. } => (r#type.clone(), None),
            // `value?`: a nondependent `let` (a `have`) has none.
            LocalDeclView::Ldecl {
                r#type,
                value,
                nondep,
                ..
            } => (r#type.clone(), (!nondep).then(|| value.clone())),
            _ => unreachable!(),
        };
        if let Some((c, p)) = opt_pair(&ty_group) {
            let Some(mk) = to_match_kind(&c, "colon") else {
                return throw_unsupported_syntax();
            };
            let e = elab_term(t, &p, None, false)?;
            let hty = meta(t).instantiate_mvars(dty.clone());
            if !match_kind_is_eq(meta(t), mk, &e, &hty)? {
                let msg = m!(
                    "Hypothesis `",
                    h.clone(),
                    "` has type",
                    indent_expr(&hty),
                    "\nbut was expected to have type",
                    indent_expr(&e)
                );
                return throw_error(meta(t), msg);
            }
        }
        match (dval, opt_pair(&val_group)) {
            (None, Some(_)) => {
                let msg = m!("`", h.clone(), "` is not a let binding");
                throw_error(meta(t), msg)
            }
            (Some(_), None) => {
                let msg = m!("`", h.clone(), "` is a let binding");
                throw_error(meta(t), msg)
            }
            (Some(hval), Some((eq, val))) => {
                let Some(mk) = to_match_kind(&eq, "colonEq") else {
                    return throw_unsupported_syntax();
                };
                let e = elab_term(t, &val, Some(dty), false)?;
                let hval = meta(t).instantiate_mvars(hval);
                if !match_kind_is_eq(meta(t), mk, &e, &hval)? {
                    let msg = m!(
                        "Hypothesis `",
                        h.clone(),
                        "` has value",
                        indent_expr(&hval),
                        "\nbut was expected to have value",
                        indent_expr(&e)
                    );
                    return throw_error(meta(t), msg);
                }
                Ok(())
            }
            (None, None) => Ok(()),
        }
    })
}

lean_obj::import! {
    // `Meta.evalExpr α expectedType value safety checkMeta` (`_redArg`: no `α`).
    #[slot]
    fn eval_expr(m: &mut MetaM<'_>, expected_type: Expr, value: Expr, safety: u8, check_meta: bool) -> core::result::Result<lean_obj::Obj, lean_types::lean::exception::Exception> = "l_Lean_Meta_evalExpr___redArg"(expected_type, value, safety, check_meta, m..4);
}

/// `evalGuardCmd`: `#guard e`, for `e : Bool` evaluating to `true`.
pub fn eval_guard_cmd(c: &mut lean_types::monad::CommandM<'_>, stx: &Syntax) -> MetaResult<()> {
    if !syntax::is_node_of(stx, KIND_GUARD_CMD.get(), 2) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    crate::tactic::elab::deriving::util::cmd::lift_term(
        c,
        vec![syntax::arg(stx, 1).into_obj()],
        |t, caps| {
            let bool_c = Expr::r#const(dotted(&["Bool"]), lean_types::List::nil());
            let e = crate::elab::term::term_elab_m::elab_term_ensuring_type(
                t,
                Syntax::cast_ref(&caps[0]).clone(),
                lean_types::Option::some(bool_c.clone()),
                true,
                true,
                lean_types::Option::none(),
            )?;
            crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(t, false)?;
            let e = t.inner_mut().instantiate_mvars(e);
            let mvars = crate::meta::collect_mvars::get_mvars(t.inner_mut(), &e)?;
            if mvars.is_empty() {
                // `DefinitionSafety.safe`
                let v = eval_expr(t.inner_mut(), bool_c, e.clone(), 1, false)?;
                if v.unbox() != Some(1) {
                    return crate::tactic::meta::tactic::util::throw_error(
                        t.inner_mut(),
                        m!(
                            "Expression",
                            crate::core::rt::message::indent_expr(&e),
                            "\ndid not evaluate to `true`"
                        ),
                    );
                }
            } else {
                crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
                    t,
                    &lean_obj::LArray::from_vec(mvars),
                    lean_types::Option::none(),
                )?;
            }
            Ok(crate::tactic::elab::deriving::util::cmd::unit())
        },
    )
    .map(drop)
}

/// `evalGuardExprCmd`: `#guard_expr a = b` (or `=~`, `=ₛ`, `=ₐ`).
pub fn eval_guard_expr_cmd(
    c: &mut lean_types::monad::CommandM<'_>,
    stx: &Syntax,
) -> MetaResult<()> {
    use lean_obj::closure::Closure;
    use lean_obj::{Obj, Value};
    if !syntax::is_node_of(stx, KIND_GUARD_EXPR_CMD.get(), 4) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let (r, eq, p) = (
        syntax::arg(stx, 1),
        syntax::arg(stx, 2),
        syntax::arg(stx, 3),
    );
    let caps = vec![r.into_obj(), eq.into_obj(), p.into_obj()];
    let k = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(caps, 1, |t, c, _| {
        let (r, eq, p) = (
            Syntax::cast_ref(&c[0]),
            Syntax::cast_ref(&c[1]),
            Syntax::cast_ref(&c[2]),
        );
        let run = |t: &mut TermM<'_>| -> MetaResult<()> {
            let Some(mk) = to_match_kind(eq, "equal") else {
                return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
            };
            if !elab_and_eval_match_kind(t, mk, r, p)? {
                return crate::tactic::meta::tactic::util::throw_error(
                    t.inner_mut(),
                    m!(
                        "Failed: `",
                        crate::core::rt::message::of_syntax(r),
                        "` is not ",
                        match_kind_descr(mk),
                        " `",
                        crate::core::rt::message::of_syntax(p),
                        "`"
                    ),
                );
            }
            Ok(())
        };
        run(t).map(|()| Obj::boxed(0)).map_err(|e| e.into_obj())
    });
    crate::elab::command::run_term_elab_m(c, k.into_obj()).map(drop)
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
pub mod exports {
    use super::*;

    fn mk_of_lean(mk: &lean_types::lean::elab::tactic::guard::MatchKind) -> MatchKind {
        use lean_types::lean::elab::tactic::guard::MatchKindView;
        match mk.view() {
            MatchKindView::Syntactic => MatchKind::Syntactic,
            MatchKindView::DefEq { red } => MatchKind::DefEq(red),
            _ => MatchKind::AlphaEq,
        }
    }

    fn mk_to_lean(mk: MatchKind) -> lean_types::lean::elab::tactic::guard::MatchKind {
        use lean_types::lean::elab::tactic::guard::{MatchKind as L, MatchKindApi};
        match mk {
            MatchKind::Syntactic => L::syntactic(),
            MatchKind::DefEq(red) => L::def_eq(red),
            MatchKind::AlphaEq => L::alpha_eq(),
        }
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.MatchKind.isEq", boxed)]
    pub fn match_kind_is_eq(
        m: &mut MetaM<'_>,
        a: Expr,
        b: Expr,
        mk: &lean_types::lean::elab::tactic::guard::MatchKind,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        super::match_kind_is_eq(m, mk_of_lean(mk), &a, &b)
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.MatchKind.toStringDescr", boxed)]
    pub fn match_kind_to_string_descr(
        mk: &lean_types::lean::elab::tactic::guard::MatchKind,
    ) -> lean_obj::LString {
        crate::tactic::init_ports();
        lean_obj::LString::new(super::match_kind_descr(mk_of_lean(mk)))
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.colon.toMatchKind")]
    pub fn colon_to_match_kind(
        stx: lean_types::init::prelude::TSyntax,
    ) -> lean_types::Option<lean_types::lean::elab::tactic::guard::MatchKind> {
        crate::tactic::init_ports();
        lean_types::Option::from_option(
            super::to_match_kind(&Syntax::from_obj(stx.into_obj()), "colon").map(mk_to_lean),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.colonEq.toMatchKind")]
    pub fn colon_eq_to_match_kind(
        stx: lean_types::init::prelude::TSyntax,
    ) -> lean_types::Option<lean_types::lean::elab::tactic::guard::MatchKind> {
        crate::tactic::init_ports();
        lean_types::Option::from_option(
            super::to_match_kind(&Syntax::from_obj(stx.into_obj()), "colonEq").map(mk_to_lean),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.equal.toMatchKind")]
    pub fn equal_to_match_kind(
        stx: lean_types::init::prelude::TSyntax,
    ) -> lean_types::Option<lean_types::lean::elab::tactic::guard::MatchKind> {
        crate::tactic::init_ports();
        lean_types::Option::from_option(
            super::to_match_kind(&Syntax::from_obj(stx.into_obj()), "equal").map(mk_to_lean),
        )
    }

    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.elabAndEvalMatchKind", boxed)]
    pub fn elab_and_eval_match_kind(
        t: &mut TermM<'_>,
        mk: lean_types::lean::elab::tactic::guard::MatchKind,
        a: lean_types::init::prelude::TSyntax,
        b: lean_types::init::prelude::TSyntax,
    ) -> MetaResult<bool> {
        crate::tactic::init_ports();
        let (a, b) = (
            Syntax::from_obj(a.into_obj()),
            Syntax::from_obj(b.into_obj()),
        );
        super::elab_and_eval_match_kind(t, mk_of_lean(&mk), &a, &b)
    }

    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.guardCmd",
        decl = "Lean.Elab.Tactic.GuardExpr.evalGuardCmd",
        lean_src = "Lean/Elab/Tactic/Guard.lean:146",
        range = "146:0-158:31",
        selection = "146:4-146:16"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.evalGuardCmd", boxed)]
    pub fn eval_guard_cmd(c: &mut lean_types::monad::CommandM<'_>, stx: Syntax) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::eval_guard_cmd(c, &stx)
    }

    #[lean_obj::builtin_command_elab(
        "Lean.Parser.Command.guardExprCmd",
        decl = "Lean.Elab.Tactic.GuardExpr.evalGuardExprCmd",
        lean_src = "Lean/Elab/Tactic/Guard.lean:136",
        range = "136:0-143:31",
        selection = "136:4-136:20"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.evalGuardExprCmd", boxed)]
    pub fn eval_guard_expr_cmd(
        c: &mut lean_types::monad::CommandM<'_>,
        stx: Syntax,
    ) -> MetaResult<()> {
        crate::tactic::init_ports();
        super::eval_guard_expr_cmd(c, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.guardExpr",
        decl = "Lean.Elab.Tactic.GuardExpr.evalGuardExpr",
        lean_src = "Lean/Elab/Tactic/Guard.lean:75",
        range = "75:0-82:31",
        selection = "75:4-75:17"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.evalGuardExpr", boxed)]
    pub fn eval_guard_expr(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_guard_expr(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.guardTarget",
        decl = "Lean.Elab.Tactic.GuardExpr.evalGuardTarget",
        lean_src = "Lean/Elab/Tactic/Guard.lean:89",
        range = "89:0-99:31",
        selection = "89:4-89:19"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.evalGuardTarget", boxed)]
    pub fn eval_guard_target(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_guard_target(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.guardHyp",
        decl = "Lean.Elab.Tactic.GuardExpr.evalGuardHyp",
        lean_src = "Lean/Elab/Tactic/Guard.lean:106",
        range = "106:0-130:31",
        selection = "106:4-106:16"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.evalGuardHyp", boxed)]
    pub fn eval_guard_hyp(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_guard_hyp(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.guardExprConv",
        decl = "Lean.Elab.Tactic.GuardExpr.evalGuardExprConv",
        lean_src = "Lean/Elab/Tactic/Guard.lean:86",
        range = "86:0-86:47",
        selection = "86:4-86:21"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.evalGuardExprConv", boxed)]
    pub fn eval_guard_expr_conv(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_guard_expr(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.guardTargetConv",
        decl = "Lean.Elab.Tactic.GuardExpr.evalGuardTargetConv",
        lean_src = "Lean/Elab/Tactic/Guard.lean:103",
        range = "103:0-103:51",
        selection = "103:4-103:23"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.evalGuardTargetConv", boxed)]
    pub fn eval_guard_target_conv(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_guard_target(t, &stx)
    }

    #[lean_obj::builtin_tactic(
        "Lean.Parser.Tactic.guardHypConv",
        decl = "Lean.Elab.Tactic.GuardExpr.evalGuardHypConv",
        lean_src = "Lean/Elab/Tactic/Guard.lean:133",
        range = "133:0-133:45",
        selection = "133:4-133:20"
    )]
    #[lean_obj::lean_export("Lean.Elab.Tactic.GuardExpr.evalGuardHypConv", boxed)]
    pub fn eval_guard_hyp_conv(t: &mut TacticM<'_>, stx: Syntax) -> TacticResult<()> {
        crate::tactic::init_ports();
        super::eval_guard_hyp(t, &stx)
    }
}
