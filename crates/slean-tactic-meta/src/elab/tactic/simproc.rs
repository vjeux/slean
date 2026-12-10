//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Simproc` (Lean/Elab/Tactic/Simproc.lean): the
//! `simproc_pattern%` command, which registers a `Simproc` or `DSimproc` under the
//! discrimination-tree keys of a pattern term.
//!
//! `Command.elabSimprocPatternBuiltin` (`builtin_simproc_pattern%`, used only to build Lean
//! itself) stays compiled. `elabSimprocPattern` (the `MetaM` one) is not exported: its last name
//! component clashes with the command's, and only this module calls it.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::OptionApi as _;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::{CommandM, CoreM, MetaM, TermFamily};

use lean_calls::lean::elab::tactic::simproc as orig;

type Res<T> = Result<T, Exception>;

slean_sym::name! {
    N_SIMPROC = "Lean.Meta.Simp.Simproc",
    N_DSIMPROC = "Lean.Meta.Simp.DSimproc",
    K_SIMPROC_PATTERN = "Lean.Parser.simprocPattern",
}

/// `elabSimprocPattern stx`: the pattern term, elaborated in a fresh `TermElabM` with its
/// synthetic metavariables synthesized (postponing).
pub fn elab_simproc_pattern(m: &mut MetaM<'_>, stx: &Syntax) -> Res<Expr> {
    use lean_types::ProdApi as _;
    let stx = stx.clone();
    let go = Closure::from_monadic_fn::<TermFamily>(0, move |t, _| {
        (|| -> Res<Expr> {
            let pattern = lean_calls::lean::elab::term::term_elab_m::elab_term(
                t,
                stx.clone(),
                lean_types::Option::none(),
                true,
                true,
            )?;
            // `postpone := .yes`
            let _ =
                lean_calls::lean::elab::synthetic_m_vars::synthesize_synthetic_m_vars(t, 0, false)?;
            Ok(pattern)
        })()
        .map(Value::into_obj)
        .map_err(Value::into_obj)
    });
    let st = lean_calls::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let r: lean_types::Prod<Expr, lean_types::lean::elab::term::term_elab_m::TermState> =
        lean_calls::lean::elab::term::term_elab_m::run(
            m,
            go.into_obj(),
            slean_meta::mk_iff::default_term_context(),
            st,
        )?;
    Ok(r.fst().clone())
}

/// `elabSimprocKeys stx`: the discrimination-tree path of the pattern `stx`, under simp's global
/// configuration.
pub fn elab_simproc_keys(
    m: &mut MetaM<'_>,
    stx: &Syntax,
) -> Res<LArray<lean_types::lean::meta::discr_tree::types::Key>> {
    let pattern = elab_simproc_pattern(m, stx)?;
    slean_simp::simp_theorems::with_simp_global_config(m, |m| {
        slean_meta::discr_tree::main::mk_path(m, pattern, false)
    })
}

/// `checkSimprocType declName`: whether `declName` is a `DSimproc` (else a `Simproc`; any other
/// type is an error).
pub fn check_simproc_type(c: &mut CoreM<'_>, decl_name: &Name) -> Res<bool> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::expr::ExprView;
    let decl = orig::get_const_info_at_check_simproc_type(c, decl_name.clone())?;
    let ty = lean_calls::lean::declaration::to_constant_val(&decl)
        .r#type()
        .clone();
    if let ExprView::Const { decl_name: n, .. } = ty.view() {
        if n == N_SIMPROC.get() {
            return Ok(false);
        }
        if n == N_DSIMPROC.get() {
            return Ok(true);
        }
    }
    let msg = slean_core::m!(
        "Unexpected type for simproc pattern: Expected `",
        lean_calls::lean::message::of_const_name(N_SIMPROC.get().clone(), false),
        "` or `",
        lean_calls::lean::message::of_const_name(N_DSIMPROC.get().clone(), false),
        "`, but `",
        slean_core::rt::message::of_name(decl_name),
        "` has type",
        slean_core::rt::message::indent_expr(&ty)
    );
    crate::helpers::throw_error_core(c, msg)
}

/// `Command.elabSimprocPattern`: `simproc_pattern% $pattern => $declName`.
pub fn command_elab_simproc_pattern(m: &mut CommandM<'_>, stx: &Syntax) -> Res<()> {
    if !slean_tactic::syntax::is_of_kind(stx, K_SIMPROC_PATTERN.get()) {
        return Err(slean_elab::exception::unsupported_syntax_exception());
    }
    let pattern = slean_tactic::syntax::arg(stx, 1).clone();
    let decl_name = slean_tactic::syntax::arg(stx, 3).clone();
    let x = Closure::from_monadic_fn::<TermFamily>(0, move |t, _| {
        (|| -> Res<()> {
            let decl_name =
                lean_calls::lean::reserved_name_action::realize_global_const_no_overload(
                    t.inner_mut().inner_mut(),
                    decl_name.clone(),
                )?;
            let _ = check_simproc_type(t.inner_mut().inner_mut(), &decl_name)?;
            let keys = elab_simproc_keys(t.inner_mut(), &pattern)?;
            lean_calls::lean::meta::tactic::simp::simproc::register_simproc(
                t.inner_mut().inner_mut(),
                decl_name,
                keys,
            )
            .map(drop)
        })()
        .map(|()| Obj::boxed(0))
        .map_err(Value::into_obj)
    });
    let _: Obj = lean_calls::lean::elab::command::lift_term_elab_m(m, x.into_obj())?;
    Ok(())
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    pub fn elab_simproc_keys(
        m: &mut MetaM<'_>,
        stx: Syntax,
    ) -> Res<LArray<lean_types::lean::meta::discr_tree::types::Key>> {
        super::elab_simproc_keys(m, &stx)
    }

    pub fn check_simproc_type(c: &mut CoreM<'_>, decl_name: Name) -> Res<bool> {
        super::check_simproc_type(c, &decl_name)
    }

    pub fn command_elab_simproc_pattern(m: &mut CommandM<'_>, stx: Syntax) -> Res<()> {
        super::command_elab_simproc_pattern(m, &stx)
    }

    pub fn elab_simproc_pattern(m: &mut MetaM<'_>, stx: Syntax) -> Res<Expr> {
        super::elab_simproc_pattern(m, &stx)
    }
}
