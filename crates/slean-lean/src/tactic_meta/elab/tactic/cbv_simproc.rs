//! Port of Lean v4.36.0's `Lean.Elab.Tactic.CbvSimproc` (Lean/Elab/Tactic/CbvSimproc.lean): the
//! `cbv_simproc_pattern%` command, which registers a `Sym.Simp.Simproc` for `cbv` under the
//! discrimination-tree keys of a pattern term.
//!
//! `Command.elabCbvSimprocPatternBuiltin` (`builtin_cbv_simproc_pattern%`, used to build Lean
//! itself) declares a builtin initializer registering the simproc. `elabCbvSimprocPattern` (the
//! `MetaM` one) is not exported: its last name component clashes with the command's, and only this
//! module calls it.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, NameApi as _, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::{CommandM, CoreM, MetaM, TermFamily};
use lean_types::{ListApi as _, OptionApi as _};

type Res<T> = Result<T, Exception>;

crate::name! {
    N_SIMPROC = "Lean.Meta.Sym.Simp.Simproc",
    K_CBV_SIMPROC_PATTERN = "Lean.Parser.cbvSimprocPattern",
    K_CBV_SIMPROC_PATTERN_BUILTIN = "Lean.Parser.cbvSimprocPatternBuiltin",
    N_REGISTER_BUILTIN_CBV_SIMPROC = "Lean.Meta.Tactic.Cbv.registerBuiltinCbvSimproc",
    N_LIST_TO_ARRAY = "List.toArray",
    N_LIST_NIL = "List.nil",
    N_LIST_CONS = "List.cons",
    N_DISCR_TREE_KEY = "Lean.Meta.DiscrTree.Key",
}

/// `elabCbvSimprocPattern stx`: the pattern term, elaborated in a fresh `TermElabM`
/// (`Term.TermElabM.run` on `{}`) with its synthetic metavariables synthesized (postponing).
pub fn elab_cbv_simproc_pattern(m: &mut MetaM<'_>, stx: &Syntax) -> Res<Expr> {
    use lean_types::ProdApi as _;
    let stx = stx.clone();
    let go = Closure::from_monadic_fn_local::<TermFamily>(0, move |t, _| {
        (|| -> Res<Expr> {
            let pattern = crate::elab::term::term_elab_m::elab_term(
                t,
                stx.clone(),
                lean_types::Option::none(),
                true,
                true,
            )?;
            // `postpone := .yes`
            let _ = crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
                t,
                lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(0),
                false,
            )?;
            Ok(pattern)
        })()
        .map(Value::into_obj)
        .map_err(Value::into_obj)
    });
    let st = crate::lean_globals::lean::elab::term::term_elab_m::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let r: lean_types::Prod<Expr, lean_types::lean::elab::term::term_elab_m::TermState> =
        ::lean_obj::retype(crate::elab::term::term_elab_m::term_elab_m_run(
            m,
            go.into_obj(),
            crate::meta::mk_iff::default_term_context(),
            st,
        )?);
    Ok(r.fst().clone())
}

/// `mkSimprocPatternFromExpr e`: the `Sym` pattern of `e`'s metavariables abstracted, turned
/// from a lambda telescope into a forall one and given to `mkPatternFromExpr` as the type of a
/// fresh metavariable.
pub fn mk_simproc_pattern_from_expr(
    m: &mut MetaM<'_>,
    e: Expr,
) -> Res<lean_types::lean::meta::sym::pattern::Pattern> {
    use lean_types::lean::meta::basic::AbstractMVarsResultApi as _;
    let result = crate::meta::abstract_mvars::exports::abstract_mvars(m, e, true)?;
    let forall_expr = crate::meta::imports::lambda_telescope_imp(
        m,
        result.expr().clone(),
        true,
        false,
        true,
        false,
        None,
        false,
        |m, args, body| {
            crate::meta::binding::exports::mk_forall_fvars(
                m,
                &LArray::from_vec(args.to_vec()),
                body,
                false,
                true,
                true,
                lean_types::lean::expr::BinderInfo::from_repr(1), // `.implicit`
            )
        },
    )?;
    let term = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m,
        lean_types::Option::some(forall_expr),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0), // `.natural`
        Name::anonymous(),
    )?;
    let level_params = lean_types::List::from_vec(result.param_names().iter().cloned().collect());
    crate::sym::pattern::mk_pattern_from_expr(m, &term, &level_params, None)
}

/// `elabCbvSimprocKeys stx`: the discrimination-tree keys of the pattern `stx`.
pub fn elab_cbv_simproc_keys(
    m: &mut MetaM<'_>,
    stx: &Syntax,
) -> Res<LArray<lean_types::lean::meta::discr_tree::types::Key>> {
    let pattern = elab_cbv_simproc_pattern(m, stx)?;
    let sym_pattern = mk_simproc_pattern_from_expr(m, pattern)?;
    Ok(crate::sym::simp::discr_tree::mk_discr_tree_keys(
        sym_pattern,
    ))
}

/// `checkCbvSimprocType declName`: `declName` must have type `Sym.Simp.Simproc`.
pub fn check_cbv_simproc_type(c: &mut CoreM<'_>, decl_name: &Name) -> Res<()> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::expr::ExprView;
    let decl = crate::core::rt::monad_env::get_const_info(c, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::to_constant_val(&decl)
        .r#type()
        .clone();
    if let ExprView::Const { decl_name: n, .. } = ty.view() {
        if n == N_SIMPROC.get() {
            return Ok(());
        }
    }
    let msg = crate::m!(
        "Unexpected type for cbv simproc pattern: Expected `",
        crate::data::vocab::message_format::of_const_name_port(N_SIMPROC.get().clone(), false),
        "`, but `",
        crate::core::rt::message::of_name(decl_name),
        "` has type",
        crate::core::rt::message::indent_expr(&ty)
    );
    crate::tactic_meta::helpers::throw_error_core(c, msg)
}

/// `Command.elabCbvSimprocPattern`: `cbv_simproc_pattern% $pattern => $declName`.
pub fn command_elab_cbv_simproc_pattern(m: &mut CommandM<'_>, stx: &Syntax) -> Res<()> {
    if !crate::tactic::syntax::is_of_kind(stx, K_CBV_SIMPROC_PATTERN.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let pattern = crate::tactic::syntax::arg(stx, 1).clone();
    let decl_name = crate::tactic::syntax::arg(stx, 3).clone();
    let x = Closure::from_monadic_fn_local::<TermFamily>(0, move |t, _| {
        (|| -> Res<()> {
            let decl_name = crate::meta::reserved_name_action::realize_global_const_no_overload(
                t.inner_mut().inner_mut(),
                decl_name.clone(),
            )?;
            check_cbv_simproc_type(t.inner_mut().inner_mut(), &decl_name)?;
            let keys = elab_cbv_simproc_keys(t.inner_mut(), &pattern)?;
            crate::tactic_meta::meta::tactic::cbv::cbv_simproc::register_cbv_simproc(
                t.inner_mut().inner_mut(),
                &decl_name,
                keys,
            )
        })()
        .map(|()| Obj::boxed(0))
        .map_err(Value::into_obj)
    });
    let _: Obj = crate::elab::command::lift_term_elab_m(m, x.into_obj())?;
    Ok(())
}

/// `toExpr keys` at `Array DiscrTree.Key` (Lean/ToExpr.lean's `Array` and `List` instances at
/// universe 0, DiscrTree/Basic.lean's `Key` instance).
fn keys_to_expr(keys: &LArray<lean_types::lean::meta::discr_tree::types::Key>) -> Expr {
    use lean_types::lean::expr::ExprApi as _;
    use lean_types::lean::level::LevelApi as _;
    let ty = Expr::r#const(N_DISCR_TREE_KEY.get().clone(), lean_types::List::nil());
    let u0 = || {
        lean_types::List::cons(
            lean_types::lean::level::Level::zero(),
            lean_types::List::nil(),
        )
    };
    let nil = Expr::app(Expr::r#const(N_LIST_NIL.get().clone(), u0()), ty.clone());
    let cons = Expr::app(Expr::r#const(N_LIST_CONS.get().clone(), u0()), ty.clone());
    let keys: Vec<_> = keys.iter().collect();
    let list = keys.into_iter().rev().fold(nil, |acc, k| {
        Expr::app(
            Expr::app(cons.clone(), crate::meta::inst_globals::key_to_expr(k)),
            acc,
        )
    });
    Expr::app(
        Expr::app(Expr::r#const(N_LIST_TO_ARRAY.get().clone(), u0()), ty),
        list,
    )
}

/// `Command.elabCbvSimprocPatternBuiltin`: `builtin_cbv_simproc_pattern% $pattern => $declName`:
/// a builtin initializer `registerBuiltinCbvSimproc declName keys declName`, named
/// `mkFreshUserName (declName ++ `declare)`.
pub fn command_elab_cbv_simproc_pattern_builtin(m: &mut CommandM<'_>, stx: &Syntax) -> Res<()> {
    use lean_types::lean::expr::ExprApi as _;
    if !crate::tactic::syntax::is_of_kind(stx, K_CBV_SIMPROC_PATTERN_BUILTIN.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let pattern = crate::tactic::syntax::arg(stx, 1).clone();
    let decl_name = crate::tactic::syntax::arg(stx, 3).clone();
    let x = Closure::from_monadic_fn_local::<TermFamily>(0, move |t, _| {
        (|| -> Res<()> {
            let decl_name = crate::meta::reserved_name_action::realize_global_const_no_overload(
                t.inner_mut().inner_mut(),
                decl_name.clone(),
            )?;
            check_cbv_simproc_type(t.inner_mut().inner_mut(), &decl_name)?;
            let keys = elab_cbv_simproc_keys(t.inner_mut(), &pattern)?;
            let val = Expr::app(
                Expr::app(
                    Expr::app(
                        Expr::r#const(
                            N_REGISTER_BUILTIN_CBV_SIMPROC.get().clone(),
                            lean_types::List::nil(),
                        ),
                        crate::data::vocab::to_expr::name_to_expr_aux(decl_name.clone()),
                    ),
                    keys_to_expr(&keys),
                ),
                Expr::r#const(decl_name.clone(), lean_types::List::nil()),
            );
            let core = t.inner_mut().inner_mut();
            let init_decl_name = crate::env::core_m_ops::mk_fresh_user_name(
                core,
                Name::str(decl_name, lean_obj::LString::new("declare")),
            )?;
            crate::compiler_ir::compiler::init_attr::declare_builtin(core, init_decl_name, val)
                .map(drop)
        })()
        .map(|()| Obj::boxed(0))
        .map_err(Value::into_obj)
    });
    let _: Obj = crate::elab::command::lift_term_elab_m(m, x.into_obj())?;
    Ok(())
}

/// Exported entry points (Lean's ABI shapes; generated exports call these).
pub mod exports {
    use super::*;

    #[lean_obj::builtin_command_elab(
        "Lean.Parser.cbvSimprocPatternBuiltin",
        decl = "Lean.Elab.Command.elabCbvSimprocPatternBuiltin",
        lean_src = "Lean/Elab/Tactic/CbvSimproc.lean:62"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabCbvSimprocPatternBuiltin", boxed)]
    pub fn command_elab_cbv_simproc_pattern_builtin(m: &mut CommandM<'_>, stx: Syntax) -> Res<()> {
        super::command_elab_cbv_simproc_pattern_builtin(m, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.elabCbvSimprocPattern", boxed)]
    pub fn elab_cbv_simproc_pattern(m: &mut MetaM<'_>, stx: Syntax) -> Res<Expr> {
        super::elab_cbv_simproc_pattern(m, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.mkSimprocPatternFromExpr", boxed)]
    pub fn mk_simproc_pattern_from_expr(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> Res<lean_types::lean::meta::sym::pattern::Pattern> {
        super::mk_simproc_pattern_from_expr(m, e)
    }

    #[lean_obj::lean_export("Lean.Elab.elabCbvSimprocKeys", boxed)]
    pub fn elab_cbv_simproc_keys(
        m: &mut MetaM<'_>,
        stx: Syntax,
    ) -> Res<LArray<lean_types::lean::meta::discr_tree::types::Key>> {
        super::elab_cbv_simproc_keys(m, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.checkCbvSimprocType", boxed)]
    pub fn check_cbv_simproc_type(c: &mut CoreM<'_>, decl_name: Name) -> Res<()> {
        super::check_cbv_simproc_type(c, &decl_name)
    }

    #[lean_obj::builtin_command_elab(
        "Lean.Parser.cbvSimprocPattern",
        decl = "Lean.Elab.Command.elabCbvSimprocPattern",
        lean_src = "Lean/Elab/Tactic/CbvSimproc.lean:20"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabCbvSimprocPattern", boxed)]
    pub fn command_elab_cbv_simproc_pattern(m: &mut CommandM<'_>, stx: Syntax) -> Res<()> {
        super::command_elab_cbv_simproc_pattern(m, &stx)
    }
}
