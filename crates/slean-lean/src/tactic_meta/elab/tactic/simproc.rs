//! Port of Lean v4.36.0's `Lean.Elab.Tactic.Simproc` (Lean/Elab/Tactic/Simproc.lean): the
//! `simproc_pattern%` command, which registers a `Simproc` or `DSimproc` under the
//! discrimination-tree keys of a pattern term, and `builtin_simproc_pattern%`
//! (`Command.elabSimprocPatternBuiltin`, used only to build Lean itself), which declares the
//! builtin initializer registering it.
//!
//! `elabSimprocPattern` (the `MetaM` one) is not exported: its last name
//! component clashes with the command's, and only this module calls it.

use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::OptionApi as _;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::monad::{CommandM, CoreM, MetaM, TermFamily};

type Res<T> = Result<T, Exception>;

crate::name! {
    N_SIMPROC = "Lean.Meta.Simp.Simproc",
    N_DSIMPROC = "Lean.Meta.Simp.DSimproc",
    K_SIMPROC_PATTERN = "Lean.Parser.simprocPattern",
}

/// `elabSimprocPattern stx`: the pattern term, elaborated in a fresh `TermElabM` with its
/// synthetic metavariables synthesized (postponing).
pub fn elab_simproc_pattern(m: &mut MetaM<'_>, stx: &Syntax) -> Res<Expr> {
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

/// `elabSimprocKeys stx`: the discrimination-tree path of the pattern `stx`, under simp's global
/// configuration.
pub fn elab_simproc_keys(
    m: &mut MetaM<'_>,
    stx: &Syntax,
) -> Res<LArray<lean_types::lean::meta::discr_tree::types::Key>> {
    let pattern = elab_simproc_pattern(m, stx)?;
    crate::simp::simp_theorems::with_simp_global_config(m, |m| {
        crate::meta::discr_tree::main::mk_path(m, pattern, false)
    })
}

/// `checkSimprocType declName`: whether `declName` is a `DSimproc` (else a `Simproc`; any other
/// type is an error).
pub fn check_simproc_type(c: &mut CoreM<'_>, decl_name: &Name) -> Res<bool> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::expr::ExprView;
    let decl = crate::core::rt::monad_env::get_const_info(c, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::to_constant_val(&decl)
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
    let msg = crate::m!(
        "Unexpected type for simproc pattern: Expected `",
        crate::data::vocab::message_format::of_const_name_port(N_SIMPROC.get().clone(), false),
        "` or `",
        crate::data::vocab::message_format::of_const_name_port(N_DSIMPROC.get().clone(), false),
        "`, but `",
        crate::core::rt::message::of_name(decl_name),
        "` has type",
        crate::core::rt::message::indent_expr(&ty)
    );
    crate::tactic_meta::helpers::throw_error_core(c, msg)
}

/// `Command.elabSimprocPattern`: `simproc_pattern% $pattern => $declName`.
pub fn command_elab_simproc_pattern(m: &mut CommandM<'_>, stx: &Syntax) -> Res<()> {
    if !crate::tactic::syntax::is_of_kind(stx, K_SIMPROC_PATTERN.get()) {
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
            let _ = check_simproc_type(t.inner_mut().inner_mut(), &decl_name)?;
            let keys = elab_simproc_keys(t.inner_mut(), &pattern)?;
            crate::simp::simproc::register_simproc(t.inner_mut().inner_mut(), decl_name, keys)
                .map(drop)
        })()
        .map(|()| Obj::boxed(0))
        .map_err(Value::into_obj)
    });
    let _: Obj = crate::elab::command::lift_term_elab_m(m, x.into_obj())?;
    Ok(())
}

crate::name! {
    K_SIMPROC_PATTERN_BUILTIN = "Lean.Parser.simprocPatternBuiltin",
    N_REGISTER_BUILTIN_SIMPROC = "Lean.Meta.Simp.registerBuiltinSimproc",
    N_REGISTER_BUILTIN_DSIMPROC = "Lean.Meta.Simp.registerBuiltinDSimproc",
    N_KEY = "Lean.Meta.DiscrTree.Key",
    N_LIST_NIL = "List.nil",
    N_LIST_CONS = "List.cons",
    N_LIST_TO_ARRAY = "List.toArray",
    N_DECLARE = "declare",
}

lean_obj::import! {
    // `Name.toExprAux n` (Lean/ToExpr.lean, `instToExprName`'s function).
    #[slot]
    fn name_to_expr(n: Name) -> Expr = "l___private_Lean_ToExpr_0__Lean_Name_toExprAux"(n);
}

/// `Command.elabSimprocPatternBuiltin`: `builtin_simproc_pattern% pattern => declName` declares
/// the builtin initializer registering the (d)simproc `declName` at the pattern's keys.
pub fn command_elab_simproc_pattern_builtin(m: &mut CommandM<'_>, stx: &Syntax) -> Res<()> {
    use lean_types::prelude::*;
    if !crate::tactic::syntax::is_of_kind(stx, K_SIMPROC_PATTERN_BUILTIN.get()) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let caps = vec![
        crate::tactic::syntax::arg(stx, 1).into_obj(),
        crate::tactic::syntax::arg(stx, 3).into_obj(),
    ];
    let x = Closure::from_monadic_fn_with::<TermFamily>(caps, 0, |t, c, _| {
        (|| -> Res<()> {
            let decl_name = crate::meta::reserved_name_action::realize_global_const_no_overload(
                t.inner_mut().inner_mut(),
                Syntax::cast_ref(&c[1]).clone(),
            )?;
            let dsimp = check_simproc_type(t.inner_mut().inner_mut(), &decl_name)?;
            let keys = elab_simproc_keys(t.inner_mut(), Syntax::cast_ref(&c[0]))?;
            let register = if dsimp {
                N_REGISTER_BUILTIN_DSIMPROC.get()
            } else {
                N_REGISTER_BUILTIN_SIMPROC.get()
            };
            let mk_const = |n: &Name, us: lean_types::List<lean_types::lean::level::Level>| {
                crate::data::vocab::expr::mk_const(n.clone(), us)
            };
            let level_zero = || {
                lean_types::List::cons(
                    lean_types::lean::level::Level::zero(),
                    lean_types::List::nil(),
                )
            };
            // `toExpr keys` (`instToExprArray`, `instToExprList` over `instToExprKey`).
            let key_ty = mk_const(N_KEY.get(), lean_types::List::nil());
            let nil = Expr::app(mk_const(N_LIST_NIL.get(), level_zero()), key_ty.clone());
            let cons = Expr::app(mk_const(N_LIST_CONS.get(), level_zero()), key_ty.clone());
            let list = crate::data::vocab::to_expr::to_expr_entries::list_to_expr_aux(
                lean_obj::retype(
                    crate::lean_globals::lean::meta::discr_tree::basic::INST_TO_EXPR_KEY
                        .get()
                        .clone(),
                ),
                &nil,
                cons,
                lean_obj::retype(lean_types::List::from_vec(keys.iter().cloned().collect())),
            );
            let keys_expr = crate::data::vocab::expr::mk_app_b(
                mk_const(N_LIST_TO_ARRAY.get(), level_zero()),
                key_ty,
                list,
            );
            let val = crate::data::vocab::expr::mk_app_n(
                mk_const(register, lean_types::List::nil()),
                &LArray::from_vec(vec![
                    name_to_expr(decl_name.clone()),
                    keys_expr,
                    mk_const(&decl_name, lean_types::List::nil()),
                ]),
            );
            let core = t.inner_mut().inner_mut();
            let init_decl_name = crate::env::core_m_ops::mk_fresh_user_name(
                core,
                slean_init::core_data::init::prelude::name_append(
                    decl_name,
                    N_DECLARE.get().clone(),
                ),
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

    #[lean_obj::lean_export("Lean.Elab.elabSimprocKeys", boxed)]
    pub fn elab_simproc_keys(
        m: &mut MetaM<'_>,
        stx: Syntax,
    ) -> Res<LArray<lean_types::lean::meta::discr_tree::types::Key>> {
        super::elab_simproc_keys(m, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.checkSimprocType", boxed)]
    pub fn check_simproc_type(c: &mut CoreM<'_>, decl_name: Name) -> Res<bool> {
        super::check_simproc_type(c, &decl_name)
    }

    #[lean_obj::builtin_command_elab(
        "Lean.Parser.simprocPattern",
        decl = "Lean.Elab.Command.elabSimprocPattern",
        lean_src = "Lean/Elab/Tactic/Simproc.lean:39",
        range = "39:51-45:33",
        selection = "39:55-39:73"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabSimprocPattern", boxed)]
    pub fn command_elab_simproc_pattern(m: &mut CommandM<'_>, stx: Syntax) -> Res<()> {
        super::command_elab_simproc_pattern(m, &stx)
    }

    #[lean_obj::lean_export("Lean.Elab.elabSimprocPattern", boxed)]
    pub fn elab_simproc_pattern(m: &mut MetaM<'_>, stx: Syntax) -> Res<Expr> {
        super::elab_simproc_pattern(m, &stx)
    }

    #[lean_obj::builtin_command_elab(
        "Lean.Parser.simprocPatternBuiltin",
        decl = "Lean.Elab.Command.elabSimprocPatternBuiltin",
        lean_src = "Lean/Elab/Tactic/Simproc.lean:47",
        range = "47:58-56:35",
        selection = "47:62-47:87"
    )]
    #[lean_obj::lean_export("Lean.Elab.Command.elabSimprocPatternBuiltin", boxed)]
    pub fn command_elab_simproc_pattern_builtin(m: &mut CommandM<'_>, stx: Syntax) -> Res<()> {
        super::command_elab_simproc_pattern_builtin(m, &stx)
    }
}
