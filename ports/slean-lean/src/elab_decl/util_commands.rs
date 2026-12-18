//! Ports of Lean v4.35.0's `src/Lean/Util/TestExtern.lean` and `src/Lean/Util/Reprove.lean`
//! (Copyright Lean FRO, Apache 2.0) on lean-obj's safe API: the `test_extern` and `reprove`
//! command elaborators (`@[command_elab]`, registered by the modules' builtin initializers).
//! `Tactic.run`, `evalTactic` and `Meta.unfold` are slean-tactic's, reached through their
//! compiled names (Rust once their ports are on).

#![forbid(unsafe_code)]

use crate::elab_decl::util::{arg, args, is_of_kind, num_args};
use crate::meta::basic::MetaOps as _;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::OptionApi as _;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::declaration::{
    ConstantVal, ConstantValApi as _, Declaration, DeclarationApi as _, DefinitionSafety,
    DefinitionVal, DefinitionValApi as _, ReducibilityHints, ReducibilityHintsApi as _,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::{MessageData, MessageDataApi as _};
use lean_types::monad::{CommandM, CoreFamily, TacticFamily, TermFamily, TermM};
use lean_types::prelude::*;

type CommandResult<T> = Result<T, Exception>;
type TermResult<T> = Result<T, Exception>;

crate::static_name! {
    K_TEST_EXTERN_CMD = "Lean.testExternCmd";
    N_BOOL = "Bool";
    N_REPROVE_EXAMPLE = "reprove_example";
}

fn msg(s: &str) -> MessageData {
    crate::core::rt::message::of_str(s)
}

/// `elabTestExtern` (TestExtern.lean:22): for `test_extern t`, elaborates `t`; when its head
/// is a constant with `@[extern]` or `@[implemented_by]`, decides `t = t'` (`t'` the head
/// unfolded) by evaluation, and fails when the two disagree.
#[lean_obj::lean_export("Lean.elabTestExtern", boxed)]
pub fn elab_test_extern(m: &mut CommandM<'_>, stx: Syntax) -> CommandResult<()> {
    // `(test_extern $t:term)`.
    if !(is_of_kind(&stx, K_TEST_EXTERN_CMD.get()) && num_args(&stx) == 2) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    let t = arg(&stx, 1);
    let x = Closure::from_monadic_fn_with::<TermFamily>(vec![t.into_obj()], 0, |tm, caps, _| {
        test_extern_body(tm, Syntax::cast_ref(&caps[0]).clone())
            .map(|()| Obj::boxed(0))
            .map_err(Value::into_obj)
    });
    crate::elab::command::lift_term_elab_m(m, x.into_obj()).map(drop)
}

/// `elabTestExtern`'s `liftTermElabM` body.
fn test_extern_body(tm: &mut TermM<'_>, t: Syntax) -> TermResult<()> {
    use crate::elab::term::term_elab_m::throw_error;
    let t =
        crate::elab::synthetic_m_vars::elab_term_and_synthesize(tm, t, lean_types::Option::none())?;
    let f = match crate::data::vocab::expr::get_app_fn(&t).view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => return throw_error(tm, msg("test_extern: expects a function application")),
    };
    let env = tm.inner_mut().env();
    let has_impl = crate::compiler_ir::compiler::extern_attr::is_extern(env.clone(), f.clone())
        || crate::compiler_ir::compiler::implemented_by_attr::get_implemented_by_q(env, f.clone())
            .get()
            .is_some();
    if !has_impl {
        return throw_error(
            tm,
            crate::m!(
                "test_extern: ",
                f,
                " does not have an @[extern] attribute or @[implemented_by] attribute"
            ),
        );
    }
    use lean_types::lean::meta::tactic::simp::types::ResultApi as _;
    let t2 = crate::tactic::meta::tactic::unfold::exports::unfold(tm.inner_mut(), t.clone(), f)?
        .expr()
        .clone();
    let eq = crate::meta::app_builder::mk_eq(tm.inner_mut(), t.clone(), t2.clone())?;
    // `mkApp (.const ``reduceBool []) (← mkDecide (← mkEq t t'))`
    let r = crate::data::vocab::expr::mk_app(
        crate::data::vocab::expr::mk_const(
            crate::core::rt::names::name(&["Lean", "reduceBool"]),
            lean_types::List::nil(),
        ),
        crate::meta::app_builder::mk_decide(tm.inner_mut(), eq)?,
    );
    let bool_ty = crate::data::vocab::expr::mk_const(N_BOOL.get().clone(), lean_types::List::nil());
    // `evalExpr Bool (.const ``Bool []) r` (`safety := .safe`, `checkMeta := true`).
    let ok = crate::meta::eval::eval_expr(tm.inner_mut(), &bool_ty, &r, 0, true)?;
    if ok.unbox() == Some(0) {
        return throw_error(
            tm,
            MessageData::compose(
                msg("native implementation did not agree with reference implementation!\n"),
                crate::m!(
                    "Compare the outputs of:\n#eval ",
                    t,
                    "\n and\n#eval ",
                    t2,
                    ""
                ),
            ),
        );
    }
    Ok(())
}

/// `reproveDecl declName tacticSeq` (Reprove.lean:22): proves `declName`'s type again with
/// `tacticSeq` as the opaque definition `reprove_example_N`, added and compiled.
#[lean_obj::lean_export("Lean.Elab.Command.reproveDecl", boxed)]
pub fn reprove_decl(
    m: &mut CommandM<'_>,
    decl_name: Name,
    tactic_seq: lean_types::init::prelude::TSyntax,
) -> CommandResult<()> {
    use lean_types::lean::elab::command::StateApi as _;
    let env = m.with_state(|s| s.env().clone());
    let Some(info) = crate::env::environment::find_q(env, decl_name.clone(), false)
        .get()
        .cloned()
    else {
        return crate::elab::command::throw_error(
            m,
            crate::m!("unknown declaration '", decl_name, "'"),
        );
    };
    let fresh = Closure::from_monadic_fn_with::<CoreFamily>(vec![], 0, |core, _, _| {
        crate::env::core_m_ops::mk_fresh_user_name(core, N_REPROVE_EXAMPLE.get().clone())
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    });
    let unique_name = Name::from_obj(crate::elab::command::lift_core_m(m, fresh.into_obj())?);
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let body = Closure::from_monadic_fn_with::<TermFamily>(
        vec![ty.clone().into_obj(), tactic_seq.into_obj()],
        0,
        |tm, caps, _| {
            reprove_body(tm, Expr::cast_ref(&caps[0]).clone(), caps[1].clone())
                .map(Value::into_obj)
                .map_err(Value::into_obj)
        },
    );
    let n = unique_name.clone();
    let x = Closure::from_monadic_fn_with::<TermFamily>(
        vec![n.into_obj(), body.into_obj()],
        0,
        |tm, caps, _| {
            crate::elab::term::term_elab_m::with_decl_name(
                tm,
                Name::cast_ref(&caps[0]).clone(),
                caps[1].clone(),
            )
            .map_err(Value::into_obj)
        },
    );
    let value = Expr::from_obj(crate::elab::command::lift_term_elab_m(m, x.into_obj())?);
    let decl = Declaration::defn_decl(DefinitionVal::mk(
        ConstantVal::mk(
            unique_name.clone(),
            crate::data::vocab::declaration::level_params(&info),
            ty,
        ),
        value,
        ReducibilityHints::opaque(),
        DefinitionSafety::Safe,
        // `all`'s default `[name]` (DefinitionVal, Lean/Declaration.lean:119)
        lean_types::List::cons(unique_name, lean_types::List::nil()),
    ));
    let add =
        Closure::from_monadic_fn_with::<CoreFamily>(vec![decl.into_obj()], 0, |core, caps, _| {
            // `addAndCompile decl` (`logCompileErrors := true`, `markMeta := false`).
            crate::env::add_decl::add_and_compile(
                core,
                Declaration::cast_ref(&caps[0]).clone(),
                true,
                false,
            )
            .map_err(Value::into_obj)
        });
    crate::elab::command::lift_core_m(m, add.into_obj()).map(drop)
}

/// `reproveDecl`'s `liftTermElabM` body under `withDeclName`: a goal of type `ty` closed by
/// `tacticSeq` (`Tactic.run`), its proof term instantiated.
fn reprove_body(tm: &mut TermM<'_>, ty: Expr, tactic_seq: Obj) -> TermResult<Expr> {
    let goal =
        crate::meta::meta_basic::mk_fresh_expr_mvar(tm.inner_mut(), Some(ty), 0, Name::anonymous());
    let goal_mvar = crate::data::vocab::expr::mvar_id_bang(&goal);
    let tac = Closure::from_monadic_fn_with::<TacticFamily>(vec![tactic_seq], 0, |tac, caps, _| {
        crate::tactic::elab::tactic::basic::exports::eval_tactic_obj(
            tac,
            Syntax::cast_ref(&caps[0]).clone(),
        )
        .map_err(Value::into_obj)
    });
    let _goals =
        crate::tactic::elab::tactic::basic::exports::tactic_run(tm, goal_mvar, tac.into_obj())?;
    Ok(tm.inner_mut().instantiate_mvars(goal))
}

/// `elabReprove` (Reprove.lean:55): `reprove id+ by tacticSeq` reproves each declaration.
#[lean_obj::lean_export("Lean.Elab.Command.elabReprove", boxed)]
pub fn elab_reprove(m: &mut CommandM<'_>, stx: &Syntax) -> CommandResult<()> {
    let ident_stxs = args(&arg(stx, 1));
    let tactic_seq = arg(stx, 3);
    for ident_stx in ident_stxs.iter() {
        let id = ident_stx.clone();
        let realize =
            Closure::from_monadic_fn_with::<CoreFamily>(vec![id.into_obj()], 0, |core, caps, _| {
                crate::elab::info_tree::main::realize_global_const_no_overload_with_info(
                    core,
                    Syntax::cast_ref(&caps[0]),
                    None,
                )
                .map(Value::into_obj)
                .map_err(Value::into_obj)
            });
        let decl_name = Name::from_obj(crate::elab::command::lift_core_m(m, realize.into_obj())?);
        // `⟨stx[3]⟩ : TSyntax `Lean.Parser.Tactic.tacticSeq`.
        let seq = lean_types::init::prelude::TSyntax::from_obj(tactic_seq.clone().into_obj());
        reprove_decl(m, decl_name, seq)?;
    }
    Ok(())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Elab.Command.reprove", module = "Lean.Util.Reprove")] pub c_l_lean_elab_command_reprove "Lean.Elab.Command.reprove" = {
        let v266_x_1 = s("tacticSeq");
        let v267_x_1 = f_l_lean_name_mkstr1(v266_x_1.clone());
        let v268_x_1 = ctor(0, [v267_x_1.clone()], 0).finish();
        let v262_x_1 = s(" by ");
        let v263_x_1 = ctor(5, [v262_x_1.clone()], 0).finish();
        let v257_x_1 = s("ident");
        let v258_x_1 = f_l_lean_name_mkstr1(v257_x_1.clone());
        let v259_x_1 = ctor(0, [v258_x_1.clone()], 0).finish();
        let v255_x_1 = s("many1");
        let v259_x_2 = f_l_lean_name_mkstr1(v255_x_1.clone());
        let v260_x_1 = ctor(1, [v259_x_2.clone(), v259_x_1.clone()], 0).finish();
        let v274_x_1 = s("reprove ");
        let v260_x_2 = ctor(5, [v274_x_1.clone()], 0).finish();
        let v260_x_3 = c_l_lean_elab_command_reprove_closed_6();
        let v263_x_2 = ctor(2, [v260_x_3.clone(), v260_x_2.clone(), v260_x_1.clone()], 0).finish();
        let v263_x_3 = c_l_lean_elab_command_reprove_closed_6();
        let v268_x_2 = ctor(2, [v263_x_3.clone(), v263_x_2.clone(), v263_x_1.clone()], 0).finish();
        let v268_x_3 = c_l_lean_elab_command_reprove_closed_6();
        let v269_x_1 = ctor(2, [v268_x_3.clone(), v268_x_2.clone(), v268_x_1.clone()], 0).finish();
        let v269_x_2 = nat(1022);
        let v271_x_1 = s("reprove");
        let v271_x_2 = s("Command");
        let v271_x_3 = s("Elab");
        let v271_x_4 = s("Lean");
        let v269_x_3 = f_l_lean_name_mkstr4(v271_x_4.clone(), v271_x_3.clone(), v271_x_2.clone(), v271_x_1.clone());
        ctor(3, [v269_x_3.clone(), v269_x_2.clone(), v269_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_elab_command_reprove_closed_6 "Lean.Elab.Command.reprove._closed_6" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.testExternCmd", module = "Lean.Util.TestExtern")] pub c_l_lean_testexterncmd "Lean.testExternCmd" = {
        let v1764_x_1 = nat(0);
        let v1763_x_1 = s("term");
        let v1764_x_2 = f_l_lean_name_mkstr1(v1763_x_1.clone());
        let v1755_x_1 = ctor(7, [v1764_x_2.clone(), v1764_x_1.clone()], 0).finish();
        let v1761_x_1 = s("test_extern ");
        let v1755_x_2 = ctor(5, [v1761_x_1.clone()], 0).finish();
        let v1759_x_1 = s("andthen");
        let v1755_x_3 = f_l_lean_name_mkstr1(v1759_x_1.clone());
        let v1756_x_1 = ctor(2, [v1755_x_3.clone(), v1755_x_2.clone(), v1755_x_1.clone()], 0).finish();
        let v1756_x_2 = nat(1022);
        let v1757_x_1 = s("testExternCmd");
        let v1757_x_2 = s("Lean");
        let v1756_x_3 = f_l_lean_name_mkstr2(v1757_x_2.clone(), v1757_x_1.clone());
        ctor(3, [v1756_x_3.clone(), v1756_x_2.clone(), v1756_x_1.clone()], 0).finish()
    } }
}
