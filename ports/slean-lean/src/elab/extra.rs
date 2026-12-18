//! Port of Lean's `src/Lean/Elab/Extra.lean` (Copyright Microsoft Corporation, Apache 2.0): the
//! `binop%`/`binrel%` elaborators' coercion-insertion protocol (`applyCoe`, `toExpr`,
//! `toExprCore`, the default-instance checks), building the operator tree (`toTree`, which
//! expands the notation by hand to record the macro expansions), `analyze` and `hasCoe`,
//! `default_or_ofNonempty%`, the `for_in%`/`for_in'%` elaborators and v4.37's `%[…]` list
//! literal tree (`elabListLitAux`).

use crate::elab::options::name_of;
use crate::elab::term::term_elab_m as tem;
use lean_obj::{LArray, LString, LeanLazy, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::elab::arg::{Arg, ArgApi};
use lean_types::lean::elab::extra::{AnalyzeResultApi, BinOpKind, Tree, TreeApi, TreeView};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::{MessageData, MessageDataApi};
use lean_types::monad::{MetaM, TermFamily, TermM};
use lean_types::prelude::*;
use lean_types::{List, ListApi, Option as LOption, OptionApi};

type Result<T> = core::result::Result<T, Exception>;

fn text(s: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

static ELAB_BINOP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "binop"]));

/// A `TermElabM` action from a Rust closure, for the combinators that take one and run it before
/// they return (a scoped closure, spec 003 FR13: valid while the guard lives).
fn action(
    f: impl FnOnce(&mut TermM<'_>) -> Result<Obj> + 'static,
) -> (Obj, crate::elab::scoped::ScopeGuard) {
    let (c, g) = crate::elab::scoped::scoped_monadic_fn_once::<TermFamily>(0, move |m, _args| {
        f(m).map_err(|e| e.into_obj())
    });
    (c.into_obj(), g)
}

/// `isUnknown e`: a metavariable, possibly applied, under `let`s or metadata.
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.isUnknown", boxed)]
pub fn is_unknown(e: &Expr) -> bool {
    let mut e = e.clone();
    loop {
        let next = match e.view() {
            ExprView::Mvar { .. } => return true,
            ExprView::App { r#fn, .. } => r#fn.clone(),
            ExprView::LetE { body, .. } => body.clone(),
            ExprView::Mdata { expr, .. } => expr.clone(),
            _ => return false,
        };
        e = next;
    }
}

/// `mkBinOp lazy f lhs rhs`: `f lhs rhs` (with `rhs` thunked for `binop_lazy%`).
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.mkBinOp", boxed)]
pub fn mk_bin_op(m: &mut TermM<'_>, lazy: bool, f: Expr, lhs: Expr, rhs: Expr) -> Result<Expr> {
    let rhs = if lazy {
        crate::meta::basic_misc::exports::mk_fun_unit(m.inner_mut(), rhs)?
    } else {
        rhs
    };
    crate::elab::app::elab_app_args(
        m,
        f,
        LArray::new(),
        LArray::from_vec(vec![Arg::expr(lhs), Arg::expr(rhs)]),
        LOption::none(),
        false,
        false,
        false,
    )
}

/// `mkUnOp f arg`: `f arg`.
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.mkUnOp", boxed)]
pub fn mk_un_op(m: &mut TermM<'_>, f: Expr, arg: Expr) -> Result<Expr> {
    crate::elab::app::elab_app_args(
        m,
        f,
        LArray::new(),
        LArray::from_vec(vec![Arg::expr(arg)]),
        LOption::none(),
        false,
        false,
        false,
    )
}

/// `toExprCore t`: the tree's expression, the leaves' info trees put back.
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.toExprCore", boxed)]
pub fn to_expr_core(m: &mut TermM<'_>, t: Tree) -> Result<Expr> {
    match t.view() {
        TreeView::Term {
            info_trees, val, ..
        } => {
            crate::elab::info_tree::main::append_info_trees(m, info_trees.clone());
            Ok(val.clone())
        }
        TreeView::Binop {
            r#ref,
            kind,
            f,
            lhs,
            rhs,
        } => {
            let (r, f, lhs, rhs) = (r#ref.clone(), f.clone(), lhs.clone(), rhs.clone());
            let lazy = kind == BinOpKind::Lazy;
            let r2 = r.clone();
            tem::with_ref(m, &r, move |m| {
                let (x, _scope_x) = action(move |m| {
                    let l = to_expr_core(m, lhs)?;
                    let rr = to_expr_core(m, rhs)?;
                    Ok(mk_bin_op(m, lazy, f, l, rr)?.into_obj())
                });
                tem::with_term_info_context_prime(
                    m,
                    Name::anonymous(),
                    r2,
                    x,
                    LOption::none(),
                    LOption::none(),
                    false,
                    false,
                )
            })
        }
        TreeView::Unop { r#ref, f, arg } => {
            let (r, f, arg) = (r#ref.clone(), f.clone(), arg.clone());
            let r2 = r.clone();
            tem::with_ref(m, &r, move |m| {
                let (x, _scope_x) = action(move |m| {
                    let a = to_expr_core(m, arg)?;
                    Ok(mk_un_op(m, f, a)?.into_obj())
                });
                tem::with_term_info_context_prime(
                    m,
                    Name::anonymous(),
                    r2,
                    x,
                    LOption::none(),
                    LOption::none(),
                    false,
                    false,
                )
            })
        }
        TreeView::MacroExpansion {
            macro_name,
            stx,
            stx_prime,
            nested,
        } => {
            let (name, stx, stx2, nested) = (
                macro_name.clone(),
                stx.clone(),
                stx_prime.clone(),
                nested.clone(),
            );
            let s1 = stx.clone();
            tem::with_ref(m, &s1, move |m| {
                let (sa, sb) = (stx.clone(), stx2.clone());
                let (x, _scope_x) = action(move |m| {
                    crate::elab::match_elab::with_macro_expansion_t(m, sa, sb, |m| {
                        Ok(to_expr_core(m, nested)?.into_obj())
                    })
                });
                tem::with_term_info_context_prime(
                    m,
                    name,
                    stx,
                    x,
                    LOption::none(),
                    LOption::none(),
                    false,
                    false,
                )
            })
        }
        _ => unreachable!("Tree has four constructors"),
    }
}

/// `hasHeterogeneousDefaultInstances f maxType lhs`: whether `f`'s class has a default instance
/// heterogeneous in `maxType`'s head on the other side.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.hasHeterogeneousDefaultInstances",
    boxed
)]
pub fn has_heterogeneous_default_instances(
    m: &mut MetaM<'_>,
    f: &Expr,
    max_type: &Expr,
    lhs: bool,
) -> Result<bool> {
    use lean_types::ProdApi;
    let ExprView::Const {
        decl_name: f_name, ..
    } = f.view()
    else {
        return Ok(false);
    };
    let head = crate::data::vocab::expr::get_app_fn(max_type);
    let ExprView::Const {
        decl_name: type_name,
        ..
    } = head.view()
    else {
        return Ok(false);
    };
    let class_name = crate::data::data::name::get_prefix(f_name);
    let def_instances = {
        use crate::core::rt::core_m::CoreOps as _;
        let env = m.inner().env();
        crate::elab::synthetic_m_vars::typed::get_default_instances_in(&env, &class_name)
    };
    if def_instances.iter().count() <= 1 {
        return Ok(false);
    }
    for p in def_instances.iter() {
        let inst_name = p.fst().clone();
        let info = crate::core::rt::monad_env::get_const_info(m, inst_name)?;
        let body = crate::data::vocab::expr::get_forall_body(
            &crate::data::vocab::declaration::ci_type(&info),
        );
        if let ExprView::App { r#fn: f1, .. } = body.view() {
            if let ExprView::App {
                r#fn: f2,
                arg: rhs_type,
            } = f1.view()
            {
                if let ExprView::App { arg: lhs_type, .. } = f2.view() {
                    if lhs && crate::data::vocab::expr::is_app_of(rhs_type, type_name) {
                        return Ok(true);
                    }
                    if !lhs && crate::data::vocab::expr::is_app_of(lhs_type, type_name) {
                        return Ok(true);
                    }
                }
            }
        }
    }
    Ok(false)
}

/// `hasHomogeneousInstance f maxType`: whether `f`'s class has an instance at `maxType` in all
/// three positions.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.hasHomogeneousInstance",
    boxed
)]
pub fn has_homogeneous_instance(m: &mut MetaM<'_>, f: &Expr, max_type: Expr) -> Result<bool> {
    let ExprView::Const {
        decl_name: f_name, ..
    } = f.view()
    else {
        return Ok(false);
    };
    let class_name = crate::data::data::name::get_prefix(f_name);
    let r = (|| -> Result<bool> {
        let inst = crate::meta::app_builder::exports::mk_app_m(
            m,
            class_name,
            LArray::from_vec(vec![max_type.clone(), max_type.clone(), max_type.clone()]),
        )?;
        let r = crate::meta::synth_instance::exports::try_synth_instance(m, inst, LOption::none())?;
        Ok(matches!(
            r.view(),
            lean_types::lean::data::l_option::LOptionView::Some { .. }
        ))
    })();
    match r {
        Ok(b) => Ok(b),
        Err(e)
            if crate::env::exception::is_interrupt(&e)
                || crate::env::core_m::is_runtime(e.clone()) =>
        {
            Err(e)
        }
        Err(_) => Ok(false),
    }
}

/// `applyCoe t maxType isPred`: coercions to `maxType` inserted at the leaves that need them.
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.applyCoe", boxed)]
pub fn apply_coe(m: &mut TermM<'_>, t: Tree, max_type: Expr, is_pred: bool) -> Result<Tree> {
    apply_coe_go(m, max_type, t, LOption::none(), false, is_pred)
}

/// `applyCoe.go t maxType f? lhs isPred`.
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.applyCoe.go", boxed)]
pub fn apply_coe_go(
    m: &mut TermM<'_>,
    max_type: Expr,
    t: Tree,
    f_q: LOption<Expr>,
    lhs: bool,
    is_pred: bool,
) -> Result<Tree> {
    match t.view() {
        TreeView::Binop {
            r#ref,
            kind: BinOpKind::Leftact,
            f,
            lhs: l,
            rhs,
        } => {
            let rhs = apply_coe_go(m, max_type, rhs.clone(), LOption::none(), false, false)?;
            Ok(Tree::binop(
                r#ref.clone(),
                BinOpKind::Leftact,
                f.clone(),
                l.clone(),
                rhs,
            ))
        }
        TreeView::Binop {
            r#ref,
            kind: BinOpKind::Rightact,
            f,
            lhs: l,
            rhs,
        } => {
            let l = apply_coe_go(m, max_type, l.clone(), LOption::none(), false, false)?;
            Ok(Tree::binop(
                r#ref.clone(),
                BinOpKind::Rightact,
                f.clone(),
                l,
                rhs.clone(),
            ))
        }
        TreeView::Binop {
            r#ref,
            kind,
            f,
            lhs: l,
            rhs,
        } => {
            let (r, f, l, rhs) = (r#ref.clone(), f.clone(), l.clone(), rhs.clone());
            if is_pred || has_homogeneous_instance(m.inner_mut(), &f, max_type.clone())? {
                let l = apply_coe_go(
                    m,
                    max_type.clone(),
                    l,
                    LOption::some(f.clone()),
                    true,
                    false,
                )?;
                let rhs = apply_coe_go(m, max_type, rhs, LOption::some(f.clone()), false, false)?;
                Ok(Tree::binop(r, kind, f, l, rhs))
            } else {
                let lazy = kind == BinOpKind::Lazy;
                let res = tem::with_ref(m, &r, |m| {
                    let le = to_expr(m, l, LOption::none())?;
                    let re = to_expr(m, rhs, LOption::none())?;
                    mk_bin_op(m, lazy, f, le, re)
                })?;
                let info_trees = crate::elab::info_tree::main::get_reset_info_trees(m);
                Ok(Tree::term(r, info_trees, res))
            }
        }
        TreeView::Unop { r#ref, f, arg } => {
            let arg = apply_coe_go(m, max_type, arg.clone(), LOption::none(), false, false)?;
            Ok(Tree::unop(r#ref.clone(), f.clone(), arg))
        }
        TreeView::Term {
            r#ref,
            info_trees,
            val,
        } => {
            let (r, trees, e) = (r#ref.clone(), info_trees.clone(), val.clone());
            let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
            let ty: Expr = ::lean_obj::retype(
                crate::elab::term::term_elab_m::instantiate_mvars_spec(m, ty)?,
            );
            let ty = crate::data::vocab::expr2::cleanup_annotations(ty);
            let (e1, t1, x1) = (e.clone(), ty.clone(), max_type.clone());
            crate::core::rt::trace::trace(m, ELAB_BINOP.get(), move || {
                compose_all(vec![
                    text("visiting "),
                    crate::data::vocab::message_format::of_expr_port(e1),
                    text(" : "),
                    crate::data::vocab::message_format::of_expr_port(t1),
                    text(" =?= "),
                    crate::data::vocab::message_format::of_expr_port(x1),
                ])
            })?;
            if is_unknown(&ty) {
                if let Some(f) = f_q.get() {
                    if has_heterogeneous_default_instances(m.inner_mut(), f, &max_type, lhs)? {
                        return Ok(t);
                    }
                }
            }
            if crate::meta::basic_misc::exports::is_def_eq_guarded(
                m.inner_mut(),
                max_type.clone(),
                ty.clone(),
            )? {
                return Ok(t);
            }
            let (e2, t2, x2) = (e.clone(), ty, max_type.clone());
            crate::core::rt::trace::trace(m, ELAB_BINOP.get(), move || {
                compose_all(vec![
                    text("added coercion: "),
                    crate::data::vocab::message_format::of_expr_port(e2),
                    text(" : "),
                    crate::data::vocab::message_format::of_expr_port(t2),
                    text(" => "),
                    crate::data::vocab::message_format::of_expr_port(x2),
                ])
            })?;
            let r2 = r.clone();
            tem::with_ref(m, &r2, move |m| {
                let c = crate::elab::term::term_elab_m::mk_coe(
                    m,
                    max_type,
                    e,
                    LOption::none(),
                    LOption::none(),
                    LOption::none(),
                    LOption::none(),
                )?;
                Ok(Tree::term(r, trees, c))
            })
        }
        TreeView::MacroExpansion {
            macro_name,
            stx,
            stx_prime,
            nested,
        } => {
            let (name, stx, stx2, nested) = (
                macro_name.clone(),
                stx.clone(),
                stx_prime.clone(),
                nested.clone(),
            );
            let s1 = stx.clone();
            tem::with_ref(m, &s1, move |m| {
                let (sa, sb, n2) = (stx.clone(), stx2.clone(), name.clone());
                let (x, _scope_x) = action(move |m| {
                    let nested = apply_coe_go(m, max_type, nested, f_q, lhs, is_pred)?;
                    Ok(Tree::macro_expansion(n2, sa, sb, nested).into_obj())
                });
                Ok(Tree::from_obj(tem::with_push_macro_expansion_stack(
                    m, stx, stx2, x,
                )?))
            })
        }
        _ => unreachable!("Tree has four constructors"),
    }
}

fn compose_all(parts: Vec<MessageData>) -> MessageData {
    let mut it = parts.into_iter();
    let first = it.next().unwrap_or_else(|| text(""));
    it.fold(first, MessageData::compose)
}

fn option_expr_msg(o: &LOption<Expr>) -> MessageData {
    match o.get() {
        Some(e) => crate::data::vocab::message_format::of_expr_port(e.clone()),
        None => text("<not-available>"),
    }
}

fn bool_msg(b: bool) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    crate::data::vocab::message::message_of_format(Format::text(LString::new(if b {
        "true"
    } else {
        "false"
    })))
}

fn analyze_msg(r: &lean_types::lean::elab::extra::AnalyzeResult) -> MessageData {
    compose_all(vec![
        text("hasUncomparable: "),
        bool_msg(r.has_uncomparable()),
        text(", hasUnknown: "),
        bool_msg(r.has_unknown()),
        text(", maxType: "),
        option_expr_msg(r.max_q()),
    ])
}

/// `toExpr tree expectedType?`: the tree elaborated with coercions to the leaves' maximal type.
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.toExpr", boxed)]
pub fn to_expr(m: &mut TermM<'_>, tree: Tree, expected_type_q: LOption<Expr>) -> Result<Expr> {
    let r = analyze(m, tree.clone(), expected_type_q.clone())?;
    let r2 = r.clone();
    crate::core::rt::trace::trace(m, ELAB_BINOP.get(), move || analyze_msg(&r2))?;
    let ensure = |m: &mut TermM<'_>, e: Expr| {
        crate::elab::term::term_elab_m::ensure_has_type(
            m,
            expected_type_q.clone(),
            e,
            LOption::none(),
            LOption::none(),
        )
    };
    let Some(max_type) = r.max_q().get().cloned().filter(|_| !r.has_uncomparable()) else {
        let result = to_expr_core(m, tree)?;
        return ensure(m, result);
    };
    let tree = apply_coe(m, tree, max_type.clone(), false)?;
    let result = to_expr_core(m, tree)?;
    if !r.has_unknown() {
        let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), result.clone())?;
        crate::meta::basic_misc::exports::is_def_eq_guarded(m.inner_mut(), ty, max_type)?;
    }
    let res2 = result.clone();
    crate::core::rt::trace::trace(m, ELAB_BINOP.get(), move || {
        MessageData::compose(
            text("result: "),
            crate::data::vocab::message_format::of_expr_port(res2),
        )
    })?;
    ensure(m, result)
}

/// `elabOp`: `binop%`, `binop_lazy%`, `leftact%`, `rightact%` and `unop%` trees.
#[lean_obj::lean_export("Lean.Elab.Term.Op.elabOp", boxed)]
pub fn elab_op(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    let tree = to_tree(m, stx)?;
    to_expr(m, tree, expected_type_q)
}

/// `elabBinOp` (`elabOp`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.binop",
    decl = "Lean.Elab.Term.Op.elabBinOp",
    lean_src = "Lean/Elab/Extra.lean:475",
    range = "475:27-475:61",
    selection = "475:31-475:40"
)]
#[lean_obj::lean_export("Lean.Elab.Term.Op.elabBinOp", boxed)]
pub fn elab_bin_op(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    elab_op(m, stx, expected_type_q)
}

/// `elabBinOpLazy` (`elabOp`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.binop_lazy",
    decl = "Lean.Elab.Term.Op.elabBinOpLazy",
    lean_src = "Lean/Elab/Extra.lean:476",
    range = "476:32-476:70",
    selection = "476:36-476:49"
)]
#[lean_obj::lean_export("Lean.Elab.Term.Op.elabBinOpLazy", boxed)]
pub fn elab_bin_op_lazy(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_op(m, stx, expected_type_q)
}

/// `elabLeftact` (`elabOp`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.leftact",
    decl = "Lean.Elab.Term.Op.elabLeftact",
    lean_src = "Lean/Elab/Extra.lean:477",
    range = "477:29-477:65",
    selection = "477:33-477:44"
)]
#[lean_obj::lean_export("Lean.Elab.Term.Op.elabLeftact", boxed)]
pub fn elab_leftact(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_op(m, stx, expected_type_q)
}

/// `elabRightact` (`elabOp`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.rightact",
    decl = "Lean.Elab.Term.Op.elabRightact",
    lean_src = "Lean/Elab/Extra.lean:478",
    range = "478:30-478:67",
    selection = "478:34-478:46"
)]
#[lean_obj::lean_export("Lean.Elab.Term.Op.elabRightact", boxed)]
pub fn elab_rightact(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_op(m, stx, expected_type_q)
}

/// `elabUnOp` (`elabOp`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.unop",
    decl = "Lean.Elab.Term.Op.elabUnOp",
    lean_src = "Lean/Elab/Extra.lean:479",
    range = "479:26-479:59",
    selection = "479:30-479:38"
)]
#[lean_obj::lean_export("Lean.Elab.Term.Op.elabUnOp", boxed)]
pub fn elab_un_op(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    elab_op(m, stx, expected_type_q)
}

/// `elabDefaultOrNonempty`: `default_or_ofNonempty%`: `default`, else `Classical.ofNonempty`,
/// else an error (or a labeled `sorry` with `unsafe`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.defaultOrOfNonempty",
    decl = "Lean.Elab.Term.Op.elabDefaultOrNonempty",
    lean_src = "Lean/Elab/Extra.lean:566",
    range = "566:0-581:34",
    selection = "566:4-566:25"
)]
#[lean_obj::lean_export("Lean.Elab.Term.Op.elabDefaultOrNonempty", boxed)]
pub fn elab_default_or_nonempty(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    tem::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return crate::elab::term::term_elab_m::throw_error_spec(
            m,
            text("invalid 'default_or_ofNonempty%', expected type is not known"),
        )
        .map(|_| unreachable!("throwError returns no value"));
    };
    let uncatchable = |e: &Exception| {
        crate::env::exception::is_interrupt(e) || crate::env::core_m::is_runtime(e.clone())
    };
    match crate::meta::app_builder::exports::mk_default(m.inner_mut(), expected_type.clone()) {
        Ok(e) => return Ok(e),
        Err(e) if uncatchable(&e) => return Err(e),
        Err(_) => {}
    }
    match crate::meta::app_builder::exports::mk_of_nonempty(m.inner_mut(), expected_type.clone()) {
        Ok(e) => return Ok(e),
        Err(e) if uncatchable(&e) => return Err(e),
        Err(_) => {}
    }
    if slean_init::core_data::init::meta::defs::syntax_is_none(
        &slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::from_u64(1)),
    ) {
        let msg = compose_all(vec![
            text("failed to synthesize '"),
            crate::data::vocab::message_format::of_const_name_port(name_of(&["Inhabited"]), false),
            text("' or '"),
            crate::data::vocab::message_format::of_const_name_port(name_of(&["Nonempty"]), false),
            text("' instance for"),
            crate::data::vocab::message_format::indent_expr_port(expected_type),
            text(
                "\n\nIf this type is defined using the 'structure' or 'inductive' command, you can try adding a 'deriving Nonempty' clause to it.",
            ),
        ]);
        return crate::elab::term::term_elab_m::throw_error_spec(m, msg)
            .map(|_| unreachable!("throwError returns no value"));
    }
    crate::meta::sorry::exports::mk_labeled_sorry(m.inner_mut(), expected_type, false, true)
}

static ELAB_BINREL: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "binrel"]));
static BOOL: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Bool"]));

fn bool_const() -> Expr {
    Expr::r#const(BOOL.get().clone(), List::from_vec(vec![]))
}

/// `withNewMCtxDepth <| isDefEq t (mkSort Level.zero)`: whether `t` is `Prop` without assigning
/// outer metavariables.
fn is_prop_at_new_depth(m: &mut TermM<'_>, t: Expr) -> Result<bool> {
    use crate::meta::basic::MetaOps;
    use lean_types::lean::level::{Level, LevelApi};
    m.inner_mut().with_new_mctx_depth(false, |mm| {
        crate::meta::meta_basic::exports::is_expr_def_eq(mm, t, Expr::sort(Level::zero()))
    })
}

/// `elabBinRelCore.toBoolIfNecessary noProp e`: with `noProp`, a proposition coerced to `Bool`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.elabBinRelCore.toBoolIfNecessary",
    boxed
)]
pub fn elab_bin_rel_core_to_bool_if_necessary(
    m: &mut TermM<'_>,
    no_prop: bool,
    e: Expr,
) -> Result<Expr> {
    if no_prop {
        let t = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), e.clone())?;
        if is_prop_at_new_depth(m, t)? {
            return crate::elab::term::term_elab_m::ensure_has_type(
                m,
                LOption::some(bool_const()),
                e,
                LOption::none(),
                LOption::none(),
            );
        }
    }
    Ok(e)
}

/// `elabBinRelCore noProp stx expectedType?`: `binrel% R x y` (and `binrel_no_prop%`): `R x y`
/// with both sides elaborated as one `binop%` tree, without the expected type.
#[lean_obj::lean_export("Lean.Elab.Term.Op.elabBinRelCore", boxed)]
pub fn elab_bin_rel_core(
    m: &mut TermM<'_>,
    no_prop: bool,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    let arg =
        |i: u64| slean_init::core_data::init::prelude::syntax_get_arg(&stx, &Nat::from_u64(i));
    let f_stx = arg(1);
    let Some(f) = tem::resolve_id_q(m, f_stx.clone(), LString::new("term"), false)?
        .get()
        .cloned()
    else {
        let id = slean_init::core_data::init::prelude::syntax_get_id(&f_stx);
        return throw_unknown_constant_at(m.inner_mut(), &f_stx, id);
    };
    let (lhs_stx, rhs_stx) = (arg(2), arg(3));
    let (k, _scope_k) = action(move |m| {
        let lhs = {
            let l = lhs_stx.clone();
            tem::with_ref(m, &lhs_stx, move |m| to_tree(m, l))?
        };
        let rhs = {
            let r = rhs_stx.clone();
            tem::with_ref(m, &rhs_stx, move |m| to_tree(m, r))?
        };
        let tree = Tree::binop(
            stx.clone(),
            BinOpKind::Regular,
            f.clone(),
            lhs.clone(),
            rhs.clone(),
        );
        let r = analyze(m, tree.clone(), LOption::none())?;
        let r2 = r.clone();
        crate::core::rt::trace::trace(m, ELAB_BINREL.get(), move || analyze_msg(&r2))?;
        let Some(max_type) = r.max_q().get().cloned().filter(|_| !r.has_uncomparable()) else {
            let lhs = to_expr_core(m, lhs)?;
            let rhs = to_expr_core(m, rhs)?;
            let lhs = tem::with_ref(m, &lhs_stx, |m| {
                elab_bin_rel_core_to_bool_if_necessary(m, no_prop, lhs)
            })?;
            let rhs = tem::with_ref(m, &rhs_stx, |m| {
                elab_bin_rel_core_to_bool_if_necessary(m, no_prop, rhs)
            })?;
            let lhs_type =
                crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), lhs.clone())?;
            let rhs = tem::with_ref(m, &rhs_stx, |m| {
                crate::elab::term::term_elab_m::ensure_has_type(
                    m,
                    LOption::some(lhs_type),
                    rhs,
                    LOption::none(),
                    LOption::none(),
                )
            })?;
            let e = crate::elab::app::elab_app_args(
                m,
                f,
                LArray::new(),
                LArray::from_vec(vec![Arg::expr(lhs), Arg::expr(rhs)]),
                expected_type_q,
                false,
                false,
                false,
            )?;
            return Ok(e.into_obj());
        };
        let mut max_type = max_type;
        if no_prop && is_prop_at_new_depth(m, max_type.clone())? {
            max_type = bool_const();
        }
        let tree = apply_coe(m, tree, max_type, true)?;
        let result = to_expr_core(m, tree)?;
        let res2 = result.clone();
        crate::core::rt::trace::trace(m, ELAB_BINREL.get(), move || {
            MessageData::compose(
                text("result: "),
                crate::data::vocab::message_format::of_expr_port(res2),
            )
        })?;
        Ok(result.into_obj())
    });
    Ok(Expr::from_obj(
        crate::elab::synthetic_m_vars::with_synthesize_light_imp(m, k)?,
    ))
}

/// `elabBinRel` (`elabBinRelCore false`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.binrel",
    decl = "Lean.Elab.Term.Op.elabBinRel",
    lean_src = "Lean/Elab/Extra.lean:561",
    range = "561:28-561:77",
    selection = "561:32-561:42"
)]
#[lean_obj::lean_export("Lean.Elab.Term.Op.elabBinRel", boxed)]
pub fn elab_bin_rel(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_bin_rel_core(m, false, stx, expected_type_q)
}

/// `elabBinRelNoProp` (`elabBinRelCore true`).
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.binrel_no_prop",
    decl = "Lean.Elab.Term.Op.elabBinRelNoProp",
    lean_src = "Lean/Elab/Extra.lean:563",
    range = "563:36-563:90",
    selection = "563:40-563:56"
)]
#[lean_obj::lean_export("Lean.Elab.Term.Op.elabBinRelNoProp", boxed)]
pub fn elab_bin_rel_no_prop(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_bin_rel_core(m, true, stx, expected_type_q)
}

/// A `MacroM` action from a Rust function of its context and state, run before the callee returns
/// (a scoped closure, spec 003 FR13: valid while the guard lives).
fn macro_action(
    f: impl Fn(&lean_types::init::prelude::Context, lean_types::init::prelude::State) -> Obj + 'static,
) -> (Obj, crate::elab::scoped::ScopeGuard) {
    let (c, g) = crate::elab::scoped::scoped_fn(2, move |args| {
        let mut it = args.into_iter();
        let ctx = lean_types::init::prelude::Context::from_obj(it.next().expect("macro context"));
        let st = lean_types::init::prelude::State::from_obj(it.next().expect("macro state"));
        f(&ctx, st)
    });
    (c.into_obj(), g)
}

/// `Op.toTree s`: the operator tree of `binop%`/`binop_lazy%`/`leftact%`/`rightact%`/`unop%`
/// notation (macros expanded by hand so the expansions are recorded), then the synthetic
/// metavariables synthesized with postponement.
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.toTree", boxed)]
pub fn to_tree(m: &mut TermM<'_>, s: Syntax) -> Result<Tree> {
    let result = to_tree_go(m, s)?;
    // `synthesizeSyntheticMVars (postpone := .yes)`
    crate::elab::synthetic_m_vars::synthesize_synthetic_mvars(
        m,
        lean_types::lean::elab::synthetic_m_vars::PostponeBehavior::from_repr(0),
        false,
    )?;
    Ok(result)
}

/// `toTree.go s` (in `toTree`'s `where`).
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.toTree.go", boxed)]
pub fn to_tree_go(m: &mut TermM<'_>, s: Syntax) -> Result<Tree> {
    use crate::elab::port_util::{arg, is_of_kind};
    let term = |k: &str| name_of(&["Lean", "Parser", "Term", k]);
    if is_of_kind(&s, &term("binop")) {
        return to_tree_process_bin_op(
            m,
            &s,
            BinOpKind::Regular,
            arg(&s, 1),
            arg(&s, 2),
            arg(&s, 3),
        );
    }
    if is_of_kind(&s, &term("binop_lazy")) {
        return to_tree_process_bin_op(m, &s, BinOpKind::Lazy, arg(&s, 1), arg(&s, 2), arg(&s, 3));
    }
    if is_of_kind(&s, &term("unop")) {
        return to_tree_process_un_op(m, &s, arg(&s, 1), arg(&s, 2));
    }
    if is_of_kind(&s, &term("leftact")) {
        return to_tree_process_bin_op(
            m,
            &s,
            BinOpKind::Leftact,
            arg(&s, 1),
            arg(&s, 2),
            arg(&s, 3),
        );
    }
    if is_of_kind(&s, &term("rightact")) {
        return to_tree_process_bin_op(
            m,
            &s,
            BinOpKind::Rightact,
            arg(&s, 1),
            arg(&s, 2),
            arg(&s, 3),
        );
    }
    if is_of_kind(&s, &term("paren")) {
        let lparen = arg(&s, 0);
        if is_of_kind(&lparen, &term("hygienicLParen")) {
            let h = arg(&lparen, 1);
            if is_of_kind(&h, &name_of(&["hygieneInfo"])) {
                let e = arg(&s, 1);
                let info = slean_init::core_data::init::meta::defs::tsyntax_get_hygiene_info(
                    &lean_types::init::prelude::TSyntax::from_obj(h.into_obj()),
                );
                return if crate::elab::builtin_notation::has_cdot_entry(
                    e.clone(),
                    &LOption::some(info),
                ) {
                    to_tree_process_leaf(m, s)
                } else {
                    to_tree_go(m, e)
                };
            }
        }
    }
    let s2 = s.clone();
    tem::with_ref(m, &s, move |m| {
        let Some((macro_name, s_prime)) =
            crate::elab::term::term_elab_m::expand_macro_reporting_deprecated_q(m, &s2)?
        else {
            return to_tree_process_leaf(m, s2.clone());
        };
        let (s4, sp2) = (s2.clone(), s_prime.clone());
        let (k, _scope_k) = action(move |m| {
            let nested =
                crate::elab::term::term_elab_m::with_deprecation_context_for_syntax(m, &s4, |m| {
                    to_tree_go(m, sp2.clone())
                })?;
            Ok(
                Tree::macro_expansion(macro_name.clone(), s4.clone(), sp2.clone(), nested)
                    .into_obj(),
            )
        });
        ::lean_obj::retype_result(
            crate::elab::term::term_elab_m::with_push_macro_expansion_stack(
                m,
                s2.clone(),
                s_prime,
                k,
            ),
        )
    })
}

/// `toTree.processBinOp ref kind f lhs rhs` (the `leftact%`/`rightact%` operand on the acted side
/// is a leaf).
fn to_tree_process_bin_op(
    m: &mut TermM<'_>,
    r: &Syntax,
    kind: BinOpKind,
    f: Syntax,
    lhs: Syntax,
    rhs: Syntax,
) -> Result<Tree> {
    let Some(fe) = tem::resolve_id_q(m, f.clone(), LString::new("term"), false)?
        .get()
        .cloned()
    else {
        let id = slean_init::core_data::init::prelude::syntax_get_id(&f);
        return throw_unknown_constant_at(m.inner_mut(), &f, id);
    };
    let lhs = if kind == BinOpKind::Leftact {
        to_tree_process_leaf(m, lhs)?
    } else {
        to_tree_go(m, lhs)?
    };
    let rhs = if kind == BinOpKind::Rightact {
        to_tree_process_leaf(m, rhs)?
    } else {
        to_tree_go(m, rhs)?
    };
    Ok(Tree::binop(r.clone(), kind, fe, lhs, rhs))
}

/// `toTree.processUnOp ref f arg`.
fn to_tree_process_un_op(m: &mut TermM<'_>, r: &Syntax, f: Syntax, a: Syntax) -> Result<Tree> {
    let Some(fe) = tem::resolve_id_q(m, f.clone(), LString::new("term"), false)?
        .get()
        .cloned()
    else {
        let id = slean_init::core_data::init::prelude::syntax_get_id(&f);
        return throw_unknown_constant_at(m.inner_mut(), &f, id);
    };
    let arg = to_tree_go(m, a)?;
    Ok(Tree::unop(r.clone(), fe, arg))
}

/// `toTree.processLeaf s`: `s` elaborated without expected type, with the info trees it made.
/// `toTree.processLeaf s`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.toTree.processLeaf",
    boxed
)]
pub fn to_tree_process_leaf(m: &mut TermM<'_>, s: Syntax) -> Result<Tree> {
    let e = tem::elab_term(m, s.clone(), LOption::none(), true, true)?;
    let info = crate::elab::info_tree::main::get_reset_info_trees(m);
    Ok(Tree::term(s, info, e))
}

/// `hasCoe fromType toType`: whether a value of `fromType` coerces to `toType` (`coerceSimple?`
/// on a local `x : fromType`; never when `CoeT` is not declared).
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.hasCoe", boxed)]
pub fn has_coe(m: &mut TermM<'_>, from_type: Expr, to_type: Expr) -> Result<bool> {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().inner().with_state(|st| st.env().clone());
    if !crate::env::environment::contains(env, name_of(&["CoeT"]), true) {
        return Ok(false);
    }
    let (ctx, x) =
        crate::elab::port_util::local_decl_ctx(m.inner_mut(), name_of(&["x"]), 0, from_type, 0)?;
    tem::with_meta_ctx(m, &ctx, move |m| {
        let r = crate::meta::coe::exports::coerce_simple_q(m.inner_mut(), x, to_type)?;
        Ok(matches!(
            r.view(),
            lean_types::lean::data::l_option::LOptionView::Some { .. }
        ))
    })
}

/// `Op.analyze t expectedType?`: the maximal type of the tree's leaves (starting from the
/// expected type when it is known), whether two of them are incomparable, and whether a leaf's
/// type is unknown.
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.analyze", boxed)]
pub fn analyze(
    m: &mut TermM<'_>,
    t: Tree,
    expected_type_q: LOption<Expr>,
) -> Result<lean_types::lean::elab::extra::AnalyzeResult> {
    let max = match expected_type_q.get().cloned() {
        None => None,
        Some(et) => {
            let et = crate::elab::app::instantiate_mvars_meta_spec(m.inner_mut(), et)?;
            let et = crate::data::vocab::expr2::cleanup_annotations(et);
            if is_unknown(&et) { None } else { Some(et) }
        }
    };
    let mut st = (max, false, false);
    analyze_go(m, &mut st, &t)?;
    let max_q = match st.0 {
        Some(e) => LOption::some(e),
        None => LOption::none(),
    };
    Ok(lean_types::lean::elab::extra::AnalyzeResult::mk(
        max_q, st.1, st.2,
    ))
}

/// `analyze.go t` (the `StateRefT AnalyzeResult` state: `max?`, `hasUncomparable`, `hasUnknown`).
fn analyze_go(m: &mut TermM<'_>, st: &mut (Option<Expr>, bool, bool), t: &Tree) -> Result<()> {
    if st.1 {
        return Ok(());
    }
    match t.view() {
        TreeView::MacroExpansion { nested, .. } => {
            let n = nested.clone();
            analyze_go(m, st, &n)
        }
        TreeView::Binop { kind, lhs, rhs, .. } => {
            let (kind, lhs, rhs) = (kind, lhs.clone(), rhs.clone());
            match kind {
                BinOpKind::Leftact => analyze_go(m, st, &rhs),
                BinOpKind::Rightact => analyze_go(m, st, &lhs),
                _ => {
                    analyze_go(m, st, &lhs)?;
                    analyze_go(m, st, &rhs)
                }
            }
        }
        TreeView::Unop { arg, .. } => {
            let a = arg.clone();
            analyze_go(m, st, &a)
        }
        TreeView::Term { val, .. } => {
            let ty = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), val.clone())?;
            let ty = crate::elab::app::instantiate_mvars_meta_spec(m.inner_mut(), ty)?;
            let ty = crate::data::vocab::expr2::cleanup_annotations(ty);
            if is_unknown(&ty) {
                st.2 = true;
                return Ok(());
            }
            let Some(max) = st.0.clone() else {
                st.0 = Some(ty);
                return Ok(());
            };
            let (mx, ty2) = (max.clone(), ty.clone());
            let (check, _scope_check) = crate::elab::scoped::scoped_monadic_fn::<
                lean_types::monad::MetaFamily,
            >(0, move |mm, _| {
                use lean_types::lean::meta::basic::{ConfigApi, ContextApi as MetaContextApi};
                let ctx = mm.ctx().clone();
                let cfg = crate::meta::basic_state::exports::context_config(&ctx)
                    .with_is_def_eq_stuck_ex(true);
                let ctx = MetaContextApi::with_keyed_config(
                    ctx,
                    crate::meta::basic_state::exports::config_to_config_with_key(cfg),
                );
                let (a, b) = (mx.clone(), ty2.clone());
                mm.with_ctx(&ctx, move |mm| {
                    crate::meta::basic_misc::exports::is_def_eq_guarded(mm, a, b)
                })
                .map(|v| lean_types::Boxed::new(v).into_obj())
                .map_err(|e| e.into_obj())
            });
            let same = crate::meta::scoped::exports::with_new_mctx_depth_imp(
                m.inner_mut(),
                false,
                check.into_obj(),
            )
            .map(lean_types::Boxed::<bool>::from_obj)?
            .get();
            if same {
                return Ok(());
            }
            if has_coe(m, ty.clone(), max.clone())? {
                return Ok(());
            }
            if has_coe(m, max.clone(), ty.clone())? {
                st.0 = Some(ty);
                return Ok(());
            }
            let (mx, ty3) = (max, ty);
            crate::core::rt::trace::trace(m, ELAB_BINOP.get(), move || {
                crate::m!("uncomparable types: ", mx, ", ", ty3)
            })?;
            st.1 = true;
            Ok(())
        }
    }
}

/// `getMonadForIn expectedType?`: the monad `M` of an expected type `M α`.
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.getMonadForIn", boxed)]
pub fn get_monad_for_in(m: &mut TermM<'_>, expected_type_q: LOption<Expr>) -> Result<Expr> {
    use crate::elab::port_util::{text, throw_error};
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return throw_error(
            m,
            text("invalid 'for_in%' notation, expected type is not available"),
        );
    };
    match crate::meta::coe::exports::is_type_app_q(m.inner_mut(), expected_type.clone())?.get() {
        Some(p) => {
            use lean_types::ProdApi;
            Ok(p.fst().clone())
        }
        None => {
            let msg = crate::m!(
                "invalid 'for_in%' notation, expected type is not of the form `M α`",
                crate::data::vocab::message_format::indent_expr_port(expected_type)
            );
            throw_error(m, msg)
        }
    }
}

/// `throwForInFailure forInInstance`.
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.throwForInFailure", boxed)]
pub fn throw_for_in_failure(m: &mut TermM<'_>, for_in_instance: Expr) -> Result<Expr> {
    let msg = crate::m!(
        "failed to synthesize instance for 'for_in%' notation",
        crate::data::vocab::message_format::indent_expr_port(for_in_instance)
    );
    crate::elab::port_util::throw_error(m, msg)
}

/// The shared body of `elabForIn` and `elabForIn'`: `forIn`/`forIn'` applied to the collection,
/// the initial value and the body, with the monad, element type and instance as named arguments.
fn elab_for_in_core(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
    primed: bool,
) -> Result<Expr> {
    use crate::elab::port_util::{arg, throw_error};
    use lean_types::lean::elab::arg::{NamedArg, NamedArgApi};
    let col = arg(stx, 1);
    let init = arg(stx, 2);
    let body = arg(stx, 3);
    tem::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let col_e = tem::elab_term(m, col, LOption::none(), true, true)?;
    let mon = get_monad_for_in(m, expected_type_q.clone())?;
    let col_type = crate::meta::infer_type::exports::infer_type_imp(m.inner_mut(), col_e.clone())?;
    let u = crate::meta::meta_basic::exports::mk_fresh_level_mvar(m.inner_mut())?;
    let sort = crate::data::vocab::expr::mk_sort(crate::data::vocab::level::mk_level_succ(u));
    let elem_type = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut(),
        LOption::some(sort),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        Name::anonymous(),
    )?;
    let attempt = (|| -> Result<Expr> {
        if primed {
            let mem_cls = crate::meta::app_builder::exports::mk_app_m(
                m.inner_mut(),
                name_of(&["Membership"]),
                LArray::from_vec(vec![elem_type.clone(), col_type.clone()]),
            )?;
            let mem_type = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
                m.inner_mut(),
                LOption::some(mem_cls),
                lean_types::lean::metavar_context::MetavarKind::from_repr(0),
                Name::anonymous(),
            )?;
            crate::meta::app_builder::exports::mk_app_m(
                m.inner_mut(),
                name_of(&["ForIn'"]),
                LArray::from_vec(vec![
                    mon.clone(),
                    col_type.clone(),
                    elem_type.clone(),
                    mem_type,
                ]),
            )
        } else {
            crate::meta::app_builder::exports::mk_app_m(
                m.inner_mut(),
                name_of(&["ForIn"]),
                LArray::from_vec(vec![mon.clone(), col_type.clone(), elem_type.clone()]),
            )
        }
    })();
    let for_in_instance = match attempt {
        Ok(i) => i,
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                return Err(ex);
            }
            tem::try_postpone(m)?;
            let head = if primed {
                "failed to construct `ForIn'` instance for collection"
            } else {
                "failed to construct 'ForIn' instance for collection"
            };
            let msg = crate::m!(
                head,
                crate::data::vocab::message_format::indent_expr_port(col_type),
                "\nand monad",
                crate::data::vocab::message_format::indent_expr_port(mon)
            );
            return throw_error(m, msg);
        }
    };
    let r = crate::meta::synth_instance::exports::try_synth_instance(
        m.inner_mut(),
        for_in_instance.clone(),
        LOption::none(),
    )?;
    match r.view() {
        lean_types::lean::data::l_option::LOptionView::Some { a0: inst } => {
            let inst = inst.clone();
            // ``forIn' and ``forIn resolve to the class methods
            let fn_name = if primed {
                name_of(&["ForIn'", "forIn'"])
            } else {
                name_of(&["ForIn", "forIn"])
            };
            let for_in_fn = crate::elab::term::term_elab_m::mk_const(m, fn_name, List::nil())?;
            let named = |n: &str, e: Expr| {
                NamedArg::mk(
                    Syntax::missing(),
                    name_of(&[n]),
                    Arg::expr(e),
                    Nat::from_u64(0),
                )
            };
            let named_args = LArray::from_vec(vec![
                named("m", mon),
                named("α", elem_type),
                named("self", inst),
            ]);
            let args = LArray::from_vec(vec![Arg::expr(col_e), Arg::stx(init), Arg::stx(body)]);
            crate::elab::app::elab_app_args(
                m,
                for_in_fn,
                named_args,
                args,
                expected_type_q,
                false,
                false,
                false,
            )
        }
        lean_types::lean::data::l_option::LOptionView::Undef => {
            tem::try_postpone(m)?;
            throw_for_in_failure(m, for_in_instance)
        }
        lean_types::lean::data::l_option::LOptionView::None => {
            throw_for_in_failure(m, for_in_instance)
        }
    }
}

/// `elabForIn` (`@[builtin_term_elab forInMacro]`): `for_in% col init body`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.forInMacro",
    decl = "Lean.Elab.Term.elabForIn",
    lean_src = "Lean/Elab/Extra.lean:26",
    range = "26:32-50:31",
    selection = "26:36-26:45"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabForIn", boxed)]
pub fn elab_for_in(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    if !crate::elab::port_util::is_of_kind(
        &stx,
        &name_of(&["Lean", "Parser", "Term", "forInMacro"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    elab_for_in_core(m, &stx, expected_type_q, false)
}

/// `elabForIn'` (`@[builtin_term_elab forInMacro']`): `for_in'% col init body`.
#[lean_obj::builtin_term_elab(
    "Lean.Parser.Term.forInMacro'",
    decl = "Lean.Elab.Term.elabForIn'",
    lean_src = "Lean/Elab/Extra.lean:52",
    range = "52:33-78:31",
    selection = "52:37-52:47"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabForIn'", boxed)]
pub fn elab_for_in_prime(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    if !crate::elab::port_util::is_of_kind(
        &stx,
        &name_of(&["Lean", "Parser", "Term", "forInMacro'"]),
    ) {
        return Err(crate::elab::exception::unsupported_syntax_exception());
    }
    elab_for_in_core(m, &stx, expected_type_q, true)
}

/// `elabListLitAux` (`@[builtin_term_elab listTreeLit]`): `%[a, b, …]`, the list literal of the
/// elements elaborated at the element type, as a tree of `let`s that keeps the expression shallow
/// (`mkTree`).
#[lean_obj::builtin_term_elab(
    "listTreeLit",
    decl = "Lean.Elab.Term.elabListLitAux",
    lean_src = "Lean/Elab/Extra.lean:80"
)]
#[lean_obj::lean_export("Lean.Elab.Term.elabListLitAux", boxed)]
pub fn elab_list_lit_aux(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use crate::data::vocab::expr::{mk_app, mk_const};
    let elem_stxs = crate::tactic::syntax::sep_args(&crate::tactic::syntax::arg(stx, 1));
    let (u, alpha, list_type) = elab_list_lit_aux_get_list_info(m, expected_type_q)?;
    let nil = mk_app(
        mk_const(name_of(&["List", "nil"]), List::from_vec(vec![u.clone()])),
        alpha.clone(),
    );
    let cons = mk_app(
        mk_const(name_of(&["List", "cons"]), List::from_vec(vec![u])),
        alpha.clone(),
    );
    let mut elems = Vec::with_capacity(elem_stxs.len());
    for e in elem_stxs {
        elems.push(tem::elab_term_ensuring_type(
            m,
            e,
            LOption::some(alpha.clone()),
            true,
            true,
            LOption::none(),
        )?);
    }
    Ok(elab_list_lit_aux_mk_tree(
        &cons,
        &list_type,
        &elems,
        0,
        elems.len(),
        nil,
    ))
}

/// `elabListLitAux.getListInfo expectedType?`: the universe, element type and list type of the
/// literal: fresh metavariables, unified with the expected type when there is one.
fn elab_list_lit_aux_get_list_info(
    m: &mut TermM<'_>,
    expected_type_q: LOption<Expr>,
) -> Result<(lean_types::lean::level::Level, Expr, Expr)> {
    use crate::data::vocab::expr::{mk_app, mk_const};
    let list = |u: &lean_types::lean::level::Level, alpha: &Expr| {
        mk_app(
            mk_const(name_of(&["List"]), List::from_vec(vec![u.clone()])),
            alpha.clone(),
        )
    };
    let mut u = crate::meta::meta_basic::exports::mk_fresh_level_mvar(m.inner_mut())?;
    let sort =
        crate::data::vocab::expr::mk_sort(crate::data::vocab::level::mk_level_succ(u.clone()));
    let mut alpha = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
        m.inner_mut(),
        LOption::some(sort),
        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        Name::anonymous(),
    )?;
    let mut list_type = list(&u, &alpha);
    if let Some(expected_type) = expected_type_q.get() {
        crate::meta::basic_misc::exports::is_def_eq(
            m.inner_mut(),
            expected_type.clone(),
            list(&u, &alpha),
        )?;
        u = crate::meta::imports::instantiate_level_mvars(m.inner_mut(), u);
        alpha = tem::instantiate_mvars_spec(m, alpha)?;
        list_type = tem::instantiate_mvars_spec(m, list_type)?;
    }
    Ok((u, alpha, list_type))
}

/// `elabListLitAux.mkTree cons listType elems lo hi tail`: `elems[lo:hi]` consed onto `tail`; a
/// run of 8 elements or more is split in half, its second half bound first
/// (`let x := <second half onto tail>; <first half onto x>`).
fn elab_list_lit_aux_mk_tree(
    cons: &Expr,
    list_type: &Expr,
    elems: &[Expr],
    lo: usize,
    hi: usize,
    tail: Expr,
) -> Expr {
    use crate::data::vocab::expr::{mk_app2, mk_let};
    if hi - lo < 8 {
        elems[lo..hi]
            .iter()
            .rev()
            .fold(tail, |acc, e| mk_app2(cons.clone(), e.clone(), acc))
    } else {
        let mid = lo + (hi - lo) / 2;
        mk_let(
            name_of(&["x"]),
            list_type.clone(),
            elab_list_lit_aux_mk_tree(cons, list_type, elems, mid, hi, tail),
            elab_list_lit_aux_mk_tree(cons, list_type, elems, lo, mid, Expr::bvar(Nat::small(0))),
            false,
        )
    }
}

/// `toTree.processBinOp ref kind f lhs rhs` (the export: owned reference syntax).
#[lean_obj::lean_export("_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.toTree.processBinOp", boxed, repr(x1 = u8))]
pub fn to_tree_process_bin_op_entry(
    m: &mut TermM<'_>,
    r: Syntax,
    kind: BinOpKind,
    f: Syntax,
    lhs: Syntax,
    rhs: Syntax,
) -> Result<Tree> {
    to_tree_process_bin_op(m, &r, kind, f, lhs, rhs)
}

/// `toTree.processUnOp ref f arg` (the export: owned reference syntax).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Extra.0.Lean.Elab.Term.Op.toTree.processUnOp",
    boxed
)]
pub fn to_tree_process_un_op_entry(
    m: &mut TermM<'_>,
    r: Syntax,
    f: Syntax,
    a: Syntax,
) -> Result<Tree> {
    to_tree_process_un_op(m, &r, f, a)
}

/// `throwUnknownConstantAt ref c` at the `MetaM` under `TermElabM` (src/Lean/Exception.lean).
fn throw_unknown_constant_at<T>(m: &mut MetaM<'_>, r: &Syntax, c: Name) -> Result<T> {
    crate::core::rt::monad_env::throw_unknown_constant_at_with(
        m,
        r,
        c,
        &mut crate::core::rt::monad_env::default_add,
    )
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "extra/derived.rs"]
pub mod derived;
