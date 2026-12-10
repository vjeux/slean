//! Port of Lean v4.36.0's `src/Lean/Elab/Extra.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): the `binop%`/`binrel%` elaborators' coercion-insertion protocol (`applyCoe`, `toExpr`,
//! `toExprCore`, the default-instance checks) and `default_or_ofNonempty%`. Building the operator
//! tree (`toTree`, which expands macros in `MacroM`), `analyze` and `hasCoe`, and the `for in`
//! elaborators stay compiled for now.

use crate::options::name_of;
use crate::term::term_elab_m as tem;
use lean_calls::lean::message::string_to_message_data;
use lean_obj::closure::Closure;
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
    string_to_message_data(LString::new(s))
}

static ELAB_BINOP: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "binop"]));

/// A `TermElabM` action from a Rust closure, for the combinators that take one.
fn action(f: impl FnOnce(&mut TermM<'_>) -> Result<Obj> + 'static) -> Obj {
    let f = std::cell::RefCell::new(Some(f));
    Closure::from_monadic_fn::<TermFamily>(0, move |m, _args| {
        let f = f.borrow_mut().take().expect("a TermElabM action runs once");
        f(m).map_err(|e| e.into_obj())
    })
    .into_obj()
}

/// `isUnknown e`: a metavariable, possibly applied, under `let`s or metadata.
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
pub fn mk_bin_op(m: &mut TermM<'_>, lazy: bool, f: Expr, lhs: Expr, rhs: Expr) -> Result<Expr> {
    let rhs = if lazy {
        lean_calls::lean::meta::basic::mk_fun_unit(m.inner_mut(), rhs)?
    } else {
        rhs
    };
    crate::app::elab_app_args(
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
pub fn mk_un_op(m: &mut TermM<'_>, f: Expr, arg: Expr) -> Result<Expr> {
    crate::app::elab_app_args(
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
pub fn to_expr_core(m: &mut TermM<'_>, t: Tree) -> Result<Expr> {
    match t.view() {
        TreeView::Term {
            info_trees, val, ..
        } => {
            crate::info_tree::main::append_info_trees(m, info_trees.clone());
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
                let x = action(move |m| {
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
                let x = action(move |m| {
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
                let x = action(move |m| {
                    let inner = action(move |m| Ok(to_expr_core(m, nested)?.into_obj()));
                    lean_calls::lean::elab::extra::with_macro_expansion_at_to_expr_core(
                        m, sa, sb, inner,
                    )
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
    let head = lean_calls::lean::expr::get_app_fn(max_type);
    let ExprView::Const {
        decl_name: type_name,
        ..
    } = head.view()
    else {
        return Ok(false);
    };
    let class_name = lean_calls::lean::data::name::get_prefix(f_name);
    let def_instances = lean_calls::lean::elab::extra::get_default_instances_at_has_heterogeneous_default_instances(m, &class_name)?;
    if def_instances.iter().count() <= 1 {
        return Ok(false);
    }
    for p in def_instances.iter() {
        let inst_name = p.fst().clone();
        let info =
            lean_calls::lean::elab::extra::get_const_info_at_has_heterogeneous_default_instances(
                m, inst_name,
            )?;
        let body =
            lean_calls::lean::expr::get_forall_body(&lean_calls::lean::declaration::r_type(&info));
        if let ExprView::App { r#fn: f1, .. } = body.view() {
            if let ExprView::App {
                r#fn: f2,
                arg: rhs_type,
            } = f1.view()
            {
                if let ExprView::App { arg: lhs_type, .. } = f2.view() {
                    if lhs && lean_calls::lean::expr::is_app_of(rhs_type, type_name) {
                        return Ok(true);
                    }
                    if !lhs && lean_calls::lean::expr::is_app_of(lhs_type, type_name) {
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
pub fn has_homogeneous_instance(m: &mut MetaM<'_>, f: &Expr, max_type: Expr) -> Result<bool> {
    let ExprView::Const {
        decl_name: f_name, ..
    } = f.view()
    else {
        return Ok(false);
    };
    let class_name = lean_calls::lean::data::name::get_prefix(f_name);
    let r = (|| -> Result<bool> {
        let inst = lean_calls::lean::meta::app_builder::mk_app_m(
            m,
            class_name,
            LArray::from_vec(vec![max_type.clone(), max_type.clone(), max_type.clone()]),
        )?;
        let r =
            lean_calls::lean::meta::synth_instance::try_synth_instance(m, inst, LOption::none())?;
        Ok(matches!(
            r.view(),
            lean_types::lean::data::l_option::LOptionView::Some { .. }
        ))
    })();
    match r {
        Ok(b) => Ok(b),
        Err(e)
            if lean_calls::lean::exception::is_interrupt(&e)
                || lean_calls::lean::core_m::is_runtime(e.clone()) =>
        {
            Err(e)
        }
        Err(_) => Ok(false),
    }
}

/// `applyCoe t maxType isPred`: coercions to `maxType` inserted at the leaves that need them.
pub fn apply_coe(m: &mut TermM<'_>, t: Tree, max_type: Expr, is_pred: bool) -> Result<Tree> {
    apply_coe_go(m, max_type, t, LOption::none(), false, is_pred)
}

/// `applyCoe.go t maxType f? lhs isPred`.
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
                let info_trees = crate::info_tree::main::get_reset_info_trees(m);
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
            let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), e.clone())?;
            let ty = lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m, ty)?;
            let ty = lean_calls::lean::expr::cleanup_annotations(ty);
            let (e1, t1, x1) = (e.clone(), ty.clone(), max_type.clone());
            slean_core::rt::trace::trace(m, ELAB_BINOP.get(), move || {
                compose_all(vec![
                    text("visiting "),
                    lean_calls::lean::message::of_expr(e1),
                    text(" : "),
                    lean_calls::lean::message::of_expr(t1),
                    text(" =?= "),
                    lean_calls::lean::message::of_expr(x1),
                ])
            })?;
            if is_unknown(&ty) {
                if let Some(f) = f_q.get() {
                    if has_heterogeneous_default_instances(m.inner_mut(), f, &max_type, lhs)? {
                        return Ok(t);
                    }
                }
            }
            if lean_calls::lean::meta::basic::is_def_eq_guarded(
                m.inner_mut(),
                max_type.clone(),
                ty.clone(),
            )? {
                return Ok(t);
            }
            let (e2, t2, x2) = (e.clone(), ty, max_type.clone());
            slean_core::rt::trace::trace(m, ELAB_BINOP.get(), move || {
                compose_all(vec![
                    text("added coercion: "),
                    lean_calls::lean::message::of_expr(e2),
                    text(" : "),
                    lean_calls::lean::message::of_expr(t2),
                    text(" => "),
                    lean_calls::lean::message::of_expr(x2),
                ])
            })?;
            let r2 = r.clone();
            tem::with_ref(m, &r2, move |m| {
                let c = lean_calls::lean::elab::term::term_elab_m::mk_coe(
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
                let x = action(move |m| {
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
        Some(e) => lean_calls::lean::message::of_expr(e.clone()),
        None => text("<not-available>"),
    }
}

fn bool_msg(b: bool) -> MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi};
    lean_calls::lean::message::of_format(Format::text(LString::new(if b {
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
pub fn to_expr(m: &mut TermM<'_>, tree: Tree, expected_type_q: LOption<Expr>) -> Result<Expr> {
    let r = lean_calls::lean::elab::extra::analyze(m, tree.clone(), expected_type_q.clone())?;
    let r2 = r.clone();
    slean_core::rt::trace::trace(m, ELAB_BINOP.get(), move || analyze_msg(&r2))?;
    let ensure = |m: &mut TermM<'_>, e: Expr| {
        lean_calls::lean::elab::term::term_elab_m::ensure_has_type(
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
        let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), result.clone())?;
        lean_calls::lean::meta::basic::is_def_eq_guarded(m.inner_mut(), ty, max_type)?;
    }
    let res2 = result.clone();
    slean_core::rt::trace::trace(m, ELAB_BINOP.get(), move || {
        MessageData::compose(text("result: "), lean_calls::lean::message::of_expr(res2))
    })?;
    ensure(m, result)
}

/// `elabOp`: `binop%`, `binop_lazy%`, `leftact%`, `rightact%` and `unop%` trees.
pub fn elab_op(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    let tree = lean_calls::lean::elab::extra::to_tree(m, stx)?;
    to_expr(m, tree, expected_type_q)
}

/// `elabBinOp` (`elabOp`).
pub fn elab_bin_op(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    elab_op(m, stx, expected_type_q)
}

/// `elabBinOpLazy` (`elabOp`).
pub fn elab_bin_op_lazy(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_op(m, stx, expected_type_q)
}

/// `elabLeftact` (`elabOp`).
pub fn elab_leftact(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_op(m, stx, expected_type_q)
}

/// `elabRightact` (`elabOp`).
pub fn elab_rightact(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_op(m, stx, expected_type_q)
}

/// `elabUnOp` (`elabOp`).
pub fn elab_un_op(m: &mut TermM<'_>, stx: Syntax, expected_type_q: LOption<Expr>) -> Result<Expr> {
    elab_op(m, stx, expected_type_q)
}

/// `elabDefaultOrNonempty`: `default_or_ofNonempty%`: `default`, else `Classical.ofNonempty`,
/// else an error (or a labeled `sorry` with `unsafe`).
pub fn elab_default_or_nonempty(
    m: &mut TermM<'_>,
    stx: &Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    tem::try_postpone_if_none_or_mvar(m, expected_type_q.clone())?;
    let Some(expected_type) = expected_type_q.get().cloned() else {
        return lean_calls::lean::elab::term::term_elab_m::term_throw_error(
            m,
            text("invalid 'default_or_ofNonempty%', expected type is not known"),
        )
        .map(|_| unreachable!("throwError returns no value"));
    };
    let uncatchable = |e: &Exception| {
        lean_calls::lean::exception::is_interrupt(e)
            || lean_calls::lean::core_m::is_runtime(e.clone())
    };
    match lean_calls::lean::meta::app_builder::mk_default(m.inner_mut(), expected_type.clone()) {
        Ok(e) => return Ok(e),
        Err(e) if uncatchable(&e) => return Err(e),
        Err(_) => {}
    }
    match lean_calls::lean::meta::app_builder::mk_of_nonempty(m.inner_mut(), expected_type.clone())
    {
        Ok(e) => return Ok(e),
        Err(e) if uncatchable(&e) => return Err(e),
        Err(_) => {}
    }
    if lean_calls::init::meta::defs::is_none(&lean_calls::init::prelude::get_arg(
        stx,
        &Nat::from_u64(1),
    )) {
        let msg = compose_all(vec![
            text("failed to synthesize '"),
            lean_calls::lean::message::of_const_name(name_of(&["Inhabited"]), false),
            text("' or '"),
            lean_calls::lean::message::of_const_name(name_of(&["Nonempty"]), false),
            text("' instance for"),
            lean_calls::lean::message::indent_expr(expected_type),
            text(
                "\n\nIf this type is defined using the 'structure' or 'inductive' command, you can try adding a 'deriving Nonempty' clause to it.",
            ),
        ]);
        return lean_calls::lean::elab::term::term_elab_m::term_throw_error(m, msg)
            .map(|_| unreachable!("throwError returns no value"));
    }
    lean_calls::lean::meta::sorry::mk_labeled_sorry(m.inner_mut(), expected_type, false, true)
}

static ELAB_BINREL: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Elab", "binrel"]));
static BOOL: LeanLazy<Name> = LeanLazy::new(|| name_of(&["Bool"]));

fn bool_const() -> Expr {
    Expr::r#const(BOOL.get().clone(), List::from_vec(vec![]))
}

/// `withNewMCtxDepth <| isDefEq t (mkSort Level.zero)`: whether `t` is `Prop` without assigning
/// outer metavariables.
fn is_prop_at_new_depth(m: &mut TermM<'_>, t: Expr) -> Result<bool> {
    use lean_types::lean::level::{Level, LevelApi};
    let k = action(move |m| {
        let b = lean_calls::lean::meta::basic::is_expr_def_eq(
            m.inner_mut(),
            t,
            Expr::sort(Level::zero()),
        )?;
        Ok(Obj::boxed(b as usize))
    });
    let r =
        lean_calls::lean::elab::extra::with_new_mctx_depth_at_to_bool_if_necessary(m, k, false)?;
    Ok(r.unbox() == Some(1))
}

/// `elabBinRelCore.toBoolIfNecessary noProp e`: with `noProp`, a proposition coerced to `Bool`.
pub fn elab_bin_rel_core_to_bool_if_necessary(
    m: &mut TermM<'_>,
    no_prop: bool,
    e: Expr,
) -> Result<Expr> {
    if no_prop {
        let t = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), e.clone())?;
        if is_prop_at_new_depth(m, t)? {
            return lean_calls::lean::elab::term::term_elab_m::ensure_has_type(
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
pub fn elab_bin_rel_core(
    m: &mut TermM<'_>,
    no_prop: bool,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    use lean_calls::init::prelude::get_arg;
    let arg = |i: u64| get_arg(&stx, &Nat::from_u64(i));
    let f_stx = arg(1);
    let Some(f) = tem::resolve_id_q(m, f_stx.clone(), LString::new("term"), false)?
        .get()
        .cloned()
    else {
        let id = lean_calls::init::prelude::get_id(&f_stx);
        return lean_calls::lean::elab::extra::throw_unknown_constant_at_extra(m, &f_stx, id)
            .map(|_| unreachable!("throwUnknownConstantAt returns no value"));
    };
    let (lhs_stx, rhs_stx) = (arg(2), arg(3));
    let k = action(move |m| {
        let lhs = {
            let l = lhs_stx.clone();
            tem::with_ref(m, &lhs_stx, move |m| {
                lean_calls::lean::elab::extra::to_tree(m, l)
            })?
        };
        let rhs = {
            let r = rhs_stx.clone();
            tem::with_ref(m, &rhs_stx, move |m| {
                lean_calls::lean::elab::extra::to_tree(m, r)
            })?
        };
        let tree = Tree::binop(
            stx.clone(),
            BinOpKind::Regular,
            f.clone(),
            lhs.clone(),
            rhs.clone(),
        );
        let r = lean_calls::lean::elab::extra::analyze(m, tree.clone(), LOption::none())?;
        let r2 = r.clone();
        slean_core::rt::trace::trace(m, ELAB_BINREL.get(), move || analyze_msg(&r2))?;
        let Some(max_type) = r.max_q().get().cloned().filter(|_| !r.has_uncomparable()) else {
            let lhs = to_expr_core(m, lhs)?;
            let rhs = to_expr_core(m, rhs)?;
            let lhs = tem::with_ref(m, &lhs_stx, |m| {
                elab_bin_rel_core_to_bool_if_necessary(m, no_prop, lhs)
            })?;
            let rhs = tem::with_ref(m, &rhs_stx, |m| {
                elab_bin_rel_core_to_bool_if_necessary(m, no_prop, rhs)
            })?;
            let lhs_type = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), lhs.clone())?;
            let rhs = tem::with_ref(m, &rhs_stx, |m| {
                lean_calls::lean::elab::term::term_elab_m::ensure_has_type(
                    m,
                    LOption::some(lhs_type),
                    rhs,
                    LOption::none(),
                    LOption::none(),
                )
            })?;
            let e = crate::app::elab_app_args(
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
        slean_core::rt::trace::trace(m, ELAB_BINREL.get(), move || {
            MessageData::compose(text("result: "), lean_calls::lean::message::of_expr(res2))
        })?;
        Ok(result.into_obj())
    });
    Ok(Expr::from_obj(
        crate::synthetic_m_vars::with_synthesize_light_imp(m, k)?,
    ))
}

/// `elabBinRel` (`elabBinRelCore false`).
pub fn elab_bin_rel(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_bin_rel_core(m, false, stx, expected_type_q)
}

/// `elabBinRelNoProp` (`elabBinRelCore true`).
pub fn elab_bin_rel_no_prop(
    m: &mut TermM<'_>,
    stx: Syntax,
    expected_type_q: LOption<Expr>,
) -> Result<Expr> {
    elab_bin_rel_core(m, true, stx, expected_type_q)
}

// ---------------------------------------------------------------------------------------------
// The leaf-type analysis of `binop%` trees.

static COE_T: LeanLazy<Name> = LeanLazy::new(|| name_of(&["CoeT"]));

/// `Op.hasCoe fromType toType`: whether a value of `fromType` coerces to `toType`.
pub fn op_has_coe(m: &mut TermM<'_>, from_type: Expr, to_type: Expr) -> Result<bool> {
    use lean_types::lean::core_m::StateApi as _;
    let env = m.inner().inner().with_state(|s| s.env().clone());
    if !lean_calls::lean::environment::contains(env, COE_T.get().clone(), true) {
        return Ok(false);
    }
    let k = Closure::from_monadic_fn::<TermFamily>(1, move |m, args| {
        let x = Expr::from_obj(args[0].clone());
        (|| -> Result<bool> {
            let r =
                lean_calls::lean::meta::coe::coerce_simple_q(m.inner_mut(), x, to_type.clone())?;
            Ok(matches!(
                r.view(),
                lean_types::lean::data::l_option::LOptionView::Some { .. }
            ))
        })()
        .map(|b| Obj::boxed(b as usize))
        .map_err(|e| e.into_obj())
    });
    let r =
        lean_calls::lean::elab::term::term_elab_m::with_local_decl_at_elab_implicit_lambda_loop(
            m,
            name_of(&["x"]),
            lean_types::lean::expr::BinderInfo::Default as u8,
            from_type,
            k.into_obj(),
            lean_types::lean::local_context::LocalDeclKind::Default as u8,
        )?;
    Ok(r.unbox().unwrap_or(0) != 0)
}

/// The `AnalyzeResult` being computed.
struct AnalyzeState {
    max_q: Option<Expr>,
    has_uncomparable: bool,
    has_unknown: bool,
}

/// `Op.analyze t expectedType?`: the maximal leaf type of the tree (seeded with a known expected
/// type), and whether some leaf types are unknown or uncomparable.
pub fn op_analyze(
    m: &mut TermM<'_>,
    t: Tree,
    expected_type_q: LOption<Expr>,
) -> Result<lean_types::lean::elab::extra::AnalyzeResult> {
    let max_q = match expected_type_q.get().cloned() {
        None => None,
        Some(et) => {
            let et = lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m, et)?;
            let et = lean_calls::lean::expr::cleanup_annotations(et);
            if is_unknown(&et) { None } else { Some(et) }
        }
    };
    let mut st = AnalyzeState {
        max_q,
        has_uncomparable: false,
        has_unknown: false,
    };
    op_analyze_go(m, &t, &mut st)?;
    Ok(lean_types::lean::elab::extra::AnalyzeResult::mk(
        LOption::from_option(st.max_q),
        st.has_uncomparable,
        st.has_unknown,
    ))
}

/// `Op.analyze.go t`.
fn op_analyze_go(m: &mut TermM<'_>, t: &Tree, st: &mut AnalyzeState) -> Result<()> {
    if st.has_uncomparable {
        return Ok(());
    }
    match t.view() {
        TreeView::MacroExpansion { nested, .. } => op_analyze_go(m, nested, st),
        TreeView::Binop {
            kind: BinOpKind::Leftact,
            rhs,
            ..
        } => op_analyze_go(m, rhs, st),
        TreeView::Binop {
            kind: BinOpKind::Rightact,
            lhs,
            ..
        } => op_analyze_go(m, lhs, st),
        TreeView::Binop { lhs, rhs, .. } => {
            op_analyze_go(m, lhs, st)?;
            op_analyze_go(m, rhs, st)
        }
        TreeView::Unop { arg, .. } => op_analyze_go(m, arg, st),
        TreeView::Term { val, .. } => {
            let ty = lean_calls::lean::meta::basic::infer_type(m.inner_mut(), val.clone())?;
            let ty = lean_calls::lean::elab::term::term_elab_m::term_instantiate_mvars(m, ty)?;
            let ty = lean_calls::lean::expr::cleanup_annotations(ty);
            if is_unknown(&ty) {
                st.has_unknown = true;
                return Ok(());
            }
            let Some(max) = st.max_q.clone() else {
                st.max_q = Some(ty);
                return Ok(());
            };
            let (max2, ty2) = (max.clone(), ty.clone());
            let k = Closure::from_monadic_fn::<TermFamily>(0, move |m, _args| {
                use lean_types::lean::meta::basic::{
                    ConfigApi as _, ConfigWithKeyApi as _, ContextApi as _,
                };
                let ctx = m.inner().ctx().clone();
                let cfg = ctx
                    .keyed_config()
                    .config()
                    .clone()
                    .with_is_def_eq_stuck_ex(true);
                let ctx =
                    ctx.with_keyed_config(lean_calls::lean::meta::basic::to_config_with_key(cfg));
                m.inner_mut()
                    .with_ctx(&ctx, |m| {
                        lean_calls::lean::meta::basic::is_expr_def_eq_guarded(
                            m,
                            max2.clone(),
                            ty2.clone(),
                        )
                    })
                    .map(|b| Obj::boxed(b as usize))
                    .map_err(|e| e.into_obj())
            });
            let defeq = lean_calls::lean::elab::extra::with_new_mctx_depth_at_to_bool_if_necessary(
                m,
                k.into_obj(),
                false,
            )?
            .unbox()
            .unwrap_or(0)
                != 0;
            if defeq {
                return Ok(());
            }
            if op_has_coe(m, ty.clone(), max.clone())? {
                return Ok(());
            }
            if op_has_coe(m, max.clone(), ty.clone())? {
                st.max_q = Some(ty);
                return Ok(());
            }
            let (max3, ty3) = (max, ty);
            slean_core::rt::trace::trace(m, ELAB_BINOP.get(), move || {
                [
                    string_to_message_data(LString::new("uncomparable types: ")),
                    lean_calls::lean::message::of_expr(max3),
                    string_to_message_data(LString::new(", ")),
                    lean_calls::lean::message::of_expr(ty3),
                ]
                .into_iter()
                .reduce(MessageData::compose)
                .expect("nonempty")
            })?;
            st.has_uncomparable = true;
            Ok(())
        }
        _ => unreachable!("Tree has four constructors"),
    }
}
