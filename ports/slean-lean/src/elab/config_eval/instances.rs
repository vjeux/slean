//! Port of Lean v4.35.0's `src/Lean/Elab/ConfigEval/Instances.lean` (Copyright Lean FRO, Apache
//! 2.0) on lean-obj's safe API: the `EvalTerm` evaluators of configuration values written as
//! literals (`Bool`, `Nat`, `Int`, `String`, `Option`, `List`, `Array`, products, `DataValue`).

#![forbid(unsafe_code)]

use crate::elab::quot::{arg, args, is_of_kind, matches_ident, matches_null, name};
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi};
use lean_types::monad::TermM;
use lean_types::prelude::*;
use lean_types::{List, Prod};

type R<T> = Result<T, Exception>;

pub(crate) mod imports {
    lean_obj::import! {
        /// `saveState` (MetaM).
        pub fn save_state(m: &mut lean_types::monad::MetaM<'_>) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_Meta_saveState"(m..4);
        /// `SavedState.restore s` (MetaM).
        pub fn restore(m: &mut lean_types::monad::MetaM<'_>, s: &lean_obj::Obj) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> =
            "l_Lean_Meta_SavedState_restore"(s, m..4);
    }
}

fn unsupported<T>() -> R<T> {
    Err(crate::elab::exception::unsupported_syntax_exception())
}

fn term(k: &str) -> Name {
    name(&["Lean", "Parser", "Term", k])
}

fn root(k: &str) -> Name {
    name(&[k])
}

fn c(n: &[&str], lvls: usize) -> Expr {
    let ls: Vec<lean_types::lean::level::Level> = (0..lvls)
        .map(|_| lean_types::lean::level::Level::zero())
        .collect();
    Expr::r#const(name(n), List::from_vec(ls))
}

/// `EvalTerm.evalTermWithInfo expectedType? f stx`: `f` on the unparenthesized syntax at `stx`,
/// then term information for `stx` when info trees are on.
pub fn eval_term_with_info<T>(
    m: &mut TermM<'_>,
    expected: Option<&Expr>,
    stx: &Syntax,
    f: impl FnOnce(&mut TermM<'_>, Syntax) -> R<(T, Expr)>,
) -> R<(T, Expr)> {
    let inner = super::basic::strip_parens(stx.clone());
    let (v, e) = crate::elab::term::term_elab_m::with_ref(m, stx, |m| f(m, inner))?;
    if info_enabled(m) {
        crate::elab::term::term_elab_m::add_term_info_prime(
            m,
            stx.clone(),
            e.clone(),
            lean_types::Option::from_option(expected.cloned()),
            lean_types::Option::none(),
            Name::anonymous(),
            false,
            false,
        )?;
    }
    Ok((v, e))
}

/// `toExpr v` and `toTypeExpr α` through a `ToExpr` instance.
fn to_expr<T: Value>(inst: &lean_types::lean::to_expr::ToExpr<T>, v: T) -> Expr {
    use lean_types::lean::to_expr::ToExprApi as _;
    Expr::from_obj(
        lean_obj::closure::Closure::from_obj(inst.to_expr().clone()).into_apply1(v.into_obj()),
    )
}

fn type_expr<T: Value>(inst: &lean_types::lean::to_expr::ToExpr<T>) -> Expr {
    use lean_types::lean::to_expr::ToExprApi as _;
    inst.to_type_expr().clone()
}

/// `EvalTerm.evalTermWithInfo' f` for a type with a `ToExpr` instance.
fn eval_term_with_info_prime<T: Value>(
    m: &mut TermM<'_>,
    inst: &lean_types::lean::to_expr::ToExpr<T>,
    stx: &Syntax,
    f: impl FnOnce(&mut TermM<'_>, Syntax) -> R<T>,
) -> R<(T, Expr)> {
    let ty = type_expr(inst);
    eval_term_with_info(m, Some(&ty), stx, |m, s| {
        let v = f(m, s)?;
        let e = to_expr(inst, v.clone());
        Ok((v, e))
    })
}

fn pair<T: Value>(r: (T, Expr)) -> Prod<T, Expr> {
    Prod::new(r.0, r.1)
}

/// `evalBoolStx stx`: `true`/`false` (bare or `Bool.`-qualified) or `.true`/`.false`.
pub fn eval_bool_stx(m: &mut TermM<'_>, stx: &Syntax) -> R<(bool, Expr)> {
    use lean_types::BoxedApi as _;
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_BOOL
        .get()
        .clone();
    let r = eval_term_with_info_prime(m, &inst, stx, |_, s| {
        let id = slean_init::core_data::init::prelude::name_erase_macro_scopes(
            &crate::elab::quot::get_id(&s),
        );
        let b = |v| lean_types::Boxed::new(v);
        if id == root("true") || id == name(&["Bool", "true"]) {
            return Ok(b(true));
        }
        if id == root("false") || id == name(&["Bool", "false"]) {
            return Ok(b(false));
        }
        if is_of_kind(&s, &term("dotIdent")) && matches_ident(&arg(&s, 1), &root("true")) {
            return Ok(b(true));
        }
        if is_of_kind(&s, &term("dotIdent")) && matches_ident(&arg(&s, 1), &root("false")) {
            return Ok(b(false));
        }
        unsupported()
    })?;
    Ok((r.0.get(), r.1))
}

/// `evalNatStx stx`: a numeral.
pub fn eval_nat_stx(m: &mut TermM<'_>, stx: &Syntax) -> R<(Nat, Expr)> {
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_NAT
        .get()
        .clone();
    eval_term_with_info_prime(m, &inst, stx, |_, s| {
        if is_of_kind(&s, &root("num")) {
            return Ok(slean_init::core_data::init::meta::defs::tsyntax_get_nat(
                &tsyntax(s),
            ));
        }
        unsupported()
    })
}

fn tsyntax(s: Syntax) -> lean_types::init::prelude::TSyntax {
    lean_types::init::prelude::TSyntax::from_obj(s.into_obj())
}

/// `evalIntStx stx`: a numeral or a negated numeral.
pub fn eval_int_stx(m: &mut TermM<'_>, stx: &Syntax) -> R<(lean_obj::Int, Expr)> {
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_INT
        .get()
        .clone();
    eval_term_with_info_prime(m, &inst, stx, |_, s| {
        if is_of_kind(&s, &root("num")) {
            let n = slean_init::core_data::init::meta::defs::tsyntax_get_nat(&tsyntax(s));
            return Ok(lean_obj::Int::of_nat(&n));
        }
        if is_of_kind(&s, &root("term-_")) && is_of_kind(&arg(&s, 1), &root("num")) {
            let n = slean_init::core_data::init::meta::defs::tsyntax_get_nat(&tsyntax(arg(&s, 1)));
            return Ok(lean_obj::Int::of_nat(&n).neg());
        }
        unsupported()
    })
}

/// `evalStringStx stx`: a string literal.
pub fn eval_string_stx(m: &mut TermM<'_>, stx: &Syntax) -> R<(LString, Expr)> {
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_STRING
        .get()
        .clone();
    eval_term_with_info_prime(m, &inst, stx, |_, s| {
        if is_of_kind(&s, &root("str")) {
            return Ok(slean_init::core_data::init::meta::defs::tsyntax_get_string(
                &tsyntax(s),
            ));
        }
        unsupported()
    })
}

/// Calls an evaluator closure `Term → TermElabM (α × Expr)`.
fn call_ev(m: &mut TermM<'_>, ev: &Obj, stx: Syntax) -> R<(Obj, Expr)> {
    let r = lean_obj::closure::Closure::from_obj(ev.clone())
        .into_call(m, vec![stx.into_obj()])
        .map_err(Exception::from_obj)?;
    let p: Prod<Obj, Expr> = Prod::from_obj(r);
    Ok((p.fst().clone(), p.snd().clone()))
}

/// `evalOptionStx typeExpr ev stx`: `none`, `.none`, or `some x`/`.some x`/`x` evaluated by `ev`.
pub fn eval_option_stx(
    m: &mut TermM<'_>,
    type_expr: &Expr,
    ev: &Obj,
    stx: &Syntax,
) -> R<(Obj, Expr)> {
    let opt_ty = Expr::app(c(&["Option"], 1), type_expr.clone());
    eval_term_with_info(m, Some(&opt_ty), stx, |m, s| {
        let none_ = || {
            let v = lean_types::Option::<Obj>::none().into_obj();
            let e = Expr::app(c(&["Option", "none"], 1), type_expr.clone());
            Ok((v, e))
        };
        if matches_ident(&s, &root("none")) {
            return none_();
        }
        if is_of_kind(&s, &term("dotIdent")) && matches_ident(&arg(&s, 1), &root("none")) {
            return none_();
        }
        let inner = if is_of_kind(&s, &term("app"))
            && matches_ident(&arg(&s, 0), &root("some"))
            && matches_null(&arg(&s, 1), 1)
        {
            arg(&arg(&s, 1), 0)
        } else if is_of_kind(&s, &term("app"))
            && is_of_kind(&arg(&s, 0), &term("dotIdent"))
            && matches_ident(&arg(&arg(&s, 0), 1), &root("some"))
            && matches_null(&arg(&s, 1), 1)
        {
            arg(&arg(&s, 1), 0)
        } else {
            s
        };
        let (v, e) = call_ev(m, ev, inner)?;
        let e = Expr::app(Expr::app(c(&["Option", "some"], 1), type_expr.clone()), e);
        Ok((lean_types::Option::some(v).into_obj(), e))
    })
}

/// `[x, …]`'s or `#[x, …]`'s elements (`$[$xs],*`).
fn sep_elems(s: &Syntax) -> Vec<Syntax> {
    args(&arg(s, 1)).into_iter().step_by(2).collect()
}

/// The values and `List.cons`-built expression of evaluated elements.
fn eval_elems(
    m: &mut TermM<'_>,
    type_expr: &Expr,
    ev: &Obj,
    xs: Vec<Syntax>,
) -> R<(Vec<Obj>, Expr)> {
    let mut vs = Vec::new();
    let mut es = Vec::new();
    for x in xs {
        let (v, e) = call_ev(m, ev, x)?;
        vs.push(v);
        es.push(e);
    }
    let nil = Expr::app(c(&["List", "nil"], 1), type_expr.clone());
    let e = es.into_iter().rev().fold(nil, |acc, x| {
        Expr::app(
            Expr::app(Expr::app(c(&["List", "cons"], 1), type_expr.clone()), x),
            acc,
        )
    });
    Ok((vs, e))
}

/// `evalListStx typeExpr ev stx`: a list literal.
pub fn eval_list_stx(
    m: &mut TermM<'_>,
    type_expr: &Expr,
    ev: &Obj,
    stx: &Syntax,
) -> R<(Obj, Expr)> {
    let ty = Expr::app(c(&["List"], 1), type_expr.clone());
    eval_term_with_info(m, Some(&ty), stx, |m, s| {
        if !is_of_kind(&s, &root("term[_]")) {
            return unsupported();
        }
        let (vs, e) = eval_elems(m, type_expr, ev, sep_elems(&s))?;
        Ok((List::from_vec(vs).into_obj(), e))
    })
}

/// `evalArrayStx typeExpr ev stx`: an array literal.
pub fn eval_array_stx(
    m: &mut TermM<'_>,
    type_expr: &Expr,
    ev: &Obj,
    stx: &Syntax,
) -> R<(Obj, Expr)> {
    let ty = Expr::app(c(&["Array"], 1), type_expr.clone());
    eval_term_with_info(m, Some(&ty), stx, |m, s| {
        if !is_of_kind(&s, &root("term#[_,]")) {
            return unsupported();
        }
        let (vs, e) = eval_elems(m, type_expr, ev, sep_elems(&s))?;
        let e = Expr::app(Expr::app(c(&["List", "toArray"], 1), type_expr.clone()), e);
        Ok((lean_obj::LArray::from_vec(vs).into_obj(), e))
    })
}

/// `evalProdStx typeExpr typeExpr' ev ev' stx`: a pair `(x, x')`.
pub fn eval_prod_stx(
    m: &mut TermM<'_>,
    type_expr: &Expr,
    type_expr2: &Expr,
    ev: &Obj,
    ev2: &Obj,
    stx: &Syntax,
) -> R<(Obj, Expr)> {
    let ty = Expr::app(
        Expr::app(c(&["Prod"], 2), type_expr.clone()),
        type_expr2.clone(),
    );
    eval_term_with_info(m, Some(&ty), stx, |m, s| {
        let lp = arg(&s, 0);
        let hi = arg(&lp, 1);
        let body = arg(&s, 1);
        let ok = is_of_kind(&s, &term("tuple"))
            && is_of_kind(&lp, &term("hygienicLParen"))
            && is_of_kind(&hi, &name(&["hygieneInfo"]))
            && matches_ident(&arg(&hi, 0), &Name::anonymous())
            && matches_null(&body, 3)
            && matches_null(&arg(&body, 2), 1);
        if !ok {
            return unsupported();
        }
        let (v, e) = call_ev(m, ev, arg(&body, 0))?;
        let (v2, e2) = call_ev(m, ev2, arg(&arg(&body, 2), 0))?;
        let mk = c(&["Prod", "mk"], 2);
        let e = [type_expr.clone(), type_expr2.clone(), e, e2]
            .into_iter()
            .fold(mk, Expr::app);
        Ok((Prod::new(v, v2).into_obj(), e))
    })
}

/// `x <|> y` at `TermElabM` (`Meta.orElse`): `y` from `x`'s saved Meta state when `x` throws a
/// catchable exception.
fn or_else<T>(
    m: &mut TermM<'_>,
    x: impl FnOnce(&mut TermM<'_>) -> R<T>,
    y: impl FnOnce(&mut TermM<'_>) -> R<T>,
) -> R<T> {
    let s = imports::save_state(m.inner_mut())?;
    lean_obj::except::try_catch(m, x, |m, _| {
        imports::restore(m.inner_mut(), &s)?;
        y(m)
    })
}

/// `evalDataValueStx stx`: the first of the `Bool`, `Nat`, `Int`, `String` and `Name` evaluators
/// that accepts `stx`.
pub fn eval_data_value_stx(m: &mut TermM<'_>, stx: &Syntax) -> R<(Obj, Expr)> {
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi as _};
    let mk = |ctor: &str, v: DataValue, e: Expr| {
        (
            v.into_obj(),
            Expr::app(c(&["Lean", "DataValue", ctor], 0), e),
        )
    };
    or_else(
        m,
        |m| eval_bool_stx(m, stx).map(|(v, e)| mk("ofBool", DataValue::of_bool(v), e)),
        |m| {
            or_else(
                m,
                |m| eval_nat_stx(m, stx).map(|(v, e)| mk("ofNat", DataValue::of_nat(v), e)),
                |m| {
                    or_else(
                        m,
                        |m| eval_int_stx(m, stx).map(|(v, e)| mk("ofInt", DataValue::of_int(v), e)),
                        |m| {
                            or_else(
                                m,
                                |m| {
                                    eval_string_stx(m, stx)
                                        .map(|(v, e)| mk("ofString", DataValue::of_string(v), e))
                                },
                                |m| {
                                    or_else(
                                        m,
                                        |m| {
                                            let (v, e) = name_stx(m, stx)?;
                                            Ok(mk("ofName", DataValue::of_name(v), e))
                                        },
                                        |_| unsupported(),
                                    )
                                },
                            )
                        },
                    )
                },
            )
        },
    )
}

/// `evalNameStx stx`: a name literal, or a declaration's in double backquotes.
pub(crate) fn name_stx(m: &mut TermM<'_>, stx: &Syntax) -> R<(Name, Expr)> {
    let inst = crate::lean_globals::lean::to_expr::INST_TO_EXPR_NAME
        .get()
        .clone();
    eval_term_with_info_prime(m, &inst, stx, |m, s| {
        if is_of_kind(&s, &term("quotedName"))
            && let Some(n) =
                slean_init::core_data::init::meta::defs::syntax_is_name_lit_q(&arg(&s, 0)).get()
        {
            return Ok(n.clone());
        }
        if is_of_kind(&s, &term("doubleQuotedName")) {
            // (Private names may always be quoted.)
            return crate::elab::quotation::elab::without_exporting(m, |m| {
                let n = crate::elab::info_tree::main::realize_global_const_no_overload_with_info(
                    m.inner_mut().inner_mut(),
                    &arg(&s, 2),
                    None,
                )?;
                crate::elab::term_ops::record_extra_mod_use_from_decl(m, n.clone(), false)?;
                Ok(n)
            });
        }
        unsupported()
    })
}

/// Port entries of the `EvalTerm` evaluators.
pub mod entries {
    use super::*;
    use lean_types::lean::data::kv_map::DataValue;
    type TS = lean_types::init::prelude::TSyntax;
    type P<T> = Result<Prod<T, Expr>, Exception>;

    fn raw(stx: TS) -> Syntax {
        Syntax::from_obj(stx.into_obj())
    }

    /// `EvalTerm.evalBoolStx`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.evalBoolStx", boxed)]
    pub fn eval_bool_stx(m: &mut TermM<'_>, stx: TS) -> P<lean_types::Boxed<bool>> {
        use lean_types::BoxedApi as _;
        let (v, e) = super::eval_bool_stx(m, &raw(stx))?;
        Ok(Prod::new(lean_types::Boxed::new(v), e))
    }
    /// `EvalTerm.evalNatStx`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.evalNatStx", boxed)]
    pub fn eval_nat_stx(m: &mut TermM<'_>, stx: TS) -> P<Nat> {
        Ok(pair(super::eval_nat_stx(m, &raw(stx))?))
    }
    /// `EvalTerm.evalIntStx`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.evalIntStx", boxed)]
    pub fn eval_int_stx(m: &mut TermM<'_>, stx: TS) -> P<lean_obj::Int> {
        Ok(pair(super::eval_int_stx(m, &raw(stx))?))
    }
    /// `EvalTerm.evalStringStx`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.evalStringStx", boxed)]
    pub fn eval_string_stx(m: &mut TermM<'_>, stx: TS) -> P<LString> {
        Ok(pair(super::eval_string_stx(m, &raw(stx))?))
    }
    /// `EvalTerm.evalOptionStx`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.evalOptionStx", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn eval_option_stx(
        m: &mut TermM<'_>,
        type_expr: Expr,
        ev: Obj,
        stx: TS,
    ) -> P<lean_types::Option<Obj>> {
        let (v, e) = super::eval_option_stx(m, &type_expr, &ev, &raw(stx))?;
        Ok(Prod::new(lean_types::Option::from_obj(v), e))
    }
    /// `EvalTerm.evalListStx`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.evalListStx", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn eval_list_stx(m: &mut TermM<'_>, type_expr: Expr, ev: Obj, stx: TS) -> P<List<Obj>> {
        let (v, e) = super::eval_list_stx(m, &type_expr, &ev, &raw(stx))?;
        Ok(Prod::new(List::from_obj(v), e))
    }
    /// `EvalTerm.evalArrayStx`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.evalArrayStx", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, void), red_arg_boxed)]
    pub fn eval_array_stx(
        m: &mut TermM<'_>,
        type_expr: Expr,
        ev: Obj,
        stx: TS,
    ) -> P<lean_obj::LArray<Obj>> {
        let (v, e) = super::eval_array_stx(m, &type_expr, &ev, &raw(stx))?;
        Ok(Prod::new(lean_obj::LArray::from_obj(v), e))
    }
    /// `EvalTerm.evalProdStx`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.evalProdStx", erased = [0, 1], boxed, red_arg(x2, x3, x4, x5, x6, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, x11 borrowed, x12 borrowed, void), red_arg_boxed)]
    pub fn eval_prod_stx(
        m: &mut TermM<'_>,
        type_expr: Expr,
        type_expr2: Expr,
        ev: Obj,
        ev2: Obj,
        stx: TS,
    ) -> P<Prod<Obj, Obj>> {
        let (v, e) = super::eval_prod_stx(m, &type_expr, &type_expr2, &ev, &ev2, &raw(stx))?;
        Ok(Prod::new(Prod::from_obj(v), e))
    }
    /// `EvalTerm.evalDataValueStx`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.evalDataValueStx", boxed)]
    pub fn eval_data_value_stx(m: &mut TermM<'_>, stx: TS) -> P<DataValue> {
        let (v, e) = super::eval_data_value_stx(m, &raw(stx))?;
        Ok(Prod::new(DataValue::from_obj(v), e))
    }
}

// ---------------------------------------------------------------------------------------------
// `EvalExpr` evaluators (Instances.lean, namespace EvalExpr)

use super::basic::info_enabled;
use super::basic::{throw_unsupported_expr, with_whnf};
use lean_types::lean::expr::ExprView;
use lean_types::lean::message::MessageData;
use lean_types::monad::MetaM;

/// `match_expr e with | c a₁ … aₙ => …`: the arguments when `e` (annotations removed at each
/// application, as `appFnCleanup` does) is `c` applied to `n` arguments.
fn match_app(e: &Expr, c: &[&str], n: usize) -> Option<Vec<Expr>> {
    let mut cur = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let next = match cur.view() {
            ExprView::App { r#fn, arg } => {
                out.push(arg.clone());
                crate::data::vocab::expr2::cleanup_annotations(r#fn.clone())
            }
            _ => return None,
        };
        cur = next;
    }
    if crate::data::vocab::expr::is_const_of(&cur, &name(c)) {
        out.reverse();
        Some(out)
    } else {
        None
    }
}

fn msg_str(t: &str) -> MessageData {
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(t))
}

/// `m!"\nof type `{.ofConstName T}`."`.
fn of_type_msg(t: &[&str]) -> MessageData {
    [
        msg_str("\nof type `"),
        crate::data::vocab::message_format::of_const_name_port(name(t), false),
        msg_str("`."),
    ]
    .into_iter()
    .reduce(MessageData::compose)
    .unwrap()
}

/// `x <|> y` at `MetaM` (`Meta.orElse`).
fn or_else_meta<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> R<T>,
    y: impl FnOnce(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    let s = imports::save_state(m)?;
    lean_obj::except::try_catch(m, x, |m, _| {
        imports::restore(m, &s)?;
        y(m)
    })
}

/// Calls an evaluator closure `Expr → MetaM α`.
fn call_eval(m: &mut MetaM<'_>, ev: &Obj, e: Expr) -> R<Obj> {
    lean_obj::closure::Closure::from_obj(ev.clone())
        .into_call(m, vec![e.into_obj()])
        .map_err(Exception::from_obj)
}

/// `evalBoolExprCore e`.
pub fn eval_bool_expr_core(e: &Expr) -> R<bool> {
    let e = crate::data::vocab::expr2::cleanup_annotations(e.clone());
    if crate::data::vocab::expr::is_const_of(&e, &name(&["Bool", "true"])) {
        return Ok(true);
    }
    if crate::data::vocab::expr::is_const_of(&e, &name(&["Bool", "false"])) {
        return Ok(false);
    }
    throw_unsupported_expr()
}

/// `evalBoolExpr e`.
pub fn eval_bool_expr(m: &mut MetaM<'_>, e: &Expr) -> R<bool> {
    with_whnf(m, e, of_type_msg(&["Bool"]), |_, e| eval_bool_expr_core(&e))
}

/// `evalNatExprCore e`: a numeral (`OfNat` or raw).
pub fn eval_nat_expr_core(e: &Expr) -> R<Nat> {
    let v = crate::data::vocab::expr2::nat_q(e.clone())
        .get()
        .cloned()
        .or_else(|| {
            crate::data::vocab::expr::raw_nat_lit_q(e.clone())
                .get()
                .cloned()
        });
    match v {
        Some(n) => Ok(n),
        None => throw_unsupported_expr(),
    }
}

/// `evalNatExpr e`.
pub fn eval_nat_expr(m: &mut MetaM<'_>, e: &Expr) -> R<Nat> {
    with_whnf(m, e, of_type_msg(&["Nat"]), |_, e| eval_nat_expr_core(&e))
}

/// `evalIntExprCore e`.
pub fn eval_int_expr_core(m: &mut MetaM<'_>, e: &Expr) -> R<lean_obj::Int> {
    or_else_meta(
        m,
        // `e.int?.getM`: `failure` (caught by `<|>`) when not an integer literal
        |_| match crate::data::vocab::expr2::int_q(e.clone()).get() {
            Some(i) => Ok(i.clone()),
            None => throw_unsupported_expr(),
        },
        |m| {
            or_else_meta(
                m,
                |_| eval_nat_expr_core(e).map(|n| lean_obj::Int::of_nat(&n)),
                |m| {
                    if let Some(a) = match_app(e, &["Int", "ofNat"], 1) {
                        let n = eval_nat_expr(m, &a[0])?;
                        return Ok(lean_obj::Int::of_nat(&n));
                    }
                    if let Some(a) = match_app(e, &["Int", "negSucc"], 1) {
                        let n = eval_nat_expr(m, &a[0])?;
                        // `Int.negSucc n = -(n + 1)`
                        let n1 = lean_obj::Int::of_nat(&n).add(&lean_obj::Int::from_i64(1));
                        return Ok(n1.neg());
                    }
                    throw_unsupported_expr()
                },
            )
        },
    )
}

/// `evalIntExpr e`.
pub fn eval_int_expr(m: &mut MetaM<'_>, e: &Expr) -> R<lean_obj::Int> {
    with_whnf(m, e, of_type_msg(&["Int"]), |m, e| {
        eval_int_expr_core(m, &e)
    })
}

/// `evalStringExprCore e`: a string literal.
pub fn eval_string_expr_core(e: &Expr) -> R<LString> {
    use lean_types::lean::expr::LiteralView;
    if let ExprView::Lit { a0 } = e.view() {
        if let LiteralView::StrVal { val } = a0.view() {
            return Ok(val.clone());
        }
    }
    throw_unsupported_expr()
}

/// `evalStringExpr e`.
pub fn eval_string_expr(m: &mut MetaM<'_>, e: &Expr) -> R<LString> {
    with_whnf(m, e, of_type_msg(&["String"]), |_, e| {
        eval_string_expr_core(&e)
    })
}

/// `evalNameExprCore e`: a name built by `Name.mkStr`/`Name.mkNum`/`Name.anonymous`.
pub fn eval_name_expr_core(e: &Expr) -> R<Name> {
    match crate::data::util::recognizers::name_q(e.clone()).get() {
        Some(n) => Ok(n.clone()),
        None => throw_unsupported_expr(),
    }
}

/// `evalNameExpr e`.
pub fn eval_name_expr(m: &mut MetaM<'_>, e: &Expr) -> R<Name> {
    with_whnf(m, e, of_type_msg(&["Lean", "Name"]), |_, e| {
        eval_name_expr_core(&e)
    })
}

/// `evalOptionExprCore ev e`.
pub fn eval_option_expr_core(m: &mut MetaM<'_>, ev: &Obj, e: &Expr) -> R<Obj> {
    if match_app(e, &["Option", "none"], 1).is_some() {
        return Ok(lean_types::Option::<Obj>::none().into_obj());
    }
    if let Some(a) = match_app(e, &["Option", "some"], 2) {
        let v = call_eval(m, ev, a[1].clone())?;
        return Ok(lean_types::Option::some(v).into_obj());
    }
    throw_unsupported_expr()
}

/// `evalOptionExpr ev e`: as an option, else `some` of `ev e`.
pub fn eval_option_expr(m: &mut MetaM<'_>, ev: &Obj, e: &Expr) -> R<Obj> {
    or_else_meta(
        m,
        |m| {
            with_whnf(m, e, of_type_msg(&["Option"]), |m, e| {
                eval_option_expr_core(m, ev, &e)
            })
        },
        |m| {
            let v = call_eval(m, ev, e.clone())?;
            Ok(lean_types::Option::some(v).into_obj())
        },
    )
}

/// `evalListExpr ev e didWHNF`.
pub fn eval_list_expr(m: &mut MetaM<'_>, ev: &Obj, e: &Expr, did_whnf: bool) -> R<Vec<Obj>> {
    let mut out = Vec::new();
    let mut e = e.clone();
    let mut did_whnf = did_whnf;
    loop {
        if match_app(&e, &["List", "nil"], 1).is_some() {
            return Ok(out);
        }
        if let Some(a) = match_app(&e, &["List", "cons"], 3) {
            out.push(call_eval(m, ev, a[1].clone())?);
            e = a[2].clone();
            did_whnf = false;
            continue;
        }
        if did_whnf {
            let msg = [
                msg_str("Could not evaluate the expression"),
                crate::data::vocab::message_format::indent_expr_port(e.clone()),
                of_type_msg(&["List"]),
            ]
            .into_iter()
            .reduce(MessageData::compose)
            .unwrap();
            return crate::core::rt::monad_env::throw_error(m, msg);
        }
        e = crate::meta::whnf::exports::whnf_imp(m, e)?;
        did_whnf = true;
    }
}

/// `evalArrayExpr ev e`.
pub fn eval_array_expr(m: &mut MetaM<'_>, ev: &Obj, e: &Expr) -> R<Vec<Obj>> {
    with_whnf(m, e, of_type_msg(&["Array"]), |m, e| {
        if let Some(a) = match_app(&e, &["List", "toArray"], 2) {
            return eval_list_expr(m, ev, &a[1], false);
        }
        if let Some(a) = match_app(&e, &["Array", "mk"], 2) {
            return eval_list_expr(m, ev, &a[1], false);
        }
        throw_unsupported_expr()
    })
}

/// `evalDataValueExprCore e`.
pub fn eval_data_value_expr_core(m: &mut MetaM<'_>, e: &Expr) -> R<Obj> {
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi as _};
    let dv = |d: DataValue| d.into_obj();
    if let Some(a) = match_app(e, &["Lean", "DataValue", "ofBool"], 1) {
        return eval_bool_expr(m, &a[0]).map(|v| dv(DataValue::of_bool(v)));
    }
    if let Some(a) = match_app(e, &["Lean", "DataValue", "ofNat"], 1) {
        return eval_nat_expr(m, &a[0]).map(|v| dv(DataValue::of_nat(v)));
    }
    if let Some(a) = match_app(e, &["Lean", "DataValue", "ofInt"], 1) {
        return eval_int_expr(m, &a[0]).map(|v| dv(DataValue::of_int(v)));
    }
    if let Some(a) = match_app(e, &["Lean", "DataValue", "ofString"], 1) {
        return eval_string_expr(m, &a[0]).map(|v| dv(DataValue::of_string(v)));
    }
    if let Some(a) = match_app(e, &["Lean", "DataValue", "ofName"], 1) {
        return eval_name_expr(m, &a[0]).map(|v| dv(DataValue::of_name(v)));
    }
    or_else_meta(
        m,
        |_| eval_bool_expr_core(e).map(|v| dv(DataValue::of_bool(v))),
        |m| {
            or_else_meta(
                m,
                |_| eval_nat_expr_core(e).map(|v| dv(DataValue::of_nat(v))),
                |m| {
                    or_else_meta(
                        m,
                        |m| eval_int_expr_core(m, e).map(|v| dv(DataValue::of_int(v))),
                        |m| {
                            or_else_meta(
                                m,
                                |_| eval_string_expr_core(e).map(|v| dv(DataValue::of_string(v))),
                                |m| {
                                    or_else_meta(
                                        m,
                                        |_| {
                                            eval_name_expr_core(e)
                                                .map(|v| dv(DataValue::of_name(v)))
                                        },
                                        |_| throw_unsupported_expr(),
                                    )
                                },
                            )
                        },
                    )
                },
            )
        },
    )
}

/// `evalDataValueExpr e`.
pub fn eval_data_value_expr(m: &mut MetaM<'_>, e: &Expr) -> R<Obj> {
    with_whnf(m, e, of_type_msg(&["Lean", "DataValue"]), |m, e| {
        eval_data_value_expr_core(m, &e)
    })
}

/// Port entries of the `EvalExpr` evaluators.
pub mod expr_entries {
    use super::*;
    use lean_types::lean::data::kv_map::DataValue;

    /// `EvalExpr.evalBoolExprCore` (`e` borrowed from v4.37, spec 036 FR4).
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalExpr.evalBoolExprCore",
        boxed,
        types(x0 = "lean_types::lean::expr::Expr")
    )]
    pub fn eval_bool_expr_core(_m: &mut MetaM<'_>, e: impl std::borrow::Borrow<Expr>) -> R<bool> {
        super::eval_bool_expr_core(e.borrow())
    }
    /// `EvalExpr.evalBoolExpr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalBoolExpr", boxed)]
    pub fn eval_bool_expr(m: &mut MetaM<'_>, e: Expr) -> R<bool> {
        super::eval_bool_expr(m, &e)
    }
    /// `EvalExpr.evalNatExprCore`.
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalExpr.evalNatExprCore",
        boxed,
        red_arg(x0, void),
        red_arg_boxed
    )]
    pub fn eval_nat_expr_core(_m: &mut MetaM<'_>, e: Expr) -> R<Nat> {
        super::eval_nat_expr_core(&e)
    }
    /// `EvalExpr.evalNatExpr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalNatExpr", boxed)]
    pub fn eval_nat_expr(m: &mut MetaM<'_>, e: Expr) -> R<Nat> {
        super::eval_nat_expr(m, &e)
    }
    /// `EvalExpr.evalIntExprCore`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalIntExprCore", boxed)]
    pub fn eval_int_expr_core(m: &mut MetaM<'_>, e: Expr) -> R<lean_obj::Int> {
        super::eval_int_expr_core(m, &e)
    }
    /// `EvalExpr.evalIntExpr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalIntExpr", boxed)]
    pub fn eval_int_expr(m: &mut MetaM<'_>, e: Expr) -> R<lean_obj::Int> {
        super::eval_int_expr(m, &e)
    }
    /// `EvalExpr.evalStringExprCore`.
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalExpr.evalStringExprCore",
        boxed,
        red_arg(x0, void),
        red_arg_boxed
    )]
    pub fn eval_string_expr_core(_m: &mut MetaM<'_>, e: Expr) -> R<LString> {
        super::eval_string_expr_core(&e)
    }
    /// `EvalExpr.evalStringExpr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalStringExpr", boxed)]
    pub fn eval_string_expr(m: &mut MetaM<'_>, e: Expr) -> R<LString> {
        super::eval_string_expr(m, &e)
    }
    /// `EvalExpr.evalNameExprCore`.
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalExpr.evalNameExprCore",
        boxed,
        red_arg(x0, void),
        red_arg_boxed
    )]
    pub fn eval_name_expr_core(_m: &mut MetaM<'_>, e: Expr) -> R<Name> {
        super::eval_name_expr_core(&e)
    }
    /// `EvalExpr.evalNameExpr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalNameExpr", boxed)]
    pub fn eval_name_expr(m: &mut MetaM<'_>, e: Expr) -> R<Name> {
        super::eval_name_expr(m, &e)
    }
    /// `EvalExpr.evalOptionExprCore` (`e` borrowed from v4.37, spec 036 FR4).
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalOptionExprCore", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed, types(x2 = "lean_types::lean::expr::Expr"))]
    pub fn eval_option_expr_core(
        m: &mut MetaM<'_>,
        ev: Obj,
        e: impl std::borrow::Borrow<Expr>,
    ) -> R<lean_types::Option<Obj>> {
        super::eval_option_expr_core(m, &ev, e.borrow()).map(lean_types::Option::from_obj)
    }
    /// `EvalExpr.evalOptionExpr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalOptionExpr", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn eval_option_expr(m: &mut MetaM<'_>, ev: Obj, e: Expr) -> R<lean_types::Option<Obj>> {
        super::eval_option_expr(m, &ev, &e).map(lean_types::Option::from_obj)
    }
    /// `EvalExpr.evalListExpr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalListExpr", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed)]
    pub fn eval_list_expr(m: &mut MetaM<'_>, ev: Obj, e: Expr, did_whnf: bool) -> R<List<Obj>> {
        super::eval_list_expr(m, &ev, &e, did_whnf).map(List::from_vec)
    }
    /// `EvalExpr.evalArrayExpr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalArrayExpr", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn eval_array_expr(m: &mut MetaM<'_>, ev: Obj, e: Expr) -> R<lean_obj::LArray<Obj>> {
        super::eval_array_expr(m, &ev, &e).map(lean_obj::LArray::from_vec)
    }
    /// `EvalExpr.evalDataValueExprCore`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalDataValueExprCore", boxed)]
    pub fn eval_data_value_expr_core(m: &mut MetaM<'_>, e: Expr) -> R<DataValue> {
        super::eval_data_value_expr_core(m, &e).map(DataValue::from_obj)
    }
    /// `EvalExpr.evalDataValueExpr`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.evalDataValueExpr", boxed)]
    pub fn eval_data_value_expr(m: &mut MetaM<'_>, e: Expr) -> R<DataValue> {
        super::eval_data_value_expr(m, &e).map(DataValue::from_obj)
    }
}

lean_obj::import! {
    pap fn eval_option_expr_pap(alpha: Obj, eval_expr: Obj) -> lean_obj::closure::Closure =
        "l_Lean_Elab_ConfigEval_EvalExpr_evalOptionExpr___boxed" / 8;
}

/// `f <$> inst.expectedType?` for `f := Expr.app (Expr.const c [0])`.
fn container_expected_type(
    inst: &lean_types::lean::elab::config_eval::types::EvalExpr<Obj>,
    c: &str,
) -> lean_types::Option<Expr> {
    use lean_types::lean::elab::config_eval::types::EvalExprApi as _;
    match inst.expected_type_q().get() {
        Some(t) => {
            let k = crate::data::vocab::expr::mk_const(
                Name::str(Name::anonymous(), LString::new(c)),
                List::from_vec(vec![
                    crate::lean_globals::lean::level::LEVEL_ZERO.get().clone(),
                ]),
            );
            lean_types::Option::some(crate::data::vocab::expr::mk_app(k, t.clone()))
        }
        None => lean_types::Option::none(),
    }
}

/// `instance [EvalExpr α] : EvalExpr (Option α)` (src/Lean/Elab/ConfigEval/Instances.lean):
/// `evalOptionExpr evalExpr` (a native closure of the compiled evaluator) and `Option`'s
/// expected type.
#[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.instOption", erased = [0], red_arg(x1))]
pub fn inst_option(
    inst: lean_types::lean::elab::config_eval::types::EvalExpr<Obj>,
) -> lean_types::lean::elab::config_eval::types::EvalExpr<Obj> {
    use lean_types::lean::elab::config_eval::types::{EvalExpr, EvalExprApi as _};
    let eval = eval_option_expr_pap(Obj::boxed(0), inst.eval_expr().clone());
    EvalExpr::<Obj>::mk(eval.into_obj(), container_expected_type(&inst, "Option"))
}

/// `instance [EvalExpr α] : EvalExpr (List α)`: `evalListExpr evalExpr` (its lambda supplying
/// `didWHNF := false`) and `List`'s expected type.
#[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.instList", erased = [0], red_arg(x1))]
pub fn inst_list(
    inst: lean_types::lean::elab::config_eval::types::EvalExpr<Obj>,
) -> lean_types::lean::elab::config_eval::types::EvalExpr<Obj> {
    use lean_types::lean::elab::config_eval::types::{EvalExpr, EvalExprApi as _};
    // `fun e => evalListExpr evalExpr e` (`didWHNF := false`), `instList`'s lambda.
    let caps = vec![inst.eval_expr().clone()];
    let eval = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::MetaFamily>(
        caps,
        1,
        |m, caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            eval_list_expr(m, &caps[0], &e, false)
                .map(|v| List::from_vec(v).into_obj())
                .map_err(Exception::into_obj)
        },
    );
    EvalExpr::<Obj>::mk(eval.into_obj(), container_expected_type(&inst, "List"))
}

// ---------------------------------------------------------------------------------------------
// The remaining instances of Instances.lean as values (tactic-meta track, module handed over by
// runtime): their evaluators the Rust ones above, in closures that capture at most the
// element instances' Lean values.

mod inst_values {
    use super::*;
    use lean_obj::closure::Closure;
    use lean_types::lean::elab::config_eval::types::{EvalExpr, EvalTerm};
    use lean_types::monad::{MetaFamily, TermFamily};

    fn cnst(c: &str) -> Expr {
        crate::data::vocab::expr::mk_const(
            Name::str(Name::anonymous(), LString::new(c)),
            List::nil(),
        )
    }

    fn dotted(parts: &[&str]) -> Name {
        parts
            .iter()
            .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
    }

    /// `Expr.app (Expr.const c [0]) t`.
    fn app0(c: &str, t: Expr) -> Expr {
        let k = crate::data::vocab::expr::mk_const(
            Name::str(Name::anonymous(), LString::new(c)),
            List::from_vec(vec![
                crate::lean_globals::lean::level::LEVEL_ZERO.get().clone(),
            ]),
        );
        crate::data::vocab::expr::mk_app(k, t)
    }

    fn term_inst(f: fn(&mut TermM<'_>, &Syntax) -> R<(Obj, Expr)>, ty: Expr) -> EvalTerm<Obj> {
        let c = Closure::from_monadic_fn::<TermFamily>(1, move |m, mut args| {
            let stx = Syntax::from_obj(args.pop().expect("one argument"));
            f(m, &stx)
                .map(|(v, e)| lean_types::Prod::new(v, e).into_obj())
                .map_err(Exception::into_obj)
        });
        EvalTerm::<Obj>::mk(c.into_obj(), ty)
    }

    fn expr_inst(
        f: fn(&mut MetaM<'_>, &Expr) -> R<Obj>,
        expected: lean_types::Option<Expr>,
    ) -> EvalExpr<Obj> {
        let c = Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            f(m, &e).map_err(Exception::into_obj)
        });
        EvalExpr::<Obj>::mk(c.into_obj(), expected)
    }

    /// `instance : EvalTerm Bool`.
    pub fn term_bool() -> EvalTerm<Obj> {
        term_inst(
            |m, s| eval_bool_stx(m, s).map(|(b, e)| (lean_types::Boxed::new(b).into_obj(), e)),
            cnst("Bool"),
        )
    }
    /// `instance : EvalTerm Nat`.
    pub fn term_nat() -> EvalTerm<Obj> {
        term_inst(
            |m, s| eval_nat_stx(m, s).map(|(n, e)| (n.into_obj(), e)),
            cnst("Nat"),
        )
    }
    /// `instance : EvalTerm Int`.
    pub fn term_int() -> EvalTerm<Obj> {
        term_inst(
            |m, s| eval_int_stx(m, s).map(|(n, e)| (n.into_obj(), e)),
            cnst("Int"),
        )
    }
    /// `instance : EvalTerm String`.
    pub fn term_string() -> EvalTerm<Obj> {
        term_inst(
            |m, s| eval_string_stx(m, s).map(|(v, e)| (v.into_obj(), e)),
            cnst("String"),
        )
    }
    /// `instance : EvalTerm Name`.
    pub fn term_name() -> EvalTerm<Obj> {
        term_inst(
            |m, s| name_stx(m, s).map(|(n, e)| (n.into_obj(), e)),
            crate::data::vocab::expr::mk_const(dotted(&["Lean", "Name"]), List::nil()),
        )
    }
    /// `instance : EvalTerm DataValue`.
    pub fn term_data_value() -> EvalTerm<Obj> {
        term_inst(
            eval_data_value_stx,
            crate::data::vocab::expr::mk_const(dotted(&["Lean", "DataValue"]), List::nil()),
        )
    }

    /// `instance [EvalTerm α] : EvalTerm (Option α)` (and `List`, `Array`): the element
    /// instance\'s evaluator and type as the closure\'s captures.
    fn term_container(
        inst: EvalTerm<Obj>,
        c: &str,
        f: fn(&mut TermM<'_>, &Expr, &Obj, &Syntax) -> R<(Obj, Expr)>,
    ) -> EvalTerm<Obj> {
        let ty = inst.type_expr().clone();
        let caps = vec![ty.clone().into_obj(), inst.eval_term().clone()];
        let ev = Closure::from_monadic_fn_with::<TermFamily>(caps, 1, move |m, caps, mut args| {
            let stx = Syntax::from_obj(args.pop().expect("one argument"));
            f(m, Expr::cast_ref(&caps[0]), &caps[1], &stx)
                .map(|(v, e)| lean_types::Prod::new(v, e).into_obj())
                .map_err(Exception::into_obj)
        });
        EvalTerm::<Obj>::mk(ev.into_obj(), app0(c, ty))
    }
    /// `instance [EvalTerm α] : EvalTerm (Option α)`.
    pub fn term_option(inst: EvalTerm<Obj>) -> EvalTerm<Obj> {
        term_container(inst, "Option", eval_option_stx)
    }
    /// `instance [EvalTerm α] : EvalTerm (List α)`.
    pub fn term_list(inst: EvalTerm<Obj>) -> EvalTerm<Obj> {
        term_container(inst, "List", eval_list_stx)
    }
    /// `instance [EvalTerm α] : EvalTerm (Array α)`.
    pub fn term_array(inst: EvalTerm<Obj>) -> EvalTerm<Obj> {
        term_container(inst, "Array", eval_array_stx)
    }
    /// `instance [EvalTerm α] [EvalTerm α'] : EvalTerm (α × α')`.
    pub fn term_prod(a: EvalTerm<Obj>, b: EvalTerm<Obj>) -> EvalTerm<Obj> {
        let (ta, tb) = (a.type_expr().clone(), b.type_expr().clone());
        let caps = vec![
            ta.clone().into_obj(),
            tb.clone().into_obj(),
            a.eval_term().clone(),
            b.eval_term().clone(),
        ];
        let ev = Closure::from_monadic_fn_with::<TermFamily>(caps, 1, |m, caps, mut args| {
            let stx = Syntax::from_obj(args.pop().expect("one argument"));
            eval_prod_stx(
                m,
                Expr::cast_ref(&caps[0]),
                Expr::cast_ref(&caps[1]),
                &caps[2],
                &caps[3],
                &stx,
            )
            .map(|(v, e)| lean_types::Prod::new(v, e).into_obj())
            .map_err(Exception::into_obj)
        });
        let k = crate::data::vocab::expr::mk_const(
            Name::str(Name::anonymous(), LString::new("Prod")),
            List::from_vec(vec![
                crate::lean_globals::lean::level::LEVEL_ZERO.get().clone(),
                crate::lean_globals::lean::level::LEVEL_ZERO.get().clone(),
            ]),
        );
        let ty = crate::data::vocab::expr::mk_app(crate::data::vocab::expr::mk_app(k, ta), tb);
        EvalTerm::<Obj>::mk(ev.into_obj(), ty)
    }

    /// `instance : EvalExpr Bool`.
    pub fn expr_bool() -> EvalExpr<Obj> {
        expr_inst(
            |m, e| eval_bool_expr(m, e).map(|b| lean_types::Boxed::new(b).into_obj()),
            lean_types::Option::some(cnst("Bool")),
        )
    }
    /// `instance : EvalExpr Nat`.
    pub fn expr_nat() -> EvalExpr<Obj> {
        expr_inst(
            |m, e| eval_nat_expr(m, e).map(|n| n.into_obj()),
            lean_types::Option::some(cnst("Nat")),
        )
    }
    /// `instance : EvalExpr Int`.
    pub fn expr_int() -> EvalExpr<Obj> {
        expr_inst(
            |m, e| eval_int_expr(m, e).map(|n| n.into_obj()),
            lean_types::Option::some(cnst("Int")),
        )
    }
    /// `instance : EvalExpr String`.
    pub fn expr_string() -> EvalExpr<Obj> {
        expr_inst(
            |m, e| eval_string_expr(m, e).map(|s| s.into_obj()),
            lean_types::Option::some(cnst("String")),
        )
    }
    /// `instance : EvalExpr Name`.
    pub fn expr_name() -> EvalExpr<Obj> {
        expr_inst(
            |m, e| eval_name_expr(m, e).map(|n| n.into_obj()),
            lean_types::Option::some(crate::data::vocab::expr::mk_const(
                dotted(&["Lean", "Name"]),
                List::nil(),
            )),
        )
    }
    /// `instance : EvalExpr DataValue` (no expected type: numerals would fail to elaborate).
    pub fn expr_data_value() -> EvalExpr<Obj> {
        expr_inst(eval_data_value_expr, lean_types::Option::none())
    }
    /// `instance [EvalExpr α] : EvalExpr (Array α)`.
    pub fn expr_array(inst: EvalExpr<Obj>) -> EvalExpr<Obj> {
        let caps = vec![inst.eval_expr().clone()];
        let ev = Closure::from_monadic_fn_with::<MetaFamily>(caps, 1, |m, caps, mut args| {
            let e = Expr::from_obj(args.pop().expect("one argument"));
            eval_array_expr(m, &caps[0], &e)
                .map(|v| lean_obj::LArray::from_vec(v).into_obj())
                .map_err(Exception::into_obj)
        });
        EvalExpr::<Obj>::mk(
            ev.into_obj(),
            super::container_expected_type(&inst, "Array"),
        )
    }
}

/// Entries for the generated exports (`ports.txt`) of the instances above.
pub mod inst_entries {
    use super::inst_values as v;
    use super::*;
    use lean_types::lean::elab::config_eval::types::{EvalExpr, EvalTerm};

    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalTerm.instBool",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn term_bool() -> EvalTerm<Obj> {
        v::term_bool()
    }
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalTerm.instNat",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn term_nat() -> EvalTerm<Obj> {
        v::term_nat()
    }
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalTerm.instInt",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn term_int() -> EvalTerm<Obj> {
        v::term_int()
    }
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalTerm.instString",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn term_string() -> EvalTerm<Obj> {
        v::term_string()
    }
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalTerm.instName",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn term_name() -> EvalTerm<Obj> {
        v::term_name()
    }
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalTerm.instDataValue",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn term_data_value() -> EvalTerm<Obj> {
        v::term_data_value()
    }
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.instOption", erased = [0], red_arg(x1))]
    pub fn term_option(inst: EvalTerm<Obj>) -> EvalTerm<Obj> {
        v::term_option(inst)
    }
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.instList", erased = [0], red_arg(x1))]
    pub fn term_list(inst: EvalTerm<Obj>) -> EvalTerm<Obj> {
        v::term_list(inst)
    }
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.instArray", erased = [0], red_arg(x1))]
    pub fn term_array(inst: EvalTerm<Obj>) -> EvalTerm<Obj> {
        v::term_array(inst)
    }
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.instProd", erased = [0, 1], red_arg(x2, x3))]
    pub fn term_prod(a: EvalTerm<Obj>, b: EvalTerm<Obj>) -> EvalTerm<Obj> {
        v::term_prod(a, b)
    }
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalExpr.instBool",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn expr_bool() -> EvalExpr<Obj> {
        v::expr_bool()
    }
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalExpr.instNat",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn expr_nat() -> EvalExpr<Obj> {
        v::expr_nat()
    }
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalExpr.instInt",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn expr_int() -> EvalExpr<Obj> {
        v::expr_int()
    }
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalExpr.instString",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn expr_string() -> EvalExpr<Obj> {
        v::expr_string()
    }
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalExpr.instName",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn expr_name() -> EvalExpr<Obj> {
        v::expr_name()
    }
    #[lean_obj::lean_export(
        "Lean.Elab.ConfigEval.EvalExpr.instDataValue",
        module = "Lean.Elab.ConfigEval.Instances"
    )]
    pub fn expr_data_value() -> EvalExpr<Obj> {
        v::expr_data_value()
    }
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalExpr.instArray", erased = [0], red_arg(x1))]
    pub fn expr_array(inst: EvalExpr<Obj>) -> EvalExpr<Obj> {
        v::expr_array(inst)
    }
    /// `EvalTerm.evalNameStx stx`.
    #[lean_obj::lean_export("Lean.Elab.ConfigEval.EvalTerm.evalNameStx", boxed)]
    pub fn eval_name_stx(
        m: &mut TermM<'_>,
        stx: lean_types::init::prelude::TSyntax,
    ) -> R<lean_types::Prod<Name, Expr>> {
        name_stx(m, &Syntax::from_obj(stx.into_obj())).map(|(n, e)| lean_types::Prod::new(n, e))
    }
}
