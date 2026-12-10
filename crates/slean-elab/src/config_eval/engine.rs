//! The code `def_eval_config_item` and the `declare_*_config_elab` commands generate
//! (Lean v4.36.0's `src/Lean/Elab/ConfigEval/DeriveEvalConfigItem.lean` and `Builtins.lean`,
//! Copyright Lean FRO, LLC, Apache 2.0), as one data-driven implementation (spec 002 FR20).
//!
//! `defEvalConfigItem` builds, at elaboration time, a trie of handlers from the configuration
//! structure's fields (`mkTrie`, `visitStruct`) and compiles it into a matcher over the item's key
//! (`assemble`). Here the same trie is built from the environment at the configuration's first
//! use, and the matcher's semantics run over it per item. The handlers it synthesizes are those of
//! the macro: `Bool` fields through `evalBoolItem`, other fields through the `EvalTerm`/`EvalExpr`
//! instances of `Instances.lean` and the instances `ensureEvalTerm`/`ensureEvalExpr` derive for
//! inductive types, and the whole-structure `config` key when the structure has an `EvalExpr`
//! instance. A `where` clause's `omit` keys are a list and its `option key := …` handlers Rust
//! closures ported with the configuration ([`View`]). A field type with an instance this does not
//! know (one written by hand outside `Instances.lean`) leaves the structure uncovered (`None`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameApi, NameView, Syntax};
use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi as _};
use lean_types::lean::elab::config_eval::types::{ConfigItem, ConfigItemApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _, ExprView};
use lean_types::monad::{CoreM, MetaFamily, MetaM, TermFamily, TermM};
use lean_types::prelude::*;
use lean_types::{List, Prod};

type R<T> = Result<T, Exception>;

fn name_str(n: &Name) -> String {
    lean_calls::init::data::to_string::name::to_string(n.clone(), false)
        .as_str()
        .to_string()
}

fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, s| Name::str(n, LString::new(s)))
}

fn cnst(n: &[&str]) -> Expr {
    Expr::r#const(name(n), List::nil())
}

fn env_of_core(c: &CoreM<'_>) -> lean_types::lean::environment::LeanEnvironment {
    use slean_core::rt::core_m::CoreOps as _;
    c.env()
}

fn find(
    env: &lean_types::lean::environment::LeanEnvironment,
    n: &Name,
) -> Option<lean_types::lean::declaration::ConstantInfo> {
    lean_calls::lean::environment::environment_find_q_(env.clone(), n.clone(), false)
        .get()
        .cloned()
}

// ---------------------------------------------------------------------------------------------
// Field-type evaluation: the instances the generated handlers use.

/// A field type's `EvalTerm`/`EvalExpr` instances, as the generated code resolves them.
#[derive(Clone, Debug)]
enum Ev {
    Bool,
    Nat,
    Int,
    Str,
    Name,
    DataValue,
    Option(Box<Ev>),
    List(Box<Ev>),
    Array(Box<Ev>),
    /// `α × β`: an `EvalTerm` instance only (`Instances.lean` defines no `EvalExpr`).
    Prod(Box<Ev>, Box<Ev>),
    /// An inductive type with the instances `ensureEvalTerm`/`ensureEvalExpr` derive.
    Ind(Rc<IndDesc>),
}

/// An inductive type's derived evaluators: its usable constructors and their fields.
#[derive(Debug)]
struct IndDesc {
    name: Name,
    ctors: Vec<CtorDesc>,
}

#[derive(Debug)]
struct CtorDesc {
    name: Name,
    /// The last component of the constructor's name (what `withSimpleEvalStx` matches).
    short: String,
    /// Per field: `None` for a field of the inductive type itself (simple recursion).
    fields: Vec<Option<Ev>>,
}

/// Which classes a type has instances of, and how to evaluate it.
struct Resolver<'e> {
    env: &'e lean_types::lean::environment::LeanEnvironment,
    /// Inductive types being derived (to stop on unsupported recursion) and done.
    inds: HashMap<String, Option<Rc<IndDesc>>>,
}

impl<'e> Resolver<'e> {
    fn new(env: &'e lean_types::lean::environment::LeanEnvironment) -> Self {
        Resolver {
            env,
            inds: HashMap::new(),
        }
    }

    /// The evaluator of `ty` (after reducible unfolding), when it has one.
    fn resolve(&mut self, ty: &Expr) -> Option<Ev> {
        let ty = whnf_reducible(self.env, ty);
        let (f, args) = app_spine(&ty);
        let ExprView::Const { decl_name, .. } = f.view() else {
            return None;
        };
        let s = lean_calls::init::data::to_string::name::to_string(decl_name.clone(), false);
        let s = s.as_str();
        match (s, args.len()) {
            ("Bool", 0) => Some(Ev::Bool),
            ("Nat", 0) => Some(Ev::Nat),
            ("Int", 0) => Some(Ev::Int),
            ("String", 0) => Some(Ev::Str),
            ("Lean.Name", 0) => Some(Ev::Name),
            ("Lean.DataValue", 0) => Some(Ev::DataValue),
            ("Option", 1) => Some(Ev::Option(Box::new(self.resolve(&args[0])?))),
            ("List", 1) => Some(Ev::List(Box::new(self.resolve(&args[0])?))),
            ("Array", 1) => Some(Ev::Array(Box::new(self.resolve(&args[0])?))),
            ("Prod", 2) => Some(Ev::Prod(
                Box::new(self.resolve(&args[0])?),
                Box::new(self.resolve(&args[1])?),
            )),
            (_, 0) => self.inductive(decl_name).map(Ev::Ind),
            _ => None,
        }
    }

    /// `ensureEvalTerm`/`ensureEvalExpr`'s derivation for `n`: an inductive type without universe
    /// parameters, parameters or indices, not nested or reflexive, whose usable constructors have
    /// explicit, non-dependent fields of types with instances (or of the type itself).
    fn inductive(&mut self, n: &Name) -> Option<Rc<IndDesc>> {
        let key = name_str(n);
        if let Some(d) = self.inds.get(&key) {
            return d.clone();
        }
        // Mark it in progress: a field of this type is simple recursion, handled by `None`.
        self.inds.insert(key.clone(), None);
        let d = self.derive(n).map(Rc::new);
        self.inds.insert(key, d.clone());
        d
    }

    fn derive(&mut self, n: &Name) -> Option<IndDesc> {
        let info = find(self.env, n)?;
        let ConstantInfoView::InductInfo { val } = info.view() else {
            return None;
        };
        use lean_types::lean::declaration::ConstantValApi as _;
        let ok = val.to_constant_val().level_params().iter().next().is_none()
            && val.num_params().to_small() == Some(0)
            && val.num_indices().to_small() == Some(0)
            && val.num_nested().to_small() == Some(0)
            && !val.is_reflexive();
        if !ok {
            return None;
        }
        let mut ctors = Vec::new();
        for c in val.ctors().iter() {
            if !use_ctor(n, c) {
                continue;
            }
            let NameView::Str { str, .. } = c.view() else {
                return None;
            };
            let cinfo = find(self.env, c)?;
            let mut ty = lean_calls::lean::declaration::r_type(&cinfo);
            let mut fields = Vec::new();
            loop {
                match ty.view() {
                    ExprView::ForallE {
                        binder_type,
                        body,
                        binder_info,
                        ..
                    } => {
                        if !matches!(binder_info, lean_types::lean::expr::BinderInfo::Default) {
                            return None;
                        }
                        // A dependent field (its type mentions an earlier one) is unsupported.
                        if lean_types::expr_data::ExprDataApi::loose_bvar_range(binder_type) > 0 {
                            return None;
                        }
                        let ft = binder_type.clone();
                        let is_self = matches!(ft.view(), ExprView::Const { decl_name, .. } if decl_name == n);
                        fields.push(if is_self {
                            None
                        } else {
                            Some(self.resolve(&ft)?)
                        });
                        ty = body.clone();
                    }
                    _ => break,
                }
            }
            ctors.push(CtorDesc {
                name: c.clone(),
                short: str.as_str().to_string(),
                fields,
            });
        }
        Some(IndDesc {
            name: n.clone(),
            ctors,
        })
    }
}

/// `useCtor ival ctorName`: a string-named, public constructor directly in the type's namespace,
/// without macro scopes.
fn use_ctor(ind: &Name, c: &Name) -> bool {
    matches!(c.view(), NameView::Str { pre, .. } if pre == ind)
        && !lean_calls::init::prelude::has_macro_scopes(c)
        && !lean_calls::lean::private_name::is_private_name(c)
}

/// `e.getAppFn` and `e.getAppArgs`.
fn app_spine(e: &Expr) -> (Expr, Vec<Expr>) {
    let mut args = Vec::new();
    let mut f = e.clone();
    while let ExprView::App { r#fn, arg } = f.view() {
        args.push(arg.clone());
        let g = r#fn.clone();
        f = g;
    }
    args.reverse();
    (f, args)
}

/// `whnfR ty` for the shapes configuration field types take: a constant (or an application of
/// one) unfolded while it is a reducible definition.
fn whnf_reducible(env: &lean_types::lean::environment::LeanEnvironment, ty: &Expr) -> Expr {
    let mut ty = ty.clone();
    for _ in 0..64 {
        let (f, args) = app_spine(&ty);
        let ExprView::Const { decl_name, us } = f.view() else {
            return ty;
        };
        let reducible = lean_calls::lean::reducibility_attrs::get_reducibility_status_core(
            env.clone(),
            decl_name.clone(),
        ) == 0;
        if !reducible {
            return ty;
        }
        let Some(info) = find(env, decl_name) else {
            return ty;
        };
        let ConstantInfoView::DefnInfo { val } = info.view() else {
            return ty;
        };
        use lean_types::lean::declaration::{ConstantValApi as _, DefinitionValApi as _};
        let body = lean_calls::lean::util::instantiate_level_params::instantiate_level_params(
            val.value(),
            val.to_constant_val().level_params().clone(),
            us.clone(),
        );
        let body = lean_calls::lean::expr::beta(body, lean_obj::LArray::from_vec(args));
        ty = body;
    }
    ty
}

// ---------------------------------------------------------------------------------------------
// Instance objects (`EvalTerm α`, `EvalExpr α`) for an evaluator.

fn type_expr(ev: &Ev) -> Expr {
    let app = |c: &str, a: Expr| {
        Expr::app(
            Expr::r#const(
                name(&[c]),
                List::from_vec(vec![lean_types::lean::level::Level::zero()]),
            ),
            a,
        )
    };
    match ev {
        Ev::Bool => cnst(&["Bool"]),
        Ev::Nat => cnst(&["Nat"]),
        Ev::Int => cnst(&["Int"]),
        Ev::Str => cnst(&["String"]),
        Ev::Name => cnst(&["Lean", "Name"]),
        Ev::DataValue => cnst(&["Lean", "DataValue"]),
        Ev::Option(a) => app("Option", type_expr(a)),
        Ev::List(a) => app("List", type_expr(a)),
        Ev::Array(a) => app("Array", type_expr(a)),
        Ev::Prod(a, b) => Expr::app(
            Expr::app(
                Expr::r#const(
                    name(&["Prod"]),
                    List::from_vec(vec![
                        lean_types::lean::level::Level::zero(),
                        lean_types::lean::level::Level::zero(),
                    ]),
                ),
                type_expr(a),
            ),
            type_expr(b),
        ),
        Ev::Ind(d) => Expr::r#const(d.name.clone(), List::nil()),
    }
}

/// `EvalExpr.expectedType? α`.
fn expected_type(ev: &Ev) -> Option<Expr> {
    let app = |c: &str, a: Expr| {
        Expr::app(
            Expr::r#const(
                name(&[c]),
                List::from_vec(vec![lean_types::lean::level::Level::zero()]),
            ),
            a,
        )
    };
    match ev {
        Ev::DataValue => None,
        Ev::Option(a) => expected_type(a).map(|t| app("Option", t)),
        Ev::List(a) => expected_type(a).map(|t| app("List", t)),
        Ev::Array(a) => expected_type(a).map(|t| app("Array", t)),
        Ev::Prod(..) => None,
        other => Some(type_expr(other)),
    }
}

fn has_eval_expr(ev: &Ev) -> bool {
    match ev {
        Ev::Prod(..) => false,
        Ev::Option(a) | Ev::List(a) | Ev::Array(a) => has_eval_expr(a),
        Ev::Ind(d) => d.ctors.iter().all(|c| {
            c.fields
                .iter()
                .all(|f| f.as_ref().is_none_or(has_eval_expr))
        }),
        _ => true,
    }
}

/// `EvalTerm.evalTerm` for `ev`: the syntax's value and its expression.
fn eval_term(m: &mut TermM<'_>, ev: &Ev, stx: &Syntax) -> R<(Obj, Expr)> {
    use super::instances as i;
    match ev {
        Ev::Bool => {
            i::eval_bool_stx(m, stx).map(|(b, e)| (lean_types::Boxed::new(b).into_obj(), e))
        }
        Ev::Nat => i::eval_nat_stx(m, stx).map(|(n, e)| (n.into_obj(), e)),
        Ev::Int => i::eval_int_stx(m, stx).map(|(n, e)| (n.into_obj(), e)),
        Ev::Str => i::eval_string_stx(m, stx).map(|(s, e)| (s.into_obj(), e)),
        Ev::Name => i::name_stx(m, stx).map(|(n, e)| (n.into_obj(), e)),
        Ev::DataValue => i::eval_data_value_stx(m, stx),
        Ev::Option(a) => i::eval_option_stx(m, &type_expr(a), &term_closure((**a).clone()), stx),
        Ev::List(a) => i::eval_list_stx(m, &type_expr(a), &term_closure((**a).clone()), stx),
        Ev::Array(a) => i::eval_array_stx(m, &type_expr(a), &term_closure((**a).clone()), stx),
        Ev::Prod(a, b) => i::eval_prod_stx(
            m,
            &type_expr(a),
            &type_expr(b),
            &term_closure((**a).clone()),
            &term_closure((**b).clone()),
            stx,
        ),
        Ev::Ind(d) => eval_term_ind(m, d, stx),
    }
}

/// The derived `evalTerm` of an inductive type (`ensureEvalTerm`): `withSimpleEvalStx` over its
/// constructors, each checking its argument count and evaluating its arguments.
fn eval_term_ind(m: &mut TermM<'_>, d: &Rc<IndDesc>, stx: &Syntax) -> R<(Obj, Expr)> {
    let d2 = d.clone();
    let mut imp = move |m: &mut TermM<'_>, ctor: LString, args: Vec<Syntax>| -> R<(Obj, Expr)> {
        let Some(c) = d2.ctors.iter().find(|c| c.short == ctor.as_str()) else {
            return Err(crate::exception::unsupported_syntax_exception());
        };
        super::derive_eval_term::check_expected_number_of_arguments(
            m,
            &c.name,
            &lean_obj::Nat::from_u64(c.fields.len() as u64),
            args.len(),
        )?;
        let mut vs = Vec::new();
        let mut e = Expr::r#const(c.name.clone(), List::nil());
        for (f, a) in c.fields.iter().zip(args.iter()) {
            let (v, ea) = match f {
                Some(ev) => eval_term(m, ev, a)?,
                None => eval_term_ind(m, &d2, a)?,
            };
            vs.push(v);
            e = Expr::app(e, ea);
        }
        Ok((construct(m.inner_mut(), &c.name, vs)?, e))
    };
    super::derive_eval_term::with_simple_eval_stx(m, &d.name, &mut imp, stx)
}

/// `EvalExpr.evalExpr` for `ev`.
fn eval_expr(m: &mut MetaM<'_>, ev: &Ev, e: &Expr) -> R<Obj> {
    use super::instances as i;
    match ev {
        Ev::Bool => i::eval_bool_expr(m, e).map(|b| lean_types::Boxed::new(b).into_obj()),
        Ev::Nat => i::eval_nat_expr(m, e).map(|n| n.into_obj()),
        Ev::Int => i::eval_int_expr(m, e).map(|n| n.into_obj()),
        Ev::Str => i::eval_string_expr(m, e).map(|s| s.into_obj()),
        Ev::Name => i::eval_name_expr(m, e).map(|n| n.into_obj()),
        Ev::DataValue => i::eval_data_value_expr(m, e),
        Ev::Option(a) => i::eval_option_expr(m, &expr_closure((**a).clone()), e),
        Ev::List(a) => i::eval_list_expr(m, &expr_closure((**a).clone()), e, false)
            .map(|v| List::from_vec(v).into_obj()),
        Ev::Array(a) => i::eval_array_expr(m, &expr_closure((**a).clone()), e)
            .map(|v| lean_obj::LArray::from_vec(v).into_obj()),
        Ev::Prod(..) => super::basic::throw_unsupported_expr(),
        Ev::Ind(d) => eval_expr_ind(m, d, e),
    }
}

/// The derived `evalExpr` of an inductive type (`ensureEvalExpr`): `withSimpleEvalExpr` over its
/// constructors, each checking its argument count and evaluating its arguments.
fn eval_expr_ind(m: &mut MetaM<'_>, d: &Rc<IndDesc>, e: &Expr) -> R<Obj> {
    let d2 = d.clone();
    let imp = move |m: &mut MetaM<'_>, ctor: LString, args: Vec<Expr>| -> R<Obj> {
        let Some(c) = d2.ctors.iter().find(|c| c.short == ctor.as_str()) else {
            return super::basic::throw_unsupported_expr();
        };
        // `guard (args.size == n)`: a failure is `MetaM`'s `failure`.
        if args.len() != c.fields.len() {
            return super::basic::imports::throw_error_meta(
                m,
                slean_core::rt::message::of_str("failed"),
            )
            .map(|_| unreachable!("throwError returned"));
        }
        let mut vs = Vec::new();
        for (f, a) in c.fields.iter().zip(args.iter()) {
            vs.push(match f {
                Some(ev) => eval_expr(m, ev, a)?,
                None => eval_expr_ind(m, &d2, a)?,
            });
        }
        construct(m, &c.name, vs)
    };
    super::derive_eval_expr::with_simple_eval_expr(m, &d.name, &imp, e)
}

/// The `evalTerm` closure of `ev` (for the combinators of `Instances.lean`).
fn term_closure(ev: Ev) -> Obj {
    Closure::from_monadic_fn::<TermFamily>(1, move |m, mut args| {
        let stx = Syntax::from_obj(args.pop().expect("one argument"));
        eval_term(m, &ev, &stx)
            .map(|(v, e)| Prod::new(v, e).into_obj())
            .map_err(|ex| ex.into_obj())
    })
    .into_obj()
}

/// The `evalExpr` closure of `ev`.
fn expr_closure(ev: Ev) -> Obj {
    Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        eval_expr(m, &ev, &e).map_err(|ex| ex.into_obj())
    })
    .into_obj()
}

/// The `EvalTerm α` instance object of `ev`.
fn term_instance(ev: &Ev) -> Obj {
    use lean_types::lean::elab::config_eval::types::{EvalTerm, EvalTermApi as _};
    EvalTerm::<Obj>::mk(term_closure(ev.clone()), type_expr(ev)).into_obj()
}

/// The `EvalExpr α` instance object of `ev`.
fn expr_instance(ev: &Ev) -> Obj {
    use lean_types::lean::elab::config_eval::types::{EvalExpr, EvalExprApi as _};
    EvalExpr::<Obj>::mk(
        expr_closure(ev.clone()),
        lean_types::Option::from_option(expected_type(ev)),
    )
    .into_obj()
}

// ---------------------------------------------------------------------------------------------
// Values: constructor applications and field updates, through the compiler's layouts.

/// The constructor application `c vs` as the compiled code builds it (`getCtorLayout`).
fn construct(m: &mut MetaM<'_>, c: &Name, vs: Vec<Obj>) -> R<Obj> {
    use lean_types::lean::compiler::lcnf::basic::CtorInfoApi as _;
    use lean_types::lean::compiler::lcnf::to_impure_type::{CtorFieldInfoView, CtorLayoutApi as _};
    // A structure with one relevant field is that field (`hasTrivialImpureStructure?`).
    if let NameView::Str { pre, .. } = c.view() {
        if let Some(i) = trivial_field(m, pre)? {
            return Ok(vs.into_iter().nth(i).unwrap_or_else(|| Obj::boxed(0)));
        }
    }
    let layout = lean_calls::lean::compiler::lcnf::to_impure_type::get_ctor_layout(
        m.inner_mut(),
        c.clone(),
    )?;
    let info = layout.ctor_info();
    let tag = info.cidx().to_small().unwrap_or(0);
    let num_objs = info.size().to_small().unwrap_or(0);
    let ssize = info.ssize().to_small().unwrap_or(0);
    let usize_n = info.usize().to_small().unwrap_or(0);
    if num_objs == 0 && ssize == 0 && usize_n == 0 {
        // A constructor without relevant fields: `box(cidx)`.
        return Ok(Obj::boxed(tag));
    }
    let mut objs = vec![Obj::boxed(0); num_objs];
    let mut scalars: Vec<(usize, usize, Obj)> = Vec::new();
    for (fi, v) in layout.field_info().iter().zip(vs.into_iter()) {
        match fi.view() {
            CtorFieldInfoView::Object { i, .. } => objs[i.to_small().unwrap_or(0)] = v,
            CtorFieldInfoView::Scalar { sz, offset, .. } => scalars.push((
                offset.to_small().unwrap_or(0),
                sz.to_small().unwrap_or(0),
                v,
            )),
            CtorFieldInfoView::Erased | CtorFieldInfoView::Void => {}
            _ => return super::basic::throw_unsupported_expr(),
        }
    }
    let mut o = new_ctor(tag as u8, objs, ssize);
    {
        let mut c = o.make_mut().expect("a constructor");
        for (off, sz, v) in scalars {
            set_scalar(&mut c, off, sz, &v);
        }
    }
    Ok(o)
}

fn new_ctor(tag: u8, objs: Vec<Obj>, ssize: usize) -> Obj {
    macro_rules! arm {
        ($($n:literal)*) => {
            match objs.len() {
                $($n => {
                    let a: [Obj; $n] = objs.try_into().unwrap_or_else(|_| unreachable!());
                    Obj::new_ctor(tag, a, ssize).finish()
                })*
                n => panic!("configuration structure with {n} object fields"),
            }
        };
    }
    arm!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32)
}

/// A scalar field `sz` bytes at `off` set to the unboxed value `v`.
fn set_scalar(c: &mut lean_obj::CtorMut<'_>, off: usize, sz: usize, v: &Obj) {
    let n = v.unbox().unwrap_or(0);
    match sz {
        1 => c.set_u8(off, n as u8),
        2 => c.set_u16(off, n as u16),
        4 => c.set_u32(off, n as u32),
        _ => c.set_u64(off, n as u64),
    }
}

/// `{ config with key := value }` for `key` a field (possibly of a parent structure) of
/// `struct_name`.
fn set_field(
    m: &mut MetaM<'_>,
    struct_name: &Name,
    config: Obj,
    field: &Name,
    value: Obj,
) -> R<Obj> {
    let env = env_of_core(m.inner());
    // The parent structures down to the one declaring `field`.
    let base = lean_calls::lean::structure::find_field_q(env.clone(), struct_name.clone(), field)
        .get()
        .cloned()
        .unwrap_or_else(|| struct_name.clone());
    let path: Vec<Name> = lean_calls::lean::structure::get_path_to_base_structure_q(
        env.clone(),
        &base,
        struct_name.clone(),
    )
    .get()
    .map(|l| l.iter().cloned().collect())
    .unwrap_or_default();
    // Each step is a parent projection function `S.toP`; its field is the last component.
    let mut steps: Vec<(Name, Name)> = Vec::new(); // (structure, field)
    let mut s = struct_name.clone();
    for proj in &path {
        let f = last_component(proj);
        let next = parent_struct_of(&env, &s, &f).unwrap_or_else(|| base.clone());
        steps.push((s.clone(), f));
        s = next;
    }
    steps.push((s, field.clone()));
    set_path(m, config, &steps, value)
}

fn set_path(m: &mut MetaM<'_>, obj: Obj, steps: &[(Name, Name)], value: Obj) -> R<Obj> {
    use lean_types::lean::compiler::lcnf::to_impure_type::{CtorFieldInfoView, CtorLayoutApi as _};
    let (s, f) = &steps[0];
    let env = env_of_core(m.inner());
    let (ctor, idx) =
        field_index(&env, s, f).map_or_else(super::basic::throw_unsupported_expr, Ok)?;
    if let Some(i) = trivial_field(m, s)? {
        // The value is the relevant field; the others are erased.
        return if idx != i {
            Ok(obj)
        } else if steps.len() > 1 {
            set_path(m, obj, &steps[1..], value)
        } else {
            Ok(value)
        };
    }
    let layout =
        lean_calls::lean::compiler::lcnf::to_impure_type::get_ctor_layout(m.inner_mut(), ctor)?;
    let fi = layout
        .field_info()
        .iter()
        .nth(idx)
        .cloned()
        .map_or_else(super::basic::throw_unsupported_expr, Ok)?;
    let mut o = obj;
    match fi.view() {
        CtorFieldInfoView::Object { i, .. } => {
            let i = i.to_small().unwrap_or(0);
            let v = if steps.len() > 1 {
                let sub = o.ctor().expect("a structure").field(i).clone();
                set_path(m, sub, &steps[1..], value)?
            } else {
                value
            };
            o.make_mut().expect("a structure").set(i, v);
        }
        CtorFieldInfoView::Scalar { sz, offset, .. } => {
            let (sz, off) = (sz.to_small().unwrap_or(0), offset.to_small().unwrap_or(0));
            set_scalar(&mut o.make_mut().expect("a structure"), off, sz, &value);
        }
        CtorFieldInfoView::Erased | CtorFieldInfoView::Void => {}
        _ => return super::basic::throw_unsupported_expr(),
    }
    Ok(o)
}

fn last_component(n: &Name) -> Name {
    match n.view() {
        NameView::Str { str, .. } => Name::str(Name::anonymous(), str.clone()),
        _ => n.clone(),
    }
}

/// The structure the subobject field `f` of `s` has as its type.
fn parent_struct_of(
    env: &lean_types::lean::environment::LeanEnvironment,
    s: &Name,
    f: &Name,
) -> Option<Name> {
    let (ctor, idx) = field_index(env, s, f)?;
    let info = find(env, &ctor)?;
    let mut ty = lean_calls::lean::declaration::r_type(&info);
    for _ in 0..idx {
        let ExprView::ForallE { body, .. } = ty.view() else {
            return None;
        };
        let b = body.clone();
        ty = b;
    }
    let ExprView::ForallE { binder_type, .. } = ty.view() else {
        return None;
    };
    let (h, _) = app_spine(binder_type);
    match h.view() {
        ExprView::Const { decl_name, .. } => Some(decl_name.clone()),
        _ => None,
    }
}

/// The constructor of `s` and the position of its field `f` (direct fields, subobjects included).
fn field_index(
    env: &lean_types::lean::environment::LeanEnvironment,
    s: &Name,
    f: &Name,
) -> Option<(Name, usize)> {
    let fields = lean_calls::lean::structure::get_structure_fields(env.clone(), s.clone());
    let idx = fields.iter().position(|x| x == f)?;
    let ctor = lean_calls::lean::structure::get_structure_ctor(env.clone(), s.clone());
    use lean_types::lean::declaration::{ConstantValApi as _, ConstructorValApi as _};
    Some((ctor.to_constant_val().name().clone(), idx))
}

/// The type of the (possibly inherited) field `field` of `struct_name`: its binder type in the
/// declaring structure's constructor.
fn field_type(
    env: &lean_types::lean::environment::LeanEnvironment,
    struct_name: &Name,
    field: &Name,
) -> Option<Expr> {
    let base = lean_calls::lean::structure::find_field_q(env.clone(), struct_name.clone(), field)
        .get()
        .cloned()?;
    let (ctor, idx) = field_index(env, &base, field)?;
    let info = find(env, &ctor)?;
    let mut ty = lean_calls::lean::declaration::r_type(&info);
    for _ in 0..idx {
        let ExprView::ForallE { body, .. } = ty.view() else {
            return None;
        };
        let b = body.clone();
        ty = b;
    }
    match ty.view() {
        ExprView::ForallE { binder_type, .. } => Some(binder_type.clone()),
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------------
// The handler trie (`HandlerTrie`), built as `mkTrie`/`visitStruct` build it.

/// An explicit handler of a `where` clause (`option key := fun cfg item => …`, or
/// `option key.* := …` for a wildcard): the configuration's own code, ported with it.
pub struct Handler {
    pub key: Name,
    pub wildcard: bool,
    pub body: HandlerFn,
}

/// A handler's body: `fun config item => …` (`item` as the generated matcher passes it).
pub type HandlerFn = Rc<dyn Fn(&mut TermM<'_>, Obj, &ConfigItem) -> R<Obj>>;

/// What `def_eval_config_item … where …` says besides the structure: the `omit`ted keys and the
/// explicit handlers.
#[derive(Default)]
pub struct View {
    pub omit: Vec<Name>,
    pub handlers: Vec<Handler>,
}

/// A handler's body (`fun config item => …`).
#[derive(Clone)]
enum Body {
    /// `evalBoolItem item >>= fun value => pure { config with key := value }`.
    Bool { key: Name },
    /// `item.checkNotBool >>= fun _ => eval ⟨item.value⟩ >>= fun value => pure { config with key := value }`.
    Eval {
        key: Name,
        ev: Ev,
        term: bool,
        expr: bool,
    },
    /// The `config` key: `evalExprWithElab ⟨item.value⟩` for the whole structure.
    Config { ev: Ev },
    /// The view's handler at this index.
    Explicit(usize),
}

#[derive(Default, Clone)]
struct Trie {
    exact: Option<Body>,
    children: Vec<(String, Trie)>,
    wildcard: Option<Body>,
    proj_fn: Option<Name>,
    struct_: Option<Name>,
}

fn name_components(n: &Name) -> Vec<String> {
    let mut v = Vec::new();
    let mut c = n.clone();
    while let NameView::Str { pre, str } = c.view() {
        v.push(str.as_str().to_string());
        let p = pre.clone();
        c = p;
    }
    v.reverse();
    v
}

impl Trie {
    /// `HandlerTrie.find? key .exact`: whether some handler applies to `key` (an exact one at
    /// it, or the wildcard of the deepest prefix below which the search fails).
    fn finds_exact(&self, comps: &[String]) -> bool {
        match comps.split_first() {
            None => self.exact.is_some(),
            Some((root, rest)) => {
                let found = self
                    .children
                    .iter()
                    .find(|(s, _)| s == root)
                    .is_some_and(|(_, c)| c.finds_exact(rest));
                found || self.wildcard.is_some()
            }
        }
    }

    fn node_mut(&mut self, comps: &[String]) -> &mut Trie {
        let mut t = self;
        for c in comps {
            let idx = match t.children.iter().position(|(s, _)| s == c) {
                Some(i) => i,
                None => {
                    t.children.push((c.clone(), Trie::default()));
                    t.children.len() - 1
                }
            };
            t = &mut t.children[idx].1;
        }
        t
    }

    /// `HandlerTrie.insert` (`projFn?` and `struct?` kept from the first insertion).
    fn insert(&mut self, comps: &[String], wildcard: bool, body: Body, proj_fn: Option<Name>) {
        let t = self.node_mut(comps);
        if t.proj_fn.is_none() {
            t.proj_fn = proj_fn;
        }
        if wildcard {
            t.wildcard = Some(body);
        } else {
            t.exact = Some(body);
        }
    }

    /// `HandlerTrie.insertStruct`.
    fn insert_struct(&mut self, comps: &[String], s: Name) {
        let t = self.node_mut(comps);
        if t.struct_.is_none() {
            t.struct_ = Some(s);
        }
    }
}

/// `checkStruct`: a structure without parameters, indices or universe parameters.
fn check_struct(env: &lean_types::lean::environment::LeanEnvironment, s: &Name) -> bool {
    if !lean_calls::lean::structure::is_structure(env.clone(), s.clone()) {
        return false;
    }
    let Some(info) = find(env, s) else {
        return false;
    };
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return false;
    };
    use lean_types::lean::declaration::ConstantValApi as _;
    val.to_constant_val().level_params().iter().next().is_none()
        && val.num_params().to_small() == Some(0)
        && val.num_indices().to_small() == Some(0)
}

/// `mkTrie structName false`: `None` when the configuration is not one this implementation
/// covers (a field type whose instances it does not know).
fn mk_trie(
    env: &lean_types::lean::environment::LeanEnvironment,
    struct_name: &Name,
    omit: &[Name],
    handlers: &[(Name, bool)],
) -> Option<Trie> {
    let mut trie = Trie::default();
    trie.insert_struct(&[], struct_name.clone());
    for (i, (key, wildcard)) in handlers.iter().enumerate() {
        trie.insert(&name_components(key), *wildcard, Body::Explicit(i), None);
    }
    let mut omit: Vec<Name> = omit.to_vec();
    let mut res = Resolver::new(env);
    visit_struct(
        env,
        &mut res,
        &mut trie,
        &Name::anonymous(),
        struct_name,
        &mut omit,
    )?;
    let config = name(&["config"]);
    let omitted = match omit.iter().position(|n| *n == config) {
        Some(i) => {
            omit.remove(i);
            true
        }
        None => false,
    };
    let comps = ["config".to_string()];
    if !omitted && !trie.finds_exact(&comps) {
        if let Some(d) = res.inductive(struct_name) {
            let ev = Ev::Ind(d);
            if has_eval_expr(&ev) {
                trie.insert(&comps, false, Body::Config { ev }, None);
            }
        }
    }
    Some(trie)
}

fn visit_struct(
    env: &lean_types::lean::environment::LeanEnvironment,
    res: &mut Resolver<'_>,
    trie: &mut Trie,
    prefix: &Name,
    struct_name: &Name,
    omit: &mut Vec<Name>,
) -> Option<()> {
    if !check_struct(env, struct_name) {
        return None;
    }
    let fields = lean_calls::lean::structure::get_structure_fields_flattened(
        env.clone(),
        struct_name.clone(),
        false,
    );
    for field in fields.iter() {
        let key = lean_calls::init::prelude::name_append(prefix.clone(), field.clone());
        let comps = name_components(&key);
        let base =
            lean_calls::lean::structure::find_field_q(env.clone(), struct_name.clone(), field)
                .get()
                .cloned()?;
        use lean_types::lean::structure::StructureFieldInfoApi as _;
        let proj_fn =
            lean_calls::lean::structure::get_field_info_q(env.clone(), base.clone(), field.clone())
                .get()
                .map(|i| i.proj_fn().clone())?;
        if let Some(i) = omit.iter().position(|n| *n == key) {
            omit.remove(i);
            continue;
        }
        let field_ty = field_type(env, struct_name, field)?;
        if !trie.finds_exact(&comps) {
            let is_bool = matches!(whnf_reducible(env, &field_ty).view(),
                ExprView::Const { decl_name, .. } if *decl_name == name(&["Bool"]));
            let body = if is_bool {
                Body::Bool { key: key.clone() }
            } else {
                // A field without instances is an error of the macro unless a handler covers a
                // prefix: an instance this implementation does not know is not covered.
                let ev = res.resolve(&field_ty)?;
                let expr = has_eval_expr(&ev);
                Body::Eval {
                    key: key.clone(),
                    ev,
                    term: true,
                    expr,
                }
            };
            trie.insert(&comps, false, body, Some(proj_fn));
        }
        let ty = whnf_reducible(env, &field_ty);
        if let ExprView::Const { decl_name, .. } = ty.view() {
            if lean_calls::lean::structure::is_structure(env.clone(), decl_name.clone()) {
                trie.insert_struct(&comps, decl_name.clone());
                if check_struct(env, decl_name) {
                    visit_struct(env, res, trie, &key, &decl_name.clone(), omit)?;
                }
            }
        }
    }
    Some(())
}

// ---------------------------------------------------------------------------------------------
// The matcher `assemble` generates, run over the trie.

struct Ctx<'t> {
    struct_name: &'t Name,
    handlers: &'t [HandlerFn],
}

/// `(body : struct → ConfigItem → TermElabM struct) config item'`.
fn apply_body(
    m: &mut TermM<'_>,
    cx: &Ctx<'_>,
    body: &Body,
    config: Obj,
    item: &ConfigItem,
) -> R<Obj> {
    match body {
        Body::Bool { key } => {
            let b = super::derive_eval_config_item::eval_bool_item(m, item)?;
            set_field(
                m.inner_mut(),
                cx.struct_name,
                config,
                key,
                lean_types::Boxed::new(b).into_obj(),
            )
        }
        Body::Eval {
            key,
            ev,
            term,
            expr,
        } => {
            super::basic::check_not_bool(m, item)?;
            let stx = item.value().clone();
            let v = match (term, expr) {
                (true, true) => super::basic::eval_term_or_expr_with_elab(
                    m,
                    &term_instance(ev),
                    &expr_instance(ev),
                    &stx,
                )?,
                (false, true) => super::basic::eval_expr_with_elab(m, &expr_instance(ev), &stx)?,
                _ => super::basic::eval_term_with_ref(m, &term_instance(ev), &stx)?,
            };
            set_field(m.inner_mut(), cx.struct_name, config, key, v)
        }
        Body::Config { ev } => {
            super::basic::eval_expr_with_elab(m, &expr_instance(ev), &item.value().clone())
        }
        Body::Explicit(i) => (cx.handlers[*i])(m, config, item),
    }
}

/// The failure continuation `assemble` threads down: `invalidOption item` (of the item where
/// matching fails), or the `doWildcard` join point of the nearest wildcard above.
#[derive(Clone)]
enum OnFail<'t> {
    Invalid,
    Wildcard {
        body: &'t Body,
        item_prev: ConfigItem,
    },
}

fn fail(
    m: &mut TermM<'_>,
    cx: &Ctx<'_>,
    on_fail: &OnFail<'_>,
    config: Obj,
    item: &ConfigItem,
) -> R<Obj> {
    match on_fail {
        OnFail::Invalid => super::basic::throw_invalid_option(m, item, Some(cx.struct_name)),
        OnFail::Wildcard { body, item_prev } => apply_body(m, cx, body, config, item_prev),
    }
}

/// `assemble trie onFail` applied: `item` is the item at this trie position, `item_prev` the one
/// before the last `shift` (`item'`).
fn run<'t>(
    m: &mut TermM<'_>,
    cx: &Ctx<'_>,
    trie: &'t Trie,
    config: Obj,
    item: ConfigItem,
    item_prev: ConfigItem,
    on_fail: &OnFail<'t>,
) -> R<Obj> {
    if let Some(s) = &trie.struct_ {
        super::basic::add_completion_info(m, &item, s)?;
    }
    if let Some(p) = &trie.proj_fn {
        super::basic::add_const_info(m, &item_prev, p)?;
    }
    // `handleExact`: an exact handler for the anonymous rest of the key.
    if super::basic::is_anonymous(&item) {
        return match &trie.exact {
            Some(b) => apply_body(m, cx, b, config, &item_prev),
            None => fail(m, cx, on_fail, config, &item),
        };
    }
    // `handleWildcard`: without children the wildcard applies; with them it is their failure.
    let local;
    let on_fail = match &trie.wildcard {
        Some(w) if trie.children.is_empty() => return apply_body(m, cx, w, config, &item_prev),
        Some(w) => {
            local = OnFail::Wildcard {
                body: w,
                item_prev: item_prev.clone(),
            };
            &local
        }
        None => on_fail,
    };
    // `handleChildren`
    if trie.children.is_empty() {
        return fail(m, cx, on_fail, config, &item);
    }
    let root = super::basic::get_root_str(&item);
    let item_prev = item.clone();
    let item = super::basic::shift(item);
    match trie.children.iter().find(|(s, _)| s == root.as_str()) {
        Some((_, child)) => run(m, cx, child, config, item, item_prev, on_fail),
        None => fail(m, cx, on_fail, config, &item),
    }
}

// ---------------------------------------------------------------------------------------------
// The per-structure evaluator and the elaborators.

thread_local! {
    static TRIES: RefCell<HashMap<String, Option<Rc<Trie>>>> = RefCell::new(HashMap::new());
}

/// The handler trie of `struct_name` for `view`, built once per thread (explicit handlers are
/// placeholders, so the trie does not depend on their closures).
fn trie_of(
    env: &lean_types::lean::environment::LeanEnvironment,
    struct_name: &Name,
    view: &View,
) -> Option<Rc<Trie>> {
    let handlers: Vec<(Name, bool)> = view
        .handlers
        .iter()
        .map(|h| (h.key.clone(), h.wildcard))
        .collect();
    let key = format!(
        "{}|{}|{}",
        name_str(struct_name),
        view.omit.iter().map(name_str).collect::<Vec<_>>().join(","),
        handlers
            .iter()
            .map(|(k, w)| format!("{}{}", name_str(k), if *w { ".*" } else { "" }))
            .collect::<Vec<_>>()
            .join(",")
    );
    if let Some(t) = TRIES.with(|c| c.borrow().get(&key).cloned()) {
        return t;
    }
    let t = mk_trie(env, struct_name, &view.omit, &handlers).map(Rc::new);
    TRIES.with(|c| c.borrow_mut().insert(key, t.clone()));
    t
}

/// The `EvalConfigItem struct` object `def_eval_config_item` defines: `None` when this
/// implementation does not cover the structure.
pub fn eval_config_item(
    env: &lean_types::lean::environment::LeanEnvironment,
    struct_name: &Name,
    view: &View,
) -> Option<Obj> {
    use lean_types::lean::elab::config_eval::types::{EvalConfigItem, EvalConfigItemApi as _};
    let trie = trie_of(env, struct_name, view)?;
    let s = struct_name.clone();
    let handlers: Vec<HandlerFn> = view.handlers.iter().map(|h| h.body.clone()).collect();
    let set = Closure::from_monadic_fn::<TermFamily>(2, move |m, args| {
        let mut it = args.into_iter();
        let config = it.next().expect("two arguments");
        let item = ConfigItem::from_obj(it.next().expect("two arguments"));
        let cx = Ctx {
            struct_name: &s,
            handlers: &handlers,
        };
        // `let item' := item`
        run(m, &cx, &trie, config, item.clone(), item, &OnFail::Invalid).map_err(|ex| ex.into_obj())
    });
    Some(EvalConfigItem::<Obj>::mk(set.into_obj()).into_obj())
}

/// `EvalConfigItem.defaultOnErr (cfgType? := mkConst struct)` as a closure.
fn on_err(struct_name: &Name) -> Obj {
    let ty = Expr::r#const(struct_name.clone(), List::nil());
    Closure::from_monadic_fn::<TermFamily>(2, move |m, args| {
        let mut it = args.into_iter();
        let cfg = it.next().expect("two arguments");
        let item = Syntax::from_obj(it.next().expect("two arguments"));
        super::basic::default_on_err(m, cfg, &item, Some(&ty)).map_err(|ex| ex.into_obj())
    })
    .into_obj()
}

/// The body of the elaborator the `declare_*_config_elab elabName struct` commands define
/// (`mkElabConfigCmd`), at `CoreM`: `EvalConfigItem.setConfig' eval init cfg
/// (onErr := defaultOnErr (cfgType? := mkConst struct)) (logExceptions := log)`, `log` being the
/// command's `logExceptions` term (`logExceptions && (← read).recover` for `declare_config_elab`,
/// `logExceptions && (← read).errToSorry` for `declare_term_config_elab`). `None` when this
/// implementation does not cover the structure.
pub fn elab_config_core(
    c: &mut CoreM<'_>,
    struct_name: &Name,
    view: &View,
    cfg: Syntax,
    init: Obj,
    log: bool,
) -> Option<R<Obj>> {
    let env = env_of_core(c);
    let eval = eval_config_item(&env, struct_name, view)?;
    Some(super::basic::set_config_prime(
        c,
        eval,
        init,
        cfg,
        on_err(struct_name),
        log,
    ))
}

/// [`elab_config_core`] with only `omit`ted keys (no explicit handlers).
pub fn elab_config_omitting(
    c: &mut CoreM<'_>,
    struct_name: &Name,
    omit: &[Name],
    cfg: Syntax,
    init: Obj,
    log: bool,
) -> Option<R<Obj>> {
    let view = View {
        omit: omit.to_vec(),
        handlers: Vec::new(),
    };
    elab_config_core(c, struct_name, &view, cfg, init, log)
}

/// `evalExprWithElab stx : TermElabM struct` through the `EvalExpr` instance `ensureEvalExpr`
/// derives for `struct` (`ensure_eval_expr_instance struct`): `None` when it does not derive one.
pub fn eval_expr_with_elab_derived(
    m: &mut TermM<'_>,
    struct_name: &Name,
    stx: &Syntax,
) -> Option<R<Obj>> {
    let env = env_of_core(m.inner().inner());
    let ev = Ev::Ind(Resolver::new(&env).inductive(struct_name)?);
    if !has_eval_expr(&ev) {
        return None;
    }
    Some(super::basic::eval_expr_with_elab(
        m,
        &expr_instance(&ev),
        stx,
    ))
}

/// The relevant field of `s` when its values are represented by that field
/// (`hasTrivialImpureStructure?`).
fn trivial_field(m: &mut MetaM<'_>, s: &Name) -> R<Option<usize>> {
    use lean_types::lean::compiler::lcnf::irrelevant::TrivialStructureInfoApi as _;
    let t = lean_calls::lean::compiler::lcnf::to_impure_type::has_trivial_impure_structure_q(
        m.inner_mut(),
        s.clone(),
    )?;
    Ok(t.get().and_then(|i| i.field_idx().to_small()))
}
