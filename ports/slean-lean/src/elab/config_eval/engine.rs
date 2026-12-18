//! The code `def_eval_config_item` and the `declare_*_config_elab` commands generate
//! (Lean v4.37.0's `src/Lean/Elab/ConfigEval/DeriveEvalConfigItem.lean` and `Builtins.lean`,
//! Copyright Lean FRO, LLC, Apache 2.0), as one implementation driven by the configuration
//! structure's descriptor (spec 002 FR20, DEC-12).
//!
//! `defEvalConfigItem` builds, at elaboration time, a trie of handlers from the configuration
//! structure's fields (`mkTrie`, `visitStruct`) and compiles it into a matcher over the item's key
//! (`assemble`). Here the same trie is built at the structure's first use from the descriptor
//! `#[derive(LeanConfig)]` emits for its lean-types view (`lean_types::derive_config`), and the
//! matcher's semantics run over it per item. The handlers it synthesizes are the macro's: `Bool`
//! fields through `evalBoolItem`, other fields through the `EvalTerm`/`EvalExpr` instances of
//! `Instances.lean` and those `ensureEvalTerm`/`ensureEvalExpr` derive for inductive types,
//! `throwCannotSetOption` without either, and the whole-structure `config` key when the structure
//! has an `EvalExpr` instance. A `where` clause's `omit` keys and its `option key := …` handlers
//! (Rust closures ported with the configuration) come in a [`View`]. Nothing is read from the
//! elaborating file's environment beyond what the compiled code reads (term information,
//! constructor-name resolution, the elaboration of `EvalExpr` values).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::Arc;

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::derive_config::{ConfigField, ConfigInd, ConfigTy};
use lean_types::init::prelude::{Name, NameApi, Syntax};
use lean_types::lean::elab::config_eval::types::{ConfigItem, ConfigItemApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprApi as _};
use lean_types::monad::{CoreM, MetaFamily, MetaM, TermFamily, TermM};
use lean_types::prelude::*;
use lean_types::{List, Prod};

type R<T> = Result<T, Exception>;

/// The name `a.b.c`.
fn dotted(s: &str) -> Name {
    s.split('.')
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}

fn level_zero_app(c: &str, a: Expr) -> Expr {
    Expr::app(
        Expr::r#const(
            dotted(c),
            List::from_vec(vec![lean_types::lean::level::Level::zero()]),
        ),
        a,
    )
}

// ---------------------------------------------------------------------------------------------
// Field-type evaluation: the instances the generated handlers use.

/// `EvalTerm.typeExpr α`.
fn type_expr(ty: &ConfigTy) -> Expr {
    let c = |n: &str| Expr::r#const(dotted(n), List::nil());
    match ty {
        ConfigTy::Bool => c("Bool"),
        ConfigTy::Nat => c("Nat"),
        ConfigTy::Int => c("Int"),
        ConfigTy::String => c("String"),
        ConfigTy::Name => c("Lean.Name"),
        ConfigTy::DataValue => c("Lean.DataValue"),
        ConfigTy::Option(a) => level_zero_app("Option", type_expr(a)),
        ConfigTy::List(a) => level_zero_app("List", type_expr(a)),
        ConfigTy::Array(a) => level_zero_app("Array", type_expr(a)),
        ConfigTy::Prod(a, b) => Expr::app(
            Expr::app(
                Expr::r#const(
                    dotted("Prod"),
                    List::from_vec(vec![
                        lean_types::lean::level::Level::zero(),
                        lean_types::lean::level::Level::zero(),
                    ]),
                ),
                type_expr(a),
            ),
            type_expr(b),
        ),
        ConfigTy::Ind(f) => c(f().name),
        ConfigTy::Unsupported => c("Unit"),
    }
}

/// `EvalExpr.expectedType? α`.
fn expected_type(ty: &ConfigTy) -> Option<Expr> {
    match ty {
        ConfigTy::DataValue | ConfigTy::Prod(..) | ConfigTy::Unsupported => None,
        ConfigTy::Option(a) => expected_type(a).map(|t| level_zero_app("Option", t)),
        ConfigTy::List(a) => expected_type(a).map(|t| level_zero_app("List", t)),
        ConfigTy::Array(a) => expected_type(a).map(|t| level_zero_app("Array", t)),
        other => Some(type_expr(other)),
    }
}

/// Whether the type has an `EvalTerm` (`expr` false) or `EvalExpr` (`expr` true) instance: the
/// base ones, and the derived ones of an inductive type all of whose constructor fields have
/// one (`withClassInstDeps`; a field of the type itself is the recursion).
fn has_instance(ty: &ConfigTy, expr: bool) -> bool {
    fn go(ty: &ConfigTy, expr: bool, seen: &mut Vec<&'static str>) -> bool {
        match ty {
            ConfigTy::Unsupported => false,
            ConfigTy::Prod(a, b) => !expr && go(a, expr, seen) && go(b, expr, seen),
            ConfigTy::Option(a) | ConfigTy::List(a) | ConfigTy::Array(a) => go(a, expr, seen),
            ConfigTy::Ind(f) => {
                let ind = f();
                if seen.contains(&ind.name) {
                    return true;
                }
                seen.push(ind.name);
                let ok = ind
                    .ctors
                    .iter()
                    .all(|c| c.fields.iter().all(|t| go(t, expr, seen)));
                seen.pop();
                ok
            }
            _ => true,
        }
    }
    go(ty, expr, &mut Vec::new())
}

fn short_name(full: &str) -> &str {
    full.rsplit('.').next().unwrap_or(full)
}

/// `EvalTerm.evalTerm` for `ty`: the syntax's value and its expression.
fn eval_term(m: &mut TermM<'_>, ty: &'static ConfigTy, stx: &Syntax) -> R<(Obj, Expr)> {
    use super::instances as i;
    match ty {
        ConfigTy::Bool => {
            i::eval_bool_stx(m, stx).map(|(b, e)| (lean_types::Boxed::new(b).into_obj(), e))
        }
        ConfigTy::Nat => i::eval_nat_stx(m, stx).map(|(n, e)| (n.into_obj(), e)),
        ConfigTy::Int => i::eval_int_stx(m, stx).map(|(n, e)| (n.into_obj(), e)),
        ConfigTy::String => i::eval_string_stx(m, stx).map(|(s, e)| (s.into_obj(), e)),
        ConfigTy::Name => i::name_stx(m, stx).map(|(n, e)| (n.into_obj(), e)),
        ConfigTy::DataValue => i::eval_data_value_stx(m, stx),
        ConfigTy::Option(a) => i::eval_option_stx(m, &type_expr(a), &term_closure(a), stx),
        ConfigTy::List(a) => i::eval_list_stx(m, &type_expr(a), &term_closure(a), stx),
        ConfigTy::Array(a) => i::eval_array_stx(m, &type_expr(a), &term_closure(a), stx),
        ConfigTy::Prod(a, b) => i::eval_prod_stx(
            m,
            &type_expr(a),
            &type_expr(b),
            &term_closure(a),
            &term_closure(b),
            stx,
        ),
        ConfigTy::Ind(f) => eval_term_ind(m, f(), stx),
        ConfigTy::Unsupported => Err(crate::elab::exception::unsupported_syntax_exception()),
    }
}

/// The derived `evalTerm` of an inductive type (`ensureEvalTerm`): `withSimpleEvalStx` over its
/// constructors, each checking its argument count and evaluating its arguments.
fn eval_term_ind(m: &mut TermM<'_>, ind: &'static ConfigInd, stx: &Syntax) -> R<(Obj, Expr)> {
    let mut imp = move |m: &mut TermM<'_>, ctor: LString, args: Vec<Syntax>| -> R<(Obj, Expr)> {
        let Some(c) = ind
            .ctors
            .iter()
            .find(|c| short_name(c.name) == ctor.as_str())
        else {
            return Err(crate::elab::exception::unsupported_syntax_exception());
        };
        let cname = dotted(c.name);
        super::derive_eval_term::check_expected_number_of_arguments(
            m,
            &cname,
            &lean_obj::Nat::from_u64(c.fields.len() as u64),
            args.len(),
        )?;
        let mut vs = Vec::new();
        let mut e = Expr::r#const(cname, List::nil());
        for (t, a) in c.fields.iter().zip(args.iter()) {
            let (v, ea) = eval_term(m, t, a)?;
            vs.push(v);
            e = Expr::app(e, ea);
        }
        Ok(((c.mk)(vs), e))
    };
    super::derive_eval_term::with_simple_eval_stx(m, &dotted(ind.name), &mut imp, stx)
}

/// The derived `evalTerm` of a type (`ensureEvalTerm`, spec 002 FR17): [`eval_term`] over its
/// descriptor, for the instances of [`super::ensured`].
pub fn derived_eval_term(m: &mut TermM<'_>, ty: &'static ConfigTy, stx: &Syntax) -> R<(Obj, Expr)> {
    eval_term(m, ty, stx)
}

/// The derived `evalExpr` of a configuration type (`declare_config_elab`'s `ensureEvalExpr`,
/// spec 002 FR17): [`eval_expr`] over its descriptor, for the instances of [`super::ensured`].
pub fn derived_eval_expr(m: &mut MetaM<'_>, ty: &'static ConfigTy, e: &Expr) -> R<Obj> {
    eval_expr(m, ty, e)
}

/// `EvalExpr.evalExpr` for `ty`.
fn eval_expr(m: &mut MetaM<'_>, ty: &'static ConfigTy, e: &Expr) -> R<Obj> {
    use super::instances as i;
    match ty {
        ConfigTy::Bool => i::eval_bool_expr(m, e).map(|b| lean_types::Boxed::new(b).into_obj()),
        ConfigTy::Nat => i::eval_nat_expr(m, e).map(|n| n.into_obj()),
        ConfigTy::Int => i::eval_int_expr(m, e).map(|n| n.into_obj()),
        ConfigTy::String => i::eval_string_expr(m, e).map(|s| s.into_obj()),
        ConfigTy::Name => i::eval_name_expr(m, e).map(|n| n.into_obj()),
        ConfigTy::DataValue => i::eval_data_value_expr(m, e),
        ConfigTy::Option(a) => i::eval_option_expr(m, &expr_closure(a), e),
        ConfigTy::List(a) => {
            i::eval_list_expr(m, &expr_closure(a), e, false).map(|v| List::from_vec(v).into_obj())
        }
        ConfigTy::Array(a) => i::eval_array_expr(m, &expr_closure(a), e)
            .map(|v| lean_obj::LArray::from_vec(v).into_obj()),
        ConfigTy::Ind(f) => eval_expr_ind(m, f(), e),
        ConfigTy::Prod(..) | ConfigTy::Unsupported => super::basic::throw_unsupported_expr(),
    }
}

/// The derived `evalExpr` of an inductive type (`ensureEvalExpr`): `withSimpleEvalExpr` over its
/// constructors, each checking its argument count and evaluating its arguments.
fn eval_expr_ind(m: &mut MetaM<'_>, ind: &'static ConfigInd, e: &Expr) -> R<Obj> {
    let imp = move |m: &mut MetaM<'_>, ctor: LString, args: Vec<Expr>| -> R<Obj> {
        let Some(c) = ind
            .ctors
            .iter()
            .find(|c| short_name(c.name) == ctor.as_str())
        else {
            return super::basic::throw_unsupported_expr();
        };
        // `guard (args.size == n)`: a failure is `MetaM`'s `failure`, `throwError "failed"`.
        if args.len() != c.fields.len() {
            return super::basic::imports::throw_error_meta(
                m,
                crate::core::rt::message::of_str("failed"),
            )
            .map(|_| unreachable!("throwError returned"));
        }
        let mut vs = Vec::new();
        for (t, a) in c.fields.iter().zip(args.iter()) {
            vs.push(eval_expr(m, t, a)?);
        }
        Ok((c.mk)(vs))
    };
    super::derive_eval_expr::with_simple_eval_expr(m, &dotted(ind.name), &imp, e)
}

/// The `evalTerm` closure of `ty` (for the combinators of `Instances.lean`); it captures only
/// static data.
fn term_closure(ty: &'static ConfigTy) -> Obj {
    Closure::from_monadic_fn::<TermFamily>(1, move |m, mut args| {
        let stx = Syntax::from_obj(args.pop().expect("one argument"));
        eval_term(m, ty, &stx)
            .map(|(v, e)| Prod::new(v, e).into_obj())
            .map_err(|ex| ex.into_obj())
    })
    .into_obj()
}

/// The `evalExpr` closure of `ty`.
fn expr_closure(ty: &'static ConfigTy) -> Obj {
    Closure::from_monadic_fn::<MetaFamily>(1, move |m, mut args| {
        let e = Expr::from_obj(args.pop().expect("one argument"));
        eval_expr(m, ty, &e).map_err(|ex| ex.into_obj())
    })
    .into_obj()
}

/// The `EvalTerm α` instance object of `ty`.
fn term_instance(ty: &'static ConfigTy) -> Obj {
    use lean_types::lean::elab::config_eval::types::{EvalTerm, EvalTermApi as _};
    EvalTerm::<Obj>::mk(term_closure(ty), type_expr(ty)).into_obj()
}

/// The `EvalExpr α` instance object of `ty`.
fn expr_instance(ty: &'static ConfigTy) -> Obj {
    use lean_types::lean::elab::config_eval::types::{EvalExpr, EvalExprApi as _};
    EvalExpr::<Obj>::mk(
        expr_closure(ty),
        lean_types::Option::from_option(expected_type(ty)),
    )
    .into_obj()
}

/// `{ config with a.b.c := v }`: the fields on the way, outermost first.
fn set_path(path: &[&'static ConfigField], config: Obj, v: Obj) -> Obj {
    match path {
        [] => v,
        [f] => (f.set)(config, v),
        [f, rest @ ..] => {
            let sub = (f.get)(&config);
            (f.set)(config, set_path(rest, sub, v))
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The handler trie (`HandlerTrie`), built as `mkTrie`/`visitStruct` build it.

/// An explicit handler of a `where` clause (`option key := fun cfg item => …`, or
/// `option key.* := …` for a wildcard): the configuration's own code, ported with it.
pub struct Handler {
    /// The key, dotted.
    pub key: &'static str,
    pub wildcard: bool,
    pub body: HandlerFn,
}

/// A handler's body: `fun config item => …` (`item` as the generated matcher passes it).
pub type HandlerFn = Arc<dyn Fn(&mut TermM<'_>, Obj, &ConfigItem) -> R<Obj> + Send + Sync>;

/// What `def_eval_config_item … where …` says besides the structure: the `omit`ted keys (dotted)
/// and the explicit handlers.
#[derive(Default)]
pub struct View {
    pub omit: Vec<&'static str>,
    pub handlers: Vec<Handler>,
}

/// A handler's body (`fun config item => …`).
#[derive(Clone)]
enum Body {
    /// `evalBoolItem item >>= fun value => pure { config with key := value }`.
    Bool { path: Vec<&'static ConfigField> },
    /// `item.checkNotBool >>= fun _ => eval ⟨item.value⟩ >>= fun value => pure { config with key := value }`.
    Eval {
        path: Vec<&'static ConfigField>,
        ty: &'static ConfigTy,
        term: bool,
        expr: bool,
    },
    /// `item.throwCannotSetOption structName`.
    CannotSet { struct_name: &'static str },
    /// The `config` key: `evalExprWithElab ⟨item.value⟩` for the whole structure.
    Config { ty: &'static ConfigTy },
    /// The view's handler at this index.
    Explicit(usize),
}

#[derive(Default, Clone)]
struct Trie {
    exact: Option<Body>,
    children: Vec<(String, Trie)>,
    wildcard: Option<Body>,
    proj_fn: Option<&'static str>,
    struct_: Option<&'static str>,
}

fn comps(key: &str) -> Vec<String> {
    if key.is_empty() {
        Vec::new()
    } else {
        key.split('.').map(str::to_string).collect()
    }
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

    /// `HandlerTrie.insert` (`projFn?` kept from the first insertion).
    fn insert(&mut self, comps: &[String], wildcard: bool, body: Body, proj: Option<&'static str>) {
        let t = self.node_mut(comps);
        if t.proj_fn.is_none() {
            t.proj_fn = proj;
        }
        if wildcard {
            t.wildcard = Some(body);
        } else {
            t.exact = Some(body);
        }
    }

    /// `HandlerTrie.insertStruct`.
    fn insert_struct(&mut self, comps: &[String], s: &'static str) {
        let t = self.node_mut(comps);
        if t.struct_.is_none() {
            t.struct_ = Some(s);
        }
    }
}

/// The structure an `Ind` type describes, when it is one.
fn structure_of(ty: &ConfigTy) -> Option<&'static lean_types::derive_config::ConfigDesc> {
    match ty {
        ConfigTy::Ind(f) => f().structure.map(|d| d()),
        _ => None,
    }
}

/// `mkTrie structName false`.
fn mk_trie(
    ty: &'static ConfigTy,
    omit: &[&'static str],
    handlers: &[(&'static str, bool)],
) -> Trie {
    let desc = structure_of(ty).expect("a configuration structure");
    let mut trie = Trie::default();
    trie.insert_struct(&[], desc.name);
    for (i, (key, wildcard)) in handlers.iter().enumerate() {
        trie.insert(&comps(key), *wildcard, Body::Explicit(i), None);
    }
    let mut omit: Vec<&'static str> = omit.to_vec();
    visit_struct(&mut trie, "", &[], desc, &mut omit);
    let omitted = match omit.iter().position(|k| *k == "config") {
        Some(i) => {
            omit.remove(i);
            true
        }
        None => false,
    };
    let config = comps("config");
    if !omitted && !trie.finds_exact(&config) && has_instance(ty, true) {
        trie.insert(&config, false, Body::Config { ty }, None);
    }
    trie
}

fn visit_struct(
    trie: &mut Trie,
    prefix: &str,
    path: &[&'static ConfigField],
    desc: &'static lean_types::derive_config::ConfigDesc,
    omit: &mut Vec<&'static str>,
) {
    for f in desc.fields {
        let key = if prefix.is_empty() {
            f.name.to_string()
        } else {
            format!("{prefix}.{}", f.name)
        };
        if let Some(i) = omit.iter().position(|k| *k == key) {
            omit.remove(i);
            continue;
        }
        let ks = comps(&key);
        let mut fpath = path.to_vec();
        fpath.push(f);
        if !trie.finds_exact(&ks) {
            let body = match f.ty {
                ConfigTy::Bool => Body::Bool {
                    path: fpath.clone(),
                },
                _ => {
                    let (term, expr) = (has_instance(&f.ty, false), has_instance(&f.ty, true));
                    if term || expr {
                        Body::Eval {
                            path: fpath.clone(),
                            ty: &f.ty,
                            term,
                            expr,
                        }
                    } else {
                        Body::CannotSet {
                            struct_name: desc.name,
                        }
                    }
                }
            };
            trie.insert(&ks, false, body, Some(f.proj));
        }
        if let Some(sub) = structure_of(&f.ty) {
            if let ConfigTy::Ind(g) = f.ty {
                trie.insert_struct(&ks, g().name);
            }
            visit_struct(trie, &key, &fpath, sub, omit);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The matcher `assemble` generates, run over the trie.

struct Ctx<'t> {
    struct_name: &'static str,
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
        Body::Bool { path } => {
            let b = super::derive_eval_config_item::eval_bool_item(m, item)?;
            Ok(set_path(path, config, Obj::boxed(b as usize)))
        }
        Body::Eval {
            path,
            ty,
            term,
            expr,
        } => {
            super::basic::check_not_bool(m, item)?;
            let stx = item.value().clone();
            let v = match (term, expr) {
                (true, true) => super::basic::eval_term_or_expr_with_elab(
                    m,
                    &term_instance(ty),
                    &expr_instance(ty),
                    &stx,
                )?,
                (false, true) => super::basic::eval_expr_with_elab(m, &expr_instance(ty), &stx)?,
                _ => super::basic::eval_term_with_ref(m, &term_instance(ty), &stx)?,
            };
            Ok(set_path(path, config, v))
        }
        Body::CannotSet { struct_name } => {
            super::basic::throw_cannot_set_option(m, item, Some(&dotted(struct_name)))
        }
        Body::Config { ty } => {
            super::basic::eval_expr_with_elab(m, &expr_instance(ty), &item.value().clone())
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
        OnFail::Invalid => {
            super::basic::throw_invalid_option(m, item, Some(&dotted(cx.struct_name)))
        }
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
    if let Some(s) = trie.struct_ {
        super::basic::add_completion_info(m, &item, &dotted(s))?;
    }
    if let Some(p) = trie.proj_fn {
        super::basic::add_const_info(m, &item_prev, &dotted(p))?;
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
    static TRIES: RefCell<HashMap<String, Arc<Trie>>> = RefCell::new(HashMap::new());
}

/// The handler trie of the structure `ty` for `view`, built once per thread (explicit handlers
/// are placeholders, so the trie does not depend on their closures).
fn trie_of(ty: &'static ConfigTy, view: &View) -> Arc<Trie> {
    let desc = structure_of(ty).expect("a configuration structure");
    let handlers: Vec<(&'static str, bool)> =
        view.handlers.iter().map(|h| (h.key, h.wildcard)).collect();
    let key = format!(
        "{}|{}|{}",
        desc.name,
        view.omit.join(","),
        handlers
            .iter()
            .map(|(k, w)| format!("{k}{}", if *w { ".*" } else { "" }))
            .collect::<Vec<_>>()
            .join(",")
    );
    if let Some(t) = TRIES.with(|c| c.borrow().get(&key).cloned()) {
        return t;
    }
    let t = Arc::new(mk_trie(ty, &view.omit, &handlers));
    TRIES.with(|c| c.borrow_mut().insert(key, t.clone()));
    t
}

/// The `EvalConfigItem struct` object `def_eval_config_item` defines for the structure `ty`
/// (`<T as LeanConfigTy>::TY` of its view).
pub fn eval_config_item(ty: &'static ConfigTy, view: &View) -> Obj {
    use lean_types::lean::elab::config_eval::types::{EvalConfigItem, EvalConfigItemApi as _};
    let trie = trie_of(ty, view);
    let struct_name = structure_of(ty).expect("a configuration structure").name;
    let handlers: Vec<HandlerFn> = view.handlers.iter().map(|h| h.body.clone()).collect();
    let set = Closure::from_monadic_fn::<TermFamily>(2, move |m, args| {
        let mut it = args.into_iter();
        let config = it.next().expect("two arguments");
        let item = ConfigItem::from_obj(it.next().expect("two arguments"));
        let cx = Ctx {
            struct_name,
            handlers: &handlers,
        };
        // `let item' := item`
        run(m, &cx, &trie, config, item.clone(), item, &OnFail::Invalid).map_err(|ex| ex.into_obj())
    });
    EvalConfigItem::<Obj>::mk(set.into_obj()).into_obj()
}

/// `EvalConfigItem.defaultOnErr (cfgType? := mkConst struct)` as a closure.
fn on_err(struct_name: &'static str) -> Obj {
    Closure::from_monadic_fn::<TermFamily>(2, move |m, args| {
        let mut it = args.into_iter();
        let cfg = it.next().expect("two arguments");
        let item = Syntax::from_obj(it.next().expect("two arguments"));
        let ty = Expr::r#const(dotted(struct_name), List::nil());
        super::basic::default_on_err(m, cfg, &item, Some(&ty)).map_err(|ex| ex.into_obj())
    })
    .into_obj()
}

/// The body of the elaborator the `declare_*_config_elab elabName struct` commands define
/// (`mkElabConfigCmd`), at `CoreM`: `EvalConfigItem.setConfig' eval init cfg
/// (onErr := defaultOnErr (cfgType? := mkConst struct)) (logExceptions := log)`, `log` being the
/// command's `logExceptions` term (`logExceptions && (← read).recover` for `declare_config_elab`,
/// `logExceptions && (← read).errToSorry` for `declare_term_config_elab`, `logExceptions`
/// otherwise).
pub fn elab_config(
    c: &mut CoreM<'_>,
    ty: &'static ConfigTy,
    view: &View,
    cfg: Syntax,
    init: Obj,
    log: bool,
) -> R<Obj> {
    let eval = eval_config_item(ty, view);
    let name = structure_of(ty).expect("a configuration structure").name;
    super::basic::set_config_prime(c, eval, init, cfg, on_err(name), log)
}

/// [`elab_config`] with no `where` clause: the shape slean-core's hook takes
/// (`crate::core::config_elab`, for `declare_config_elab` ports in crates below this one).
pub fn elab_config_plain(
    c: &mut CoreM<'_>,
    ty: &'static ConfigTy,
    cfg: Syntax,
    init: Obj,
    log: bool,
) -> R<Obj> {
    elab_config(c, ty, &View::default(), cfg, init, log)
}

/// `evalExprWithElab stx : TermElabM struct` through the `EvalExpr` instance `ensureEvalExpr`
/// derives for `ty` (`ensure_eval_expr_instance struct`).
pub fn eval_expr_with_elab_derived(
    m: &mut TermM<'_>,
    ty: &'static ConfigTy,
    stx: &Syntax,
) -> R<Obj> {
    super::basic::eval_expr_with_elab(m, &expr_instance(ty), stx)
}
