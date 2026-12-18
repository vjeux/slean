//! Port of Lean v4.36.0's `src/Lean/Meta/Canonicalizer.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API: `canon` and its key function `mkKey`, which omega and grind use to
//! identify their atoms up to definitional equality at the transparency `CanonM` carries.
//! `mkKey` caches by pointer only where Lean's `do` block reaches its cache update (an `mdata`
//! node, or a metavariable that instantiation changes): every other case returns early.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use lean_obj::{Obj, Value};
use lean_types::expr_data::ExprDataApi as _;
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::meta::basic::{FunInfoApi as _, ParamInfoApi as _};
use lean_types::lean::meta::canonicalizer::{State, StateApi as _};
use lean_types::monad::MetaCanonM;
use slean_leanobj::statics::mix_hash;
use slean_rt::containers::hash_map::raw;
use slean_rt::containers::key::KeyOps;

type R<T> = MetaResult<T>;

/// `ExprVisited`'s unsafe `BEq`/`Hashable`: the expression's address.
struct PtrOps;

impl KeyOps for PtrOps {
    fn hash(&self, k: &Obj) -> u64 {
        k.addr() as u64
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        a.ptr_eq(b)
    }
}

/// `UInt64` keys (boxed in a polymorphic map): `hash n = n`, equality by value.
struct U64Ops;

fn unbox_u64(o: &Obj) -> u64 {
    lean_types::Boxed::<u64>::cast_ref(o).get()
}

impl KeyOps for U64Ops {
    fn hash(&self, k: &Obj) -> u64 {
        unbox_u64(k)
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        unbox_u64(a) == unbox_u64(b)
    }
}

fn boxed_u64(v: u64) -> Obj {
    lean_types::Boxed::new(v).into_obj()
}

fn cache_get(m: &MetaCanonM<'_>, e: &Expr) -> Option<u64> {
    m.inner().with_state(|s| {
        raw::find_entry(&PtrOps, s.cache().as_obj(), e.as_obj()).map(|(_, v)| unbox_u64(v))
    })
}

fn cache_insert(m: &mut MetaCanonM<'_>, e: &Expr, key: u64) {
    m.inner_mut().state().update(|s| {
        let (cache, keys) = take_state(s);
        let cache = raw::insert(&PtrOps, cache, e.clone().into_obj(), boxed_u64(key), true);
        State::mk(Value::from_obj(cache), Value::from_obj(keys))
    });
}

fn keys_get(m: &MetaCanonM<'_>, k: u64) -> Option<Vec<Expr>> {
    m.inner().with_state(|s| {
        raw::find_entry(&U64Ops, s.key_to_exprs().as_obj(), &boxed_u64(k))
            .map(|(_, v)| List::<Expr>::cast_ref(v).iter().cloned().collect())
    })
}

fn keys_insert(m: &mut MetaCanonM<'_>, k: u64, es: Vec<Expr>) {
    m.inner_mut().state().update(|s| {
        let (cache, keys) = take_state(s);
        let l = es
            .into_iter()
            .rev()
            .fold(List::nil(), |l, e| List::cons(e, l));
        let keys = raw::insert(&U64Ops, keys, boxed_u64(k), l.into_obj(), true);
        State::mk(Value::from_obj(cache), Value::from_obj(keys))
    });
}

/// The state's two maps, moved out (in place when the state is exclusive).
fn take_state(s: State) -> (Obj, Obj) {
    let mut o = s.into_obj();
    match o.make_mut() {
        Some(mut c) => (c.take(0), c.take(1)),
        None => {
            let s = State::from_obj(o);
            (
                s.cache().clone().into_obj(),
                s.key_to_exprs().clone().into_obj(),
            )
        }
    }
}

fn meta<'m, 'a>(m: &'m mut MetaCanonM<'a>) -> &'m mut crate::meta::basic::MetaM<'a> {
    m.inner_mut().inner_mut()
}

/// `mkKey e`.
pub fn mk_key(m: &mut MetaCanonM<'_>, e: &Expr) -> R<u64> {
    if let Some(h) = cache_get(m, e) {
        return Ok(h);
    }
    let key = match e.view() {
        ExprView::Sort { .. }
        | ExprView::Fvar { .. }
        | ExprView::Bvar { .. }
        | ExprView::Lit { .. } => {
            return Ok(e.hash());
        }
        ExprView::Const { decl_name, .. } => {
            return Ok(slean_rt::containers::Key::key_hash(decl_name));
        }
        ExprView::Mvar { .. } => {
            let e_new = meta(m).instantiate_mvars(e.clone());
            if slean_leanobj::expr_eq::expr_eqv(&e_new, e) {
                return Ok(e.hash());
            }
            mk_key(m, &e_new)?
        }
        ExprView::Mdata { expr, .. } => {
            let a = expr.clone();
            mk_key(m, &a)?
        }
        ExprView::App { .. } => {
            let f = e.get_app_fn().clone();
            if f.is_mvar() {
                let e_new = meta(m).instantiate_mvars(e.clone());
                if !slean_leanobj::expr_eq::expr_eqv(&e_new, e) {
                    return mk_key(m, &e_new);
                }
            }
            let info = if crate::data::vocab::expr::has_loose_bvars(&f) {
                None
            } else {
                Some(crate::meta::fun_info::get_fun_info(meta(m), &f, None)?)
            };
            let mut k = mk_key(m, &f)?;
            let args = e.get_app_args();
            for (i, arg) in args.iter().enumerate() {
                let explicit_non_prop = match &info {
                    Some(info) if i < info.param_info().len() => {
                        let p = info.param_info().get(i).expect("in bounds");
                        Some(p.binder_info() == BinderInfo::Default && !p.is_prop())
                    }
                    _ => None,
                };
                match explicit_non_prop {
                    Some(true) | None => {
                        let ka = mk_key(m, arg)?;
                        k = mix_hash(k, ka);
                    }
                    Some(false) => {}
                }
            }
            return Ok(k);
        }
        ExprView::Lam {
            binder_type, body, ..
        }
        | ExprView::ForallE {
            binder_type, body, ..
        } => {
            let (t, b) = (binder_type.clone(), body.clone());
            let kt = mk_key(m, &t)?;
            let kb = mk_key(m, &b)?;
            return Ok(mix_hash(kt, kb));
        }
        ExprView::LetE { value, body, .. } => {
            let (v, b) = (value.clone(), body.clone());
            let kv = mk_key(m, &v)?;
            let kb = mk_key(m, &b)?;
            return Ok(mix_hash(kv, kb));
        }
        ExprView::Proj { idx, r#struct, .. } => {
            let i = idx
                .to_u64()
                .unwrap_or_else(|| idx.limbs().and_then(|l| l.first().copied()).unwrap_or(0));
            let s = r#struct.clone();
            let ks = mk_key(m, &s)?;
            return Ok(mix_hash(i, ks));
        }
    };
    cache_insert(m, e, key);
    Ok(key)
}

/// `canon e`.
pub fn canon(m: &mut MetaCanonM<'_>, e: &Expr) -> R<Expr> {
    let k = mk_key(m, e)?;
    if let Some(es) = keys_get(m, k) {
        let mode = TransparencyMode::from_repr(m.val());
        let found = meta(m).with_transparency(mode, |m| -> R<Option<Expr>> {
            for e2 in &es {
                if m.is_def_eq(e.clone(), e2.clone())? {
                    return Ok(Some(e2.clone()));
                }
            }
            Ok(None)
        })?;
        if let Some(e2) = found {
            return Ok(e2);
        }
        let mut l = vec![e.clone()];
        l.extend(es);
        keys_insert(m, k, l);
        Ok(e.clone())
    } else {
        keys_insert(m, k, vec![e.clone()]);
        Ok(e.clone())
    }
}

/// The compiled entries.

/// `CanonM.run' x transparency s`: `x transparency` run over a fresh `IO.Ref` holding `s`
/// (`StateRefT'.run'`), the state dropped.
pub fn canon_m_run_prime(
    m: &mut crate::meta::basic::MetaM<'_>,
    x: Obj,
    transparency: u8,
    s: Obj,
) -> R<Obj> {
    let r: lean_types::init::system::st::Ref<Obj, Obj> =
        lean_types::externs::init::system::st::prim_mk_ref(s);
    lean_obj::closure::Closure::from_obj(x)
        .call(m, vec![Obj::boxed(transparency as usize), r.into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}
pub mod exports {

    /// `instance : Inhabited State where default := {}`: the one-field class is the empty state
    /// (both maps `∅`: `Std.HashMap.Raw.empty`, the key type immaterial for an empty map).
    #[lean_obj::lean_export(
        "Lean.Meta.Canonicalizer.instInhabitedState",
        module = "Lean.Meta.Canonicalizer"
    )]
    pub fn inst_inhabited_state() -> State {
        use slean_rt::containers::HashMapExt as _;
        let empty = || {
            lean_obj::Value::into_obj(lean_types::lean_std::data::hash_map::basic::HashMap::<
                lean_types::init::prelude::Name,
                lean_obj::Obj,
            >::empty())
        };
        State::mk(
            lean_obj::Value::from_obj(empty()),
            lean_obj::Value::from_obj(empty()),
        )
    }

    /// `unsafe instance : BEq ExprVisited`'s `beq` (`instBEqExprVisited._lam_0`):
    /// `ptrAddrUnsafe a == ptrAddrUnsafe b` (`ExprVisited` is unboxed to its expression).
    #[lean_obj::lean_export("Lean.Meta.Canonicalizer.instBEqExprVisited._lam_0", boxed)]
    pub fn expr_visited_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> u8 {
        (a.addr() == b.addr()) as u8
    }

    /// `unsafe instance : Hashable ExprVisited`'s `hash` (`instHashableExprVisited._lam_0`):
    /// `USize.toUInt64 (ptrAddrUnsafe a)`.
    #[lean_obj::lean_export("Lean.Meta.Canonicalizer.instHashableExprVisited._lam_0", boxed)]
    pub fn expr_visited_hash(a: &lean_obj::Obj) -> u64 {
        a.addr() as u64
    }

    lean_obj::import! {
        // The instances' functions (Rust exports once switched on), as the instances' closures.
        pap fn expr_visited_beq_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Canonicalizer_instBEqExprVisited___lam__0___boxed" / 2;
        pap fn expr_visited_hash_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_Canonicalizer_instHashableExprVisited___lam__0___boxed" / 1;
    }

    /// `instBEqExprVisited`: `⟨beq⟩`.
    #[lean_obj::lean_export(
        "Lean.Meta.Canonicalizer.instBEqExprVisited",
        module = "Lean.Meta.Canonicalizer"
    )]
    pub fn inst_beq_expr_visited() -> lean_obj::Obj {
        lean_obj::Value::into_obj(expr_visited_beq_pap())
    }

    /// `instHashableExprVisited`: `⟨hash⟩`.
    #[lean_obj::lean_export(
        "Lean.Meta.Canonicalizer.instHashableExprVisited",
        module = "Lean.Meta.Canonicalizer"
    )]
    pub fn inst_hashable_expr_visited() -> lean_obj::Obj {
        lean_obj::Value::into_obj(expr_visited_hash_pap())
    }

    /// `CanonM.run' x transparency s`.
    #[lean_obj::lean_export("Lean.Meta.Canonicalizer.CanonM.run'", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, void), red_arg_boxed, repr(x2 = u8))]
    pub fn canon_m_run_prime(
        m: &mut crate::meta::basic::MetaM<'_>,
        x: Obj,
        transparency: TransparencyMode,
        s: State,
    ) -> R<Obj> {
        super::canon_m_run_prime(m, x, transparency as u8, s.into_obj())
    }
    use super::*;

    #[lean_obj::lean_export(
        "_private.Lean.Meta.Canonicalizer.0.Lean.Meta.Canonicalizer.mkKey",
        boxed
    )]
    pub fn mk_key(m: &mut MetaCanonM<'_>, e: Expr) -> R<u64> {
        super::mk_key(m, &e)
    }
    #[lean_obj::lean_export("Lean.Meta.Canonicalizer.canon", boxed)]
    pub fn canon(m: &mut MetaCanonM<'_>, e: Expr) -> R<Expr> {
        super::canon(m, &e)
    }
}

/// `mkKey._boxed_const_1` (v4.33.1, Lean/Meta/Canonicalizer.lean): `1723`, `Name.anonymous`'s
/// hash (the key of a constant named `.anonymous`), boxed. v4.33.1 computes it with
/// `UInt64.ofNatLT 1723` (`mkKey._closed_2`), so it is a computed constant of the module's
/// initializer.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Canonicalizer.0.Lean.Meta.Canonicalizer.mkKey._boxed_const_1",
    module = "Lean.Meta.Canonicalizer"
)]
pub fn mk_key_boxed_const_1() -> lean_obj::Obj {
    use lean_types::containers::BoxedApi as _;
    lean_obj::Value::into_obj(lean_types::Boxed::<u64>::new(1723))
}
