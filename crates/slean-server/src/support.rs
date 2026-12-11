//! Helpers the server's ports share (not a Lean module): building names, reading options the
//! way `Lean.Option.get` does, and running `IO` action closures.

use lean_calls::lean::data::options as options_calls;
use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::Options;
use lean_types::prelude::*;

/// The hierarchical name `a.b.c` of the components `["a", "b", "c"]`.
pub fn name(parts: &[&str]) -> Name {
    parts
        .iter()
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}

/// `opts.get name defValue` at `Bool` (`Lean.Option.get` of a `Bool` option).
pub fn get_bool(opts: &Options, n: &Name, def: bool) -> bool {
    match options_calls::find_q(opts, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => v,
            _ => def,
        },
        None => def,
    }
}

/// `opts.get name defValue` at `Nat`.
pub fn get_nat(opts: &Options, n: &Name, def: &Nat) -> Nat {
    match options_calls::find_q(opts, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfNat { v } => v.clone(),
            _ => def.clone(),
        },
        None => def.clone(),
    }
}

/// The world token an `IO` action is applied to.
pub fn world() -> Obj {
    Obj::boxed(0)
}

/// Runs the `IO`/`EIO` action closure `f` on `args`: its result or its exception.
pub fn run_io(f: &Obj, mut args: Vec<Obj>) -> Result<Obj, Obj> {
    args.push(world());
    decode_est_out(Closure::from_obj(f.clone()).apply(args))
}

/// Runs the `BaseIO` action closure `f` on `args`: its result (a `BaseIO` closure returns its
/// value itself).
pub fn run_base_io(f: &Obj, mut args: Vec<Obj>) -> Obj {
    args.push(world());
    Closure::from_obj(f.clone()).apply(args)
}

/// The `Bool` a Lean predicate's result is.
pub fn to_bool(o: &Obj) -> bool {
    o.unbox() == Some(1)
}

/// A boxed `Bool`.
pub fn of_bool(b: bool) -> Obj {
    Obj::boxed(usize::from(b))
}

/// The one argument of a closure call.
pub fn arg1(args: Vec<Obj>) -> Obj {
    args.into_iter().next().expect("one argument")
}

/// The two arguments of a closure call.
pub fn arg2(args: Vec<Obj>) -> (Obj, Obj) {
    let mut a = args.into_iter();
    (
        a.next().expect("two arguments"),
        a.next().expect("two arguments"),
    )
}

#[allow(dead_code)]
fn _value<T: Value>(_: T) {}

/// The declarations of `lctx` in order (`for decl in lctx`: `lctx.decls`, the `none`s of
/// deleted ones skipped).
pub fn lctx_decls(
    lctx: &lean_types::lean::local_context::LocalContext,
) -> Vec<lean_types::lean::local_context::LocalDecl> {
    use lean_containers::persistent_array::PersistentArrayExt;
    lctx.decls().foldl(Vec::new(), |mut acc, d| {
        if let Some(d) = d.get() {
            acc.push(d.clone());
        }
        acc
    })
}

/// `Elab.CommandContextInfo.save` in `MetaM` (the file map is `Core.Context`'s).
pub fn save_command_context_info(
    m: &lean_types::monad::MetaM<'_>,
) -> lean_types::lean::elab::info_tree::types::CommandContextInfo {
    use slean_meta::basic::MetaOps;
    let cold = m.core().ctx().to_cold();
    let ngen = m.core().with_state(|s| s.ngen().clone());
    lean_types::lean::elab::info_tree::types::CommandContextInfo::mk(
        m.env(),
        lean_types::Option::none(),
        cold.file_map().clone(),
        m.mctx(),
        m.options().clone(),
        cold.curr_namespace().clone(),
        cold.open_decls().clone(),
        ngen,
    )
}

/// `stringToMessageData s`.
pub fn msg(s: &str) -> lean_types::lean::message::MessageData {
    lean_calls::lean::message::string_to_message_data(LString::new(s))
}

/// `toString n` of a name (`Name.toString n`, escaped).
pub fn name_to_string(n: &Name) -> LString {
    lean_calls::init::data::to_string::name::to_string(n.clone(), true)
}

/// `decl.type` of a local declaration.
pub fn decl_type(d: &lean_types::lean::local_context::LocalDecl) -> lean_types::lean::expr::Expr {
    use lean_types::lean::local_context::LocalDeclView;
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
        _ => unreachable!(),
    }
}

/// `Array.qsort as lt` (`Init/Data/Array/QSort/Basic.lean`): Lean's in-place quicksort, so that
/// elements `lt` does not order end up where compiled Lean puts them.
pub fn qsort<T>(v: &mut [T], lt: &mut impl FnMut(&T, &T) -> bool) {
    if v.is_empty() {
        return;
    }
    let hi = v.len() - 1;
    qsort_sort(v, lt, 0, hi);
}

fn qsort_sort<T>(v: &mut [T], lt: &mut impl FnMut(&T, &T) -> bool, lo: usize, hi: usize) {
    if lo < hi {
        let mid = qpartition(v, lt, lo, hi);
        if mid >= hi {
            return;
        }
        qsort_sort(v, lt, lo, mid);
        qsort_sort(v, lt, mid + 1, hi);
    }
}

/// `Array.qpartition`: median-of-three pivot moved to `hi`, then Lomuto partitioning.
fn qpartition<T>(v: &mut [T], lt: &mut impl FnMut(&T, &T) -> bool, lo: usize, hi: usize) -> usize {
    let mid = (lo + hi) / 2;
    if lt(&v[mid], &v[lo]) {
        v.swap(lo, mid);
    }
    if lt(&v[hi], &v[lo]) {
        v.swap(lo, hi);
    }
    if lt(&v[mid], &v[hi]) {
        v.swap(mid, hi);
    }
    let mut i = lo;
    for k in lo..hi {
        if lt(&v[k], &v[hi]) {
            v.swap(i, k);
            i += 1;
        }
    }
    v.swap(i, hi);
    i
}

/// `List.mergeSort xs le` (`Init/Data/List/Sort/Basic.lean`): the halves split at
/// `(n + 1) / 2`, merged taking the left element when `le left right`; with a strict comparator
/// this is where compiled Lean puts equal elements.
pub fn merge_sort<T: Clone>(v: &[T], le: &mut impl FnMut(&T, &T) -> bool) -> Vec<T> {
    if v.len() <= 1 {
        return v.to_vec();
    }
    let mid = v.len().div_ceil(2);
    let l = merge_sort(&v[..mid], le);
    let r = merge_sort(&v[mid..], le);
    let mut out = Vec::with_capacity(v.len());
    let (mut i, mut j) = (0, 0);
    while i < l.len() && j < r.len() {
        if le(&l[i], &r[j]) {
            out.push(l[i].clone());
            i += 1;
        } else {
            out.push(r[j].clone());
            j += 1;
        }
    }
    out.extend_from_slice(&l[i..]);
    out.extend_from_slice(&r[j..]);
    out
}

/// An `RpcEncodable` instance from its encoder and decoder closures (`RpcEncodable.mk`).
pub fn rpc_encodable<T: lean_obj::Value>(
    enc: lean_obj::closure::Closure,
    dec: lean_obj::closure::Closure,
) -> lean_types::lean::server::rpc::basic::RpcEncodable<T> {
    use lean_obj::Value as _;
    use lean_types::lean::server::rpc::basic::{RpcEncodable, RpcEncodableApi as _};
    RpcEncodable::mk(enc.into_obj(), dec.into_obj())
}

/// `Closure::from_fn` with the `Send + Sync` bound that lean-obj's `from_fn` will get (elab-do's
/// tier-1 fix). A Rust closure crosses threads inside its Lean closure object, and
/// `lean_mark_mt` cannot see what the Rust closure captures, so every Lean value it captures must
/// be a `lean_obj::Shared` (marked multi-threaded when captured).
pub fn closure_fn(
    arity: usize,
    f: impl Fn(Vec<lean_obj::Obj>) -> lean_obj::Obj + Send + Sync + 'static,
) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_fn(arity, f)
}

/// `Closure::from_monadic_fn` with the `Send + Sync` bound (see [`closure_fn`]).
pub fn closure_monadic_fn<M: lean_obj::closure::MonadFamily>(
    arity: usize,
    f: impl Fn(&mut M::Handle<'_>, Vec<lean_obj::Obj>) -> Result<lean_obj::Obj, lean_obj::Obj>
    + Send
    + Sync
    + 'static,
) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_monadic_fn::<M>(arity, f)
}
