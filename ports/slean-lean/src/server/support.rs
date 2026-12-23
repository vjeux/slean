//! Helpers the server's ports share (not a Lean module): building names, reading options the
//! way `Lean.Option.get` does, and running `IO` action closures.

use lean_obj::closure::{Closure, decode_est_out};
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::Options;
use lean_types::prelude::*;

pub use crate::core::rt::names::name;

/// `opts.get name defValue` at `Bool` (`Lean.Option.get` of a `Bool` option).
pub fn get_bool(opts: &Options, n: &Name, def: bool) -> bool {
    match crate::data::data::options::find_q(opts, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => v,
            _ => def,
        },
        None => def,
    }
}

/// The world token an `IO` action is applied to.
pub fn world() -> Obj {
    Obj::boxed(0)
}

/// Runs the `IO`/`EIO` action closure `f` on `args`: its result or its exception.
pub fn run_io(f: &Obj, mut args: Vec<Obj>) -> Result<Obj, Obj> {
    args.push(world());
    decode_est_out(Closure::from_obj(f.clone()).into_apply(args))
}

/// Runs the `BaseIO` action closure `f` on `args`: its result (a `BaseIO` closure returns its
/// value itself).
pub fn run_base_io(f: &Obj, mut args: Vec<Obj>) -> Obj {
    args.push(world());
    Closure::from_obj(f.clone()).into_apply(args)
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
    use slean_rt::containers::persistent_array::PersistentArrayExt;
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
    use crate::meta::basic::MetaOps;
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
    crate::data::vocab::message_format::string_to_message_data_port(LString::new(s))
}

/// `toString n` of a name (`Name.toString n`, escaped).
pub fn name_to_string(n: &Name) -> LString {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
}

/// `decl.type` of a local declaration.
pub fn decl_type(d: &lean_types::lean::local_context::LocalDecl) -> lean_types::lean::expr::Expr {
    use lean_types::lean::local_context::LocalDeclView;
    match d.view() {
        LocalDeclView::Cdecl { r#type, .. } | LocalDeclView::Ldecl { r#type, .. } => r#type.clone(),
        _ => unreachable!(),
    }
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
