//! Lean's compiler backend ported to Rust on lean-obj's safe API and lean-types' views, with
//! byte-identical output (PORT-DESIGN.md, spec 019, SAFETY.md tier 3; owner: compiler-ir):
//! `Lean.Compiler.IR` (the IR, its checker and lowering), the impure-phase LCNF passes and C
//! emission (`Lean.Compiler.LCNF.{ToImpure, ExplicitBoxing, ExplicitRC, ResetReuse, ...,
//! EmitC}`), and the compiler's attributes and name mangling (`Lean.Compiler.*`). One Rust file
//! per Lean file, under the Lean file's path. Ported declarations are listed in `ports.txt`;
//! `cargo xtask abi-gen --exports` generates their C entries in `gen/exports.rs` as
//! `lean_obj::export!` invocations.

#![forbid(unsafe_code)]

pub mod compiler {
    pub mod borrowed_annotation;
    pub mod c_simp_attr;
    pub mod closed_term_cache;
    pub mod export_attr;
    pub mod extern_attr;
    pub mod ffi;
    pub mod implemented_by_attr;
    pub mod init_attr;
    pub mod inline_attrs;
    pub mod ir {
        pub mod basic;
    }
    pub mod meta_attr;
    pub mod mod_pkg_ext;
    pub mod name_mangling;
    pub mod never_extract_attr;
    pub mod noncomputable_attr;
    pub mod old;
    pub mod specialize;
}

#[path = "gen/exports.rs"]
pub mod exports;

use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::MessageData;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

/// A closed term of Lean's compiled code whose identity can reach saved data (an attribute's
/// parameter, an IR declaration): one object per site, shared by every call, as the compiled C
/// has one static object per closed term (spec 002 FR16, spec 019 FR2).
#[allow(unused_macros)]
macro_rules! closed {
    ($ty:ty, $init:expr) => {{
        static CELL: std::sync::OnceLock<lean_obj::Shared<$ty>> = std::sync::OnceLock::new();
        CELL.get_or_init(|| lean_obj::Shared::new($init))
            .get()
            .clone()
    }};
}
#[allow(unused_imports)]
pub(crate) use closed;

/// Lean's `panic!`/`unreachable!` in a pure function (`mkPanicMessageWithDecl`): prints
/// `PANIC at {decl} {module}:{line}:{col}: {msg}` as Lean's runtime does, and returns `default`,
/// the value of the result type's `Inhabited` instance.
pub(crate) fn panic_at<T: Value>(
    default: T,
    decl: &str,
    module: &str,
    line: u32,
    col: u32,
    msg: &str,
) -> T {
    lean_calls::init::prelude::panic_core(
        &Inhabited::mk(default),
        lean_obj::LString::new(&format!("PANIC at {decl} {module}:{line}:{col}: {msg}")),
    )
}

/// An `Inhabited` instance argument that the callee never reads (slean-env's attribute lookups
/// take one for the compiled signature's sake).
pub(crate) fn unused_inhabited() -> Inhabited<Obj> {
    Inhabited::mk(Obj::boxed(0))
}

/// `throwError msg` in `CoreM`: the error at the current reference, with CoreM's message context
/// (`addMessageContextPartial`).
pub(crate) fn throw_error<T>(m: &mut CoreM<'_>, msg: MessageData) -> Result<T, Exception> {
    use slean_core::rt::trace::TraceM;
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(
        slean_core::rt::core_m::CoreOps::ref_(m),
        msg,
    ))
}

/// `throwErrorAt ref msg` in `CoreM` (`withRef ref (throwError msg)`).
pub(crate) fn throw_error_at<T>(
    m: &mut CoreM<'_>,
    r: Syntax,
    msg: MessageData,
) -> Result<T, Exception> {
    slean_core::rt::core_m::CoreOps::with_ref(m, r, |m| throw_error(m, msg))
}

/// `Array.binSearch as k lt` (Init/Data/Array/BinSearch.lean, `binSearchAux` with
/// `lo := 0`, `hi := as.size - 1`): the element equivalent to `k` in the sorted `as`.
pub(crate) fn bin_search<'a, T>(as_: &'a [T], k: &T, lt: impl Fn(&T, &T) -> bool) -> Option<&'a T> {
    if as_.is_empty() {
        return None;
    }
    let (mut lo, mut hi) = (0usize, as_.len() - 1);
    loop {
        let m = (lo + hi) / 2;
        let a = &as_[m];
        if lt(a, k) {
            if m + 1 <= hi {
                lo = m + 1;
            } else {
                return None;
            }
        } else if lt(k, a) {
            if m == 0 || m - 1 < lo {
                return None;
            }
            hi = m - 1;
        } else {
            return Some(a);
        }
    }
}

/// `Array.binSearch` over a Lean array of objects, comparing through `key`.
pub(crate) fn bin_search_by<'a, T: Value, K>(
    as_: &'a lean_obj::LArray<T>,
    k: &K,
    key: impl Fn(&T) -> &K,
    lt: impl Fn(&K, &K) -> bool,
) -> Option<&'a T> {
    let n = as_.len();
    if n == 0 {
        return None;
    }
    let (mut lo, mut hi) = (0usize, n - 1);
    loop {
        let m = (lo + hi) / 2;
        let a = as_.get(m).expect("in bounds");
        if lt(key(a), k) {
            if m + 1 <= hi {
                lo = m + 1;
            } else {
                return None;
            }
        } else if lt(k, key(a)) {
            if m == 0 || m - 1 < lo {
                return None;
            }
            hi = m - 1;
        } else {
            return Some(a);
        }
    }
}
