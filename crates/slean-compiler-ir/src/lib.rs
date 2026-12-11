//! Lean's compiler backend ported to Rust on lean-obj's safe API and lean-types' views, with
//! byte-identical output (PORT-DESIGN.md, spec 019, SAFETY.md tier 3; owner: compiler-ir):
//! `Lean.Compiler.IR` (the IR, its checker and lowering), the impure-phase LCNF passes and C
//! emission (`Lean.Compiler.LCNF.{ToImpure, ExplicitBoxing, ExplicitRC, ResetReuse, ...,
//! EmitC}`), and the compiler's attributes and name mangling (`Lean.Compiler.*`). One Rust file
//! per Lean file, under the Lean file's path. Ported declarations are listed in `ports.txt`;
//! `cargo xtask abi-gen --exports` generates their C entries in `gen/exports.rs` as
//! `lean_obj::export!` invocations.

#![forbid(unsafe_code)]

/// The exported functions of the derived instances (`cargo xtask abi-gen --safe`, spec 002 FR17).
#[path = "gen/derived.rs"]
pub mod derived;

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
        pub mod checker;
        pub mod compiler_m;
        pub mod emit_util;
        pub mod format;
        pub mod llvm_bindings;
        pub mod meta;
        pub mod norm_ids;
        pub mod sorry;
        pub mod to_ir;
        pub mod to_ir_type;
        pub mod unbox_result;
    }
    /// `Lean.Compiler.IR` (the root module of `Lean/Compiler/IR/`).
    #[path = "ir_root.rs"]
    pub mod ir_root;
    pub mod lcnf {
        pub mod coalesce_rc;
        pub mod emit_c;
        pub mod emit_util;
        pub mod expand_reset_reuse;
        pub mod explicit_boxing;
        pub mod explicit_rc;
        pub mod infer_borrow;
        pub mod propagate_borrow;
        pub mod reset_reuse;
        pub mod simple_ground_expr;
        pub mod to_impure;
        pub mod to_impure_type;
    }
    pub mod meta_attr;
    pub mod mod_pkg_ext;
    pub mod name_demangling;
    pub mod name_mangling;
    pub mod never_extract_attr;
    pub mod noncomputable_attr;
    pub mod old;
    pub mod options;
    pub mod specialize;
}

pub(crate) mod lcnf_m;

#[path = "gen/exports.rs"]
pub mod exports;

use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name, Syntax};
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

/// `Array.qsort as lt` (Init/Data/Array/QSort/Basic.lean): Lean's in-place quicksort, with its
/// median-of-three pivot and partition, so that elements `lt` does not order end up where Lean's
/// put them.
pub(crate) fn qsort<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool) {
    if v.is_empty() {
        return;
    }
    let hi = v.len() - 1;
    qsort_sort(v, lt, 0, hi);
}

/// `Array.qpartition`: the pivot's final index.
fn qpartition<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool, lo: usize, hi: usize) -> usize {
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
    // The pivot stays at `hi` during the loop: every swap is below it.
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

/// `Array.qsort.sort`.
fn qsort_sort<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool, lo: usize, hi: usize) {
    if lo < hi {
        let mid = qpartition(v, lt, lo, hi);
        if mid >= hi {
            return;
        }
        qsort_sort(v, lt, lo, mid);
        qsort_sort(v, lt, mid + 1, hi);
    }
}

/// The panic of `HashMap.get!` on a missing key (`AssocList.get!`), returning `default`.
pub(crate) fn hash_map_get_bang_missing<T>(default: T) -> T {
    panic_at(
        Obj::boxed(0),
        "Std.DHashMap.Internal.AssocList.get!",
        "Std.Data.DHashMap.Internal.AssocList.Basic",
        163,
        11,
        "key is not present in hash table",
    );
    default
}

/// The runtime's out-of-bounds panic of `a[i]!` (`lean_array_get_panic`), returning `default`.
pub(crate) fn array_get_bang_out_of_bounds<T>(default: T) -> T {
    lean_calls::init::prelude::panic_core(
        &Inhabited::mk(Obj::boxed(0)),
        lean_obj::LString::new("Error: index out of bounds"),
    );
    default
}

/// The runtime's out-of-bounds panic of `a.set! i v` (`lean_array_set_panic`; the array is
/// unchanged).
pub(crate) fn array_set_bang_out_of_bounds() {
    array_get_bang_out_of_bounds(());
}

/// The name of a hygienic declaration of `module`, as `builtin_initialize` declares its `initFn`
/// (`decl_name%` inside its body): `_private.<module>.0.<name>._@.<module>.<ctx>._hygCtx._hyg.<hyg>`.
pub(crate) fn hygienic_private_name(module: &[&str], name: &[&str], ctx: u64, hyg: u64) -> Name {
    use lean_obj::{LString, Nat};
    let mut n = Name::str(Name::anonymous(), LString::new("_private"));
    for p in module {
        n = Name::str(n, LString::new(p));
    }
    n = Name::num(n, Nat::from_u64(0));
    for p in name {
        n = Name::str(n, LString::new(p));
    }
    n = Name::str(n, LString::new("_@"));
    for p in module {
        n = Name::str(n, LString::new(p));
    }
    n = Name::num(n, Nat::from_u64(ctx));
    n = Name::str(n, LString::new("_hygCtx"));
    n = Name::str(n, LString::new("_hyg"));
    shared(Name::num(n, Nat::from_u64(hyg)))
}

/// A `builtin_initialize registerTraceClass `<class> (inherited := …)` block's `initFn`: `ref :=
/// decl_name%`, the `initFn`'s own name (`hygienic_private_name`).
pub(crate) fn register_trace_class_init(
    module: &[&str],
    namespace: &[&str],
    ctx: u64,
    class: &[&str],
    inherited: bool,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let mut name = namespace.to_vec();
    name.push("initFn");
    let r = hygienic_private_name(module, &name, ctx, 2);
    lean_calls::lean::util::trace::register_trace_class(
        shared(slean_core::rt::names::name(class)),
        inherited,
        r,
    )
}

/// The value with its object graph multi-threaded (`lean_obj::Shared`). An `initFn` passes such
/// values to registrations that keep them in global registries every thread reads, as the
/// originals' closed terms (persistent objects) are; a fresh object's non-atomic counts would
/// race there.
pub(crate) fn shared<T: lean_obj::Value>(v: T) -> T {
    lean_obj::Shared::new(v).into_inner()
}

/// `by exact decl_name%`, the tactic block of a `(ref : Name := by exact decl_name%)`
/// auto-parameter, as the compiled `_auto_N` constants hold it (`SourceInfo.none` throughout).
pub(crate) fn decl_name_auto_param() -> lean_types::init::prelude::Syntax {
    use lean_obj::{LArray, LString};
    use lean_types::init::prelude::{SourceInfo, SourceInfoApi as _, Syntax, SyntaxApi as _};
    static SYNTAX: lean_obj::LeanLazy<Syntax> = lean_obj::LeanLazy::new(|| {
        let n = |parts: &[&str]| slean_core::rt::names::name(parts);
        let node = |kind: lean_types::init::prelude::Name, args: Vec<Syntax>| {
            Syntax::node(SourceInfo::none(), kind, LArray::from_vec(args))
        };
        let atom = |s: &str| Syntax::atom(SourceInfo::none(), LString::new(s));
        let decl_name = node(
            n(&["Lean", "Parser", "Term", "declName"]),
            vec![atom("decl_name%")],
        );
        let exact = node(
            n(&["Lean", "Parser", "Tactic", "exact"]),
            vec![atom("exact"), decl_name],
        );
        let null = node(n(&["null"]), vec![exact]);
        let seq1 = node(
            n(&["Lean", "Parser", "Tactic", "tacticSeq1Indented"]),
            vec![null],
        );
        node(n(&["Lean", "Parser", "Tactic", "tacticSeq"]), vec![seq1])
    });
    SYNTAX.get().clone()
}

#[path = "gen/constants.rs"]
pub mod gen_constants;
