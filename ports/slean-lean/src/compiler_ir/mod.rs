//! Lean's compiler backend ported to Rust on lean-obj's safe API and lean-types' views, with
//! byte-identical output (spec 023, SAFETY.md tier 3; owner: compiler-ir):
//! `Lean.Compiler.IR` (the IR, its checker and lowering), the impure-phase LCNF passes and C
//! emission (`Lean.Compiler.LCNF.{ToImpure, ExplicitBoxing, ExplicitRC, ResetReuse, ...,
//! EmitC}`), and the compiler's attributes and name mangling (`Lean.Compiler.*`). One Rust file
//! per Lean file, under the Lean file's path. Each ported declaration's C entry is its function's
//! `#[lean_export]` attribute (spec 016).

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
    /// `Lean.Compiler.LCNF.PublicDeclsExt` (IR's port), below IR.CompilerM, which reads it.
    pub mod lcnf {
        pub mod public_decls_ext;
    }
    pub mod main_startup;
    pub mod ir {
        pub mod basic;
        pub mod checker;
        pub mod compiler_m;
        pub mod emit_util;
        pub mod format;
        pub mod llvm_bindings;
        pub mod llvm_natives;
        pub mod meta;
        pub mod norm_ids;
        pub mod sorry;
        pub mod unbox_result;
    }
    pub mod attrs_startup;
    /// `Lean.Compiler.IR` (the root module of `Lean/Compiler/IR/`).
    #[path = "ir_root.rs"]
    pub mod ir_root;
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

use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi};

/// A closed term of Lean's compiled code whose identity can reach saved data (an attribute's
/// parameter, an IR declaration): one object per site, shared by every call, as the compiled C
/// has one static object per closed term (spec 002 FR16, spec 023 FR70).
#[allow(unused_macros)]
macro_rules! closed {
    ($ty:ty, $init:expr) => {{
        static CELL: crate::sync::OnceLock<lean_obj::Shared<$ty>> = crate::sync::OnceLock::new();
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
pub fn panic_at<T: Value>(
    default: T,
    decl: &str,
    module: &str,
    line: u32,
    col: u32,
    msg: &str,
) -> T {
    lean_types::externs::init::prelude::panic_core(
        &Inhabited::mk(default),
        lean_obj::LString::new(&format!("PANIC at {decl} {module}:{line}:{col}: {msg}")),
    )
}

/// An `Inhabited` instance argument that the callee never reads (slean-env's attribute lookups
/// take one for the compiled signature's sake).
pub(crate) fn unused_inhabited() -> Inhabited<Obj> {
    Inhabited::mk(Obj::boxed(0))
}

/// `throwError msg` / `throwErrorAt ref msg`: slean-core's, for any `TraceM` (spec 023 FR23; in
/// `CompilerM` through slean-compiler's `lcnf::impure::lcnf_m::CompilerTrace`).
pub(crate) use crate::core::rt::monad_env::{throw_error, throw_error_at};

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
pub fn qsort<T>(v: &mut [T], lt: &impl Fn(&T, &T) -> bool) {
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
pub fn hash_map_get_bang_missing<T>(default: T) -> T {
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

/// The panic of `Option.get!` on `none`, returning `default`.
pub fn option_get_bang_none<T>(default: T) -> T {
    panic_at(
        Obj::boxed(0),
        "Option.get!",
        "Init.Data.Option.BasicAux",
        22,
        14,
        "value is none",
    );
    default
}

/// The panic of `TreeMap.get!` on a missing key (`DTreeMap.Internal.Impl.Const.get!`: `FVarIdMap`,
/// `NameMap`), returning `default` (spec 001 FR11).
pub fn tree_map_get_bang_missing<T>(default: T) -> T {
    panic_at(
        Obj::boxed(0),
        "Std.DTreeMap.Internal.Impl.Const.get!",
        "Std.Data.DTreeMap.Internal.Queries",
        227,
        13,
        "Key is not present in map",
    );
    default
}

/// `new.take (new.length - old.length)`: the entries an environment extension's `replay?` treats
/// as added after `old` (Lean v4.35.0's replays of `ClosedTermCache`, `SimpleGroundExpr`,
/// `CompilerM`'s caches and `PublicDeclsExt` write it inline).
pub fn list_take_length_diff<T: Value>(
    new: &lean_types::List<T>,
    old: &lean_types::List<T>,
) -> lean_types::List<T> {
    use lean_types::ListApi as _;
    let n = new.len().saturating_sub(old.len());
    lean_types::List::from_vec(new.iter().take(n).cloned().collect())
}

/// The runtime's out-of-bounds panic of `a[i]!` (`lean_array_get_panic`), returning `default`.
pub fn array_get_bang_out_of_bounds<T>(default: T) -> T {
    lean_types::externs::init::prelude::panic_core(
        &Inhabited::mk(Obj::boxed(0)),
        lean_obj::LString::new("Error: index out of bounds"),
    );
    default
}

/// The runtime's out-of-bounds panic of `a.set! i v` (`lean_array_set_panic`; the array is
/// unchanged).
pub fn array_set_bang_out_of_bounds() {
    array_get_bang_out_of_bounds(());
}

/// The name of a hygienic `initFn` (slean-core's, multi-threaded).
pub(crate) use crate::core::rt::names::hygienic_private_name;

/// The value with its object graph multi-threaded (`lean_obj::Shared`). An `initFn` passes such
/// values to registrations that keep them in global registries every thread reads, as the
/// originals' closed terms (persistent objects) are; a fresh object's non-atomic counts would
/// race there.
pub fn shared<T: lean_obj::Value>(v: T) -> T {
    lean_obj::Shared::new(v).into_inner()
}

/// The same Lean object at another of its Rust types: a typed value passed to, or returned by, a
/// Rust port that takes the `Obj`-parameterized form (`ParametricAttribute<Obj>` for a
/// `ParametricAttribute<Name>`).
pub(crate) fn recast<A: lean_obj::Value, B: lean_obj::Value>(a: A) -> B {
    B::from_obj(a.into_obj())
}

/// [`recast`] of a borrowed value.
pub(crate) fn recast_ref<A: lean_obj::Value, B: lean_obj::Value>(a: &A) -> &B {
    B::cast_ref(a.as_obj())
}

/// `by exact decl_name%`, the tactic block of a `(ref : Name := by exact decl_name%)`
/// auto-parameter (slean-core's shared constant).
pub(crate) fn decl_name_auto_param() -> lean_types::init::prelude::Syntax {
    crate::core::rt::names::decl_name_auto_param()
}
