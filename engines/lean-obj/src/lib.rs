//! The tier-1 core of SAFETY.md: the only place outside the runtime where Lean objects are
//! touched through raw pointers. Everything built on it (generated views, ported modules) is
//! safe Rust under `#![forbid(unsafe_code)]`.
//!
//! - [`Obj`]: an owned reference to a Lean object or boxed scalar (`Clone` retains, `Drop`
//!   releases); `&Obj` is borrowed. Raw pointers never leave this crate except through the
//!   hidden, `unsafe` doors of [`ffi`], which only the tier-2 macros use.
//! - [`Lean<K>`]: an owned typed handle, `K` a marker type implementing [`Kind`] (generated per
//!   Lean type). `view()` destructures through the kind, which checks the object's shape
//!   ([`Obj::ctor`]: scalar vs object, object kind, tag, field counts and scalar size) before
//!   handing out borrowed typed fields. Data of the wrong type with the same shape reads as
//!   wrong data, never as memory corruption.
//! - Construction takes owned values only ([`Obj::new_ctor`]); updates go through
//!   [`Obj::make_mut`] (in place when exclusive, a copy otherwise: Lean's reset/reuse).
//! - [`LeanStatic`]: the global compiled C reads by symbol, set once in initialization order and
//!   read as `&T`.
//! - Typed values: [`LArray`], [`LString`], [`Nat`].
//! - Identity: [`Obj::ptr_eq`], [`Obj::addr`]; a shape-checked [`Obj::downcast`] replaces
//!   `unsafeCast`.
//! - Monad handles, state guards and exceptions ([`monad`], [`except`]) and safe closures
//!   ([`closure`]): elaborator core's part.
//!
//! Rules for this crate: every `unsafe` block has a `SAFETY:` comment stating the invariant it
//! relies on; the count of `unsafe` blocks only grows with review (`cargo xtask unsafe-report
//! lean-obj`).

#![deny(unsafe_op_in_unsafe_fn)]
#![warn(clippy::undocumented_unsafe_blocks)]

// The glue macros' expansions name this crate by its absolute path, from inside it too.
extern crate self as lean_obj;

/// The C entries of a swapped module (tier-2 glue; syntax by IR, spec 016).
pub use lean_obj_macros::export;
/// Calls into compiled Lean (tier-2 glue; syntax by IR, spec 016).
pub use lean_obj_macros::import;
/// A ported declaration's C entries, declared on its Rust function (spec 016).
pub use lean_obj_macros::lean_export;
/// The module initializers of a crate's swapped modules, as one table (spec 016).
pub use lean_obj_macros::lean_module_init;
/// The non-function lines of a crate's port list: swapped modules, owned modules, unreferenced
/// declarations (spec 016).
pub use lean_obj_macros::lean_ports;
pub use lean_obj_macros::{
    builtin_category_parenthesizer, builtin_cbv_simproc, builtin_command_elab, builtin_delab,
    builtin_do_elem_control_info, builtin_do_elem_elab, builtin_doc, builtin_dsimproc,
    builtin_formatter, builtin_grind_propagator, builtin_grind_tactic, builtin_inductive_elab,
    builtin_macro, builtin_parenthesizer, builtin_parser, builtin_quot_precheck, builtin_registrar,
    builtin_simproc, builtin_sym_discharger, builtin_sym_dsimproc, builtin_sym_simproc,
    builtin_tactic, builtin_term_elab, builtin_try_tactic,
};
/// spec 016: Lean structures and inductives written as Rust items (lean-types' modules).
pub use lean_obj_macros::{lean_enum, lean_struct};

pub mod builtin;
pub mod closure;
pub mod containers;
pub mod cst;
pub mod except;
pub mod external;
pub mod ffi;
pub mod graph;
pub mod init_watch;
pub mod later;
/// What a port reads for the Lean code that calls it (`#[lean_export(.., reads = ..)]`).
pub use slean_rt::observe::{Reads, about_tasks, reads};
/// spec 044: sessions (slean-rt-core's).
pub use slean_rt::session;
pub mod lean_export;
pub mod lean_h;
pub mod lean_main;
mod link_section;
pub mod monad;
pub mod num;
pub mod numbers;
pub mod obj;
pub mod ptrmap;
pub mod sarray;
pub mod slot;
pub mod states;
pub mod statics;
pub mod threads;

pub use containers::{ArrayMut, LArray, LString, LTask, LThunk, Nat};
pub use num::Int;
pub use obj::{
    Ctor, CtorInit, CtorMut, HashEq, Kind, Lean, Obj, Shown, Value, retype, retype_ref,
    retype_result,
};
pub use ptrmap::{PtrMap, PtrSet};
pub use sarray::{LByteArray, LFloat32Array, LFloatArray, LScalarArray};
pub use statics::{LeanLazy, LeanLazyWith, LeanStatic};
pub use threads::{Persistent, PersistentCell, PersistentTable, Shared};

/// spec 044 FR7: the standard streams of the session `s`, its input, output and error, are these from now on (`IO.FS.Stream` objects).
pub fn set_streams(s: &session::Session, streams: [Obj; 3]) {
    for (i, stream) in streams.into_iter().enumerate() {
        // SAFETY: an owned reference to a stream's object (its type is the caller's word), which the session takes.
        unsafe { s.set_stream(i, stream.into_raw()) };
    }
}

/// This thread's count of heartbeats.
pub fn heartbeats() -> u64 {
    slean_rt::alloc::get_num_heartbeats()
}

/// Charges `n` heartbeats (Rust-native state at the Lean source's allocation points, never more
/// than Lean).
pub fn charge(n: u64) {
    unsafe extern "C-unwind" {
        fn lean_add_heartbeats(n: u64);
    }
    // SAFETY: the runtime's heartbeat counter, a plain add.
    unsafe { lean_add_heartbeats(n) }
}
