//! spec 017 FR72, spec 043 FR20: the fields slean is told of when Lean code reads them itself, with no
//! function of Lean's in between: [`ALWAYS`] and [`RECORDING`] name each, with its structure and what to
//! do. A field's read is a load, so whoever keeps something else than Lean's value in a field, or needs
//! to know that it was read, adds it here.
//!
//! **Who tells:** the interpreter, just-in-time code and the object files slean compiles (slean-ir's
//! `field_reads`), before the read. A field here costs a comparison at every read of a field at its
//! position, in every process; in object files, only those of modules that import `Lean.Environment`,
//! and of [`ALWAYS`] alone.
//!
//! **What nobody tells of:** reads that other native code makes, compiled from C: a plugin's, a library's
//! with C code. Whether there is such code in the process, or is about to be, `slean_base::natives`
//! knows: where [`silent_code`](slean_base::natives::silent_code) says so, Lean's own value has to be in
//! the field from the start; what a process has kept elsewhere before the first library's code runs, it
//! puts there first ([`before_silent_code`](slean_base::natives::before_silent_code)).

use lean_obj::{Kind, Obj};
use lean_types::lean::environment::kinds;
use slean_record::ConstPart;

/// A field, and what to do before Lean code reads it itself.
pub struct Field {
    /// How many object fields its structure has, and how many bytes the others take.
    structure: (u8, usize),
    /// Which of the object fields it is, in the structure's order.
    field: u32,
    /// Called with the object, on the thread that reads: once it returns, the field holds what Lean code
    /// should find there. Another structure of the same shape comes here too: it looks at the object
    /// first.
    before_read: fn(&Obj),
}

/// The object field `field` of the structure `K`.
const fn of<K: Kind>(field: u32, before_read: fn(&Obj)) -> Field {
    Field {
        structure: K::STRUCTURE,
        field,
        before_read,
    }
}

/// The fields told of in every process.
pub static ALWAYS: [Field; 5] = [
    // `extensions` and `irBaseExts`: the imported entries an import left to be built
    of::<kinds::KernelEnvironment>(3, kernel_environment_states),
    of::<kinds::KernelEnvironment>(4, kernel_environment_ir_states),
    // `serverBaseExts`: the same
    of::<kinds::LeanEnvironment>(1, environment_server_states),
    // `exts?`: the states a constant elaborated beside the file's commands left, the imported ones too
    of::<kinds::AsyncConst>(1, async_const_states),
    // `entries`: this module's
    of::<kinds::ModuleData>(4, module_entries),
];

/// The fields told of besides in a process that records what commands read.
pub static RECORDING: [Field; 1] = [
    // `constants`
    of::<kinds::KernelEnvironment>(0, kernel_environment_constants),
];

/// An extension's state may be read from the array: every deferred entry is built, and nothing says
/// which state a command read.
fn kernel_environment_states(o: &Obj) {
    if crate::env::environment::is_kernel_env(o) {
        crate::env::pack_read::build_all();
        if slean_record::active() {
            slean_record::record(slean_record::Read::Volatile, 0);
        }
    }
}

/// (Imported entries only, which no edit changes.)
fn kernel_environment_ir_states(o: &Obj) {
    if crate::env::environment::is_kernel_env(o) {
        crate::env::pack_read::build_all();
    }
}

fn environment_server_states(o: &Obj) {
    if o.downcast::<kinds::LeanEnvironment>().is_some() {
        crate::env::pack_read::build_all();
    }
}

/// (Told from other structures of its shape by the constant beside, whose signature and value are tasks.)
fn async_const_states(o: &Obj) {
    let is_task = |x: &Obj| x.tag() == Some(slean_rt::lean::LeanTask as u8);
    let info = o.ctor().and_then(|c| c.field(0).ctor());
    if info.is_some_and(|i| i.has_shape(3, 1) && is_task(i.field(1)) && is_task(i.field(2))) {
        crate::env::pack_read::build_all();
        if slean_record::active() {
            slean_record::record(slean_record::Read::Volatile, 0);
        }
    }
}

fn module_entries(o: &Obj) {
    if let Some(c) = o.ctor() {
        crate::env::pack_read::build_module_entries(c.field(4));
    }
}

/// Every constant is there to be read, its proof too.
fn kernel_environment_constants(o: &Obj) {
    if slean_record::active() && crate::env::environment::is_kernel_env(o) {
        slean_record::record_consts(ConstPart::Body);
    }
}

/// Lean code is about to read the object field `i` of `o`, which has the shape of a structure here with
/// that field.
pub fn before_read(o: &Obj, i: u32) {
    let Some(c) = o.ctor() else { return };
    for f in ALWAYS.iter().chain(&RECORDING) {
        if f.field == i && c.has_shape(f.structure.0 as usize, f.structure.1) {
            (f.before_read)(o);
        }
    }
}

/// The position and the structure of each of `fields`: what the interpreter's crate has slean-ir watch.
pub fn watched(fields: &'static [Field]) -> impl Iterator<Item = (u32, (u8, usize))> {
    fields.iter().map(|f| (f.field, f.structure))
}

/// Has the interpreter and just-in-time code tell of [`RECORDING`] too: set by the interpreter's crate,
/// which this one does not depend on.
static WATCH_RECORDING: crate::sync::OnceLock<fn()> = crate::sync::OnceLock::new();

pub fn set_watch_recording(f: fn()) {
    let _ = WATCH_RECORDING.set(f);
}

/// Before a process records its first read, and before it compiles any code.
pub(crate) fn watch_recording() {
    if let Some(f) = WATCH_RECORDING.get() {
        f();
    }
}
