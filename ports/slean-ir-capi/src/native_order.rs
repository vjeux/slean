//! spec 015 FR73: the order the initializers of a native import run in. slean interprets the
//! modules of a pure-Lean library that Lake precompiles (FR21), in the order the plugin stock Lake
//! would load runs them, which is that of its C code (`slean_ir::init_order`).

use lean_obj::ffi::{borrow, into_raw};
use lean_obj::{LArray, LString, Nat, Obj as LObj, Value};
use lean_types::init::prelude::Name as LName;
use lean_types::init::system::io_error::{Error as IoError, ErrorApi as _};
use lean_types::lean::environment::{
    EffectiveImportApi as _, EnvironmentHeaderApi as _, LeanEnvironment, ModuleDataApi as _,
};
use lean_types::lean::setup::ImportApi as _;
use lean_types::prelude::*;
use slean_ir::abi::{self, Obj};
use slean_ir::decode::{Decoder, LiveObj, View as _};
use slean_ir::init_order::{Init, Places, entry_place, written};
use slean_lean::env::environment::header;

use super::{RawLean, raw};

fn error(e: impl std::fmt::Display) -> IoError {
    IoError::user_error(LString::new(&e.to_string()))
}

/// Where the declarations of `module` start, from its files (an import under the module system
/// reads its exported part only, which leaves them out).
fn places(module: &LName) -> Result<Places, IoError> {
    let parts = slean_lean::env::module_data::read_module_data_parts_of_mod(module.clone())?;
    let mut dec = Decoder::new();
    let mut at = Places::default();
    // its last part, the private one of a module of the module system, has every entry
    for e in parts
        .iter()
        .last()
        .iter()
        .flat_map(|p| p.fst().entries().iter())
    {
        let name = dec.name(LiveObj(raw(e.fst())));
        if name.map_err(|e| error(e.0))?.to_string() != "Lean.declRangeExt" {
            continue;
        }
        let entries = LArray::<LObj>::from_obj(e.snd().as_obj().clone());
        let entries = slean_lean::env::pack_read::deferred_entries(&entries).unwrap_or(entries);
        for o in entries.iter() {
            at.extend([entry_place(LiveObj(raw(o)), &mut dec).map_err(|e| error(e.0))?]);
        }
    }
    Ok(at)
}

/// The entries `builtin` (`[builtin_init]`) and `regular` (`[init]`) of the module `idx` of `env`'s
/// imports, in the order its native code runs them: its runtime phase's, then its compile-time
/// phase's (`EmitC.emitLegacyInitFn`, which a plugin runs), each as it was written.
fn order(
    env: &LeanEnvironment,
    idx: &Nat,
    [builtin, regular]: [&LArray<LObj>; 2],
) -> Result<LArray<LObj>, IoError> {
    let header = header(env);
    let k = idx.to_u64().and_then(|i| usize::try_from(i).ok());
    let (Some(import), Some(data)) = (
        k.and_then(|k| header.modules().get(k)),
        k.and_then(|k| header.module_data().get(k)),
    ) else {
        return Err(error("a module index past the imports"));
    };
    let module = import.to_import().module();
    let mut dec = Decoder::new();
    let mut entries: Vec<(Init, bool, LObj)> = Vec::new();
    for (list, builtin) in [(builtin, true), (regular, false)] {
        for e in list.iter() {
            let o = LiveObj(raw(e));
            let mut name = |i| o.field(i).and_then(|n| dec.name(n)).map_err(|e| error(e.0));
            let init = (name(0)?, name(1)?, builtin);
            let decl = LName::cast_ref(e.ctor().expect("a pair").field(0)).clone();
            let meta = data.is_module()
                && slean_lean::compiler_ir::compiler::meta_attr::is_marked_meta(env.clone(), decl);
            entries.push((init, meta, e.clone()));
        }
    }
    let mut out = Vec::new();
    for phase in [false, true] {
        let of: Vec<_> = entries.iter().filter(|e| e.1 == phase).collect();
        let inits: Vec<Init> = of.iter().map(|e| e.0.clone()).collect();
        // (most modules' order needs no places, whose reading costs an import)
        let order = match written(&inits, &Places::default()) {
            Ok(order) => order,
            Err(_) => written(&inits, &places(module)?).map_err(|e| {
                let name = dec.name(LiveObj(raw(module))).unwrap_or(slean_ir::name::Name::anonymous());
                error(format!(
                    "cannot initialize module {name}, which its package precompiles: {e}. Build with \
                     `SLEAN_TUNE=precompile=clang` to compile it with a C compiler, as Lake does.",
                ))
            })?,
        };
        out.extend(order.into_iter().map(|i| of[i].2.clone()));
    }
    Ok(LArray::from_vec(out))
}

/// [`order`], for `run_init_attr_for_mod_inits`.
///
/// # Safety
/// Called with valid borrowed objects: an `Environment`, a `Nat` and two `Array (Name × Name)`.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn slean_native_init_order(
    env: Obj,
    idx: Obj,
    builtin: Obj,
    regular: Obj,
) -> Obj {
    super::init();
    let [env, idx, builtin, regular] = [env, idx, builtin, regular].map(|o| o as RawLean);
    // SAFETY: valid borrowed objects of these types (the caller's contract); an owned IO result.
    unsafe {
        let lists = [borrow(&builtin), borrow(&regular)];
        match order(borrow(&env), borrow(&idx), lists) {
            Ok(a) => abi::lean_io_result_mk_ok(into_raw(a) as Obj),
            Err(e) => abi::lean_io_result_mk_error(into_raw(e) as Obj),
        }
    }
}
