//! Port of lean4 `src/LeanExport.lean` (v4.36.0; Copyright (c) 2025 Lean FRO, LLC, Apache 2.0):
//! `leanexport`'s driver, `main`. slean's `leanexport` binary calls it from its own Rust `main`
//! (crates/slean-leanexport/src/main.rs), so the library exports no `_lean_main` (Lake, which
//! links this library, has its own).

use crate::basic::IoError;
use lean_obj::{LArray, LString, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::setup::{Import, ImportApi};
use lean_types::prelude::*;

/// `Syntax.decodeNameLit ("`" ++ s) |>.get!`.
fn decode_name(s: &LString) -> Name {
    let lit = LString::new(&format!("`{}", s.as_str()));
    match lean_calls::init::meta::defs::decode_name_lit(lit)
        .get()
        .cloned()
    {
        Some(n) => n,
        None => {
            crate::basic::lean_panic(
                "PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none",
            );
            <Name as lean_types::init::prelude::NameApi>::anonymous()
        }
    }
}

fn list<T: lean_obj::Value>(v: Vec<T>) -> lean_types::List<T> {
    v.into_iter()
        .rev()
        .fold(lean_types::List::nil(), |l, x| lean_types::List::cons(x, l))
}

/// `main args`: `leanexport [--flags] <modules…> [-- <constants…>]`: imports the modules and
/// writes the NDJSON export of the constants (every non-internal one when none are given).
pub fn main(args: lean_types::List<LString>) -> Result<Obj, IoError> {
    let sysroot = lean_calls::lean::util::path::find_sysroot(LString::new("lean"))?;
    lean_calls::lean::util::path::init_search_path(sysroot, lean_types::List::nil())?;
    // `args.partition (fun s => s.startsWith "--" && s.length ≥ 3)`.
    let (opts, args): (Vec<LString>, Vec<LString>) = args
        .iter()
        .cloned()
        .partition(|s| s.as_str().starts_with("--") && s.as_str().chars().count() >= 3);
    // `args.span (· != "--")`.
    let split = args
        .iter()
        .position(|s| s.as_str() == "--")
        .unwrap_or(args.len());
    let (imports, constants) = args.split_at(split);
    let imports: Vec<Import> = imports
        .iter()
        .map(|m| Import::mk(decode_name(m), false, true, false))
        .collect();
    let empty_arts = Obj::boxed(0);
    let env = lean_calls::lean::environment::import_modules(
        LArray::from_vec(imports),
        lean_types::lean::data::options::Options::from_obj(Obj::boxed(0)),
        0,
        LArray::from_vec(Vec::new()),
        false,
        false,
        2,
        empty_arts,
    )?;
    // `constants.tail?.map fun cs => cs.map fun c => decodeNameLit …`.
    let constants_q = match constants.split_first() {
        None => lean_types::Option::none(),
        Some((_, cs)) => lean_types::Option::some(list(cs.iter().map(decode_name).collect())),
    };
    crate::env::dump_env(env, constants_q, list(opts))
}
