//! Port of Lake's `Lake.Toml.Load` (`src/lake/Lake/Toml/Load.lean`): `loadToml`, which reads a
//! TOML document into a table. spec 031 FR113: the document is read natively (`super::read`: Lake's
//! grammar and elaboration in Rust), with no Lean parser and no Lean environment, where Lake parses
//! it with its `Lean.Parser` grammar and elaborates it in `CoreM` under an empty environment. The
//! table, the messages and their order are Lake's.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::lean::message::MessageLog;
use lean_types::lean::parser::types::{InputContext, InputContextApi};

/// `Lake.Toml.loadToml ictx`: the TOML table of the input (up to the context's end position), or
/// the messages of its parse error or of its elaboration errors.
#[lean_obj::lean_export("Lake.Toml.loadToml", io, boxed)]
pub fn load_toml(ictx: InputContext) -> Result<Obj, MessageLog> {
    let input = ictx.input_string();
    let end = lean_obj::Nat::cast_ref(ictx.end_pos().as_obj())
        .to_u64()
        .map_or(input.as_str().len(), |e| e as usize)
        .min(input.as_str().len());
    // (a character that starts before the end is read whole)
    let text = &input.as_str()[..input.as_str().ceil_char_boundary(end)];
    match super::read::read(text) {
        Ok(t) => Ok(super::read::table_obj(input, &t)),
        Err(f) => Err(super::read::failure_log(
            ictx.file_name(),
            ictx.file_map(),
            &f,
        )),
    }
}

/// The TOML table of `input` read as `Lake.Toml.loadToml` reads a file of that name (`mkInputContext
/// input fileName`: its line endings normalized), or the messages it fails with.
pub fn load_toml_string(input: LString, file_name: LString) -> Result<Obj, MessageLog> {
    load_toml(super::read::input_context(input, file_name))
}
