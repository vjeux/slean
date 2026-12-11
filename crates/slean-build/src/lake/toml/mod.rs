//! Lake's TOML (`src/lake/Lake/Toml/`) in Rust: the grammar with Lake's exact parse errors
//! (`grammar`) and the elaboration to values with Lake's errors (`elab`), for loading
//! `lakefile.toml` without Lean code.

pub mod decode;
pub mod elab;
pub mod grammar;

/// `Lake.Toml.loadToml`: the document's table, or the errors Lake reports (byte position and
/// message, in order): a parse error alone, or every elaboration error.
pub fn load(input: &str) -> Result<elab::Table, Vec<(usize, String)>> {
    let exprs = grammar::parse(input).map_err(|(pos, e)| vec![(pos, e.to_string())])?;
    let (t, errors) = elab::elab_toml(input, &exprs);
    if errors.is_empty() {
        Ok(t)
    } else {
        Err(errors)
    }
}
