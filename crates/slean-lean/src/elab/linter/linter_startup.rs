//! Startup code of the linters' `builtin_initialize addLinter …` blocks
//! (`src/Lean/Linter/Builtin.lean`, `List.lean`, `Omit.lean`, `UnusedVariables.lean`): each
//! `initFn` adds its module's linter, a Rust constant (`constants.rs`), to the command
//! elaborator's linters. Ported by kernel perf (the all-Rust finish line's init steps).

type IoResult<T> = Result<T, lean_types::init::system::io_error::Error>;

/// `addLinter l` (`Lean.Elab.Command.addLinter`).
fn add_linter(l: lean_types::lean::elab::command::Linter) -> IoResult<()> {
    crate::elab::command::add_linter(l).map(drop)
}

/// `builtin_initialize addLinter suspiciousUnexpanderPatterns` (Linter/Builtin.lean).
pub fn init_fn_add_suspicious_unexpander_patterns() -> IoResult<()> {
    add_linter(crate::elab::linter::constants::suspicious_unexpander_patterns())
}

/// `builtin_initialize addLinter indexLinter` (Linter/List.lean).
pub fn init_fn_add_index_linter() -> IoResult<()> {
    add_linter(crate::elab::linter::constants::index_linter())
}

/// `builtin_initialize addLinter listVariablesLinter` (Linter/List.lean).
pub fn init_fn_add_list_variables_linter() -> IoResult<()> {
    add_linter(crate::elab::linter::constants::list_variables_linter())
}

/// `builtin_initialize addLinter «omit»` (Linter/Omit.lean).
pub fn init_fn_add_omit() -> IoResult<()> {
    add_linter(crate::elab::linter::constants::omit())
}

/// `builtin_initialize addLinter unusedVariables` (Linter/UnusedVariables.lean).
pub fn init_fn_add_unused_variables() -> IoResult<()> {
    add_linter(crate::elab::linter::constants::unused_variables())
}

/// `builtin_initialize builtinUnusedVariablesIgnoreFnsRef : IO.Ref <| Array IgnoreFunction ←
/// IO.mkRef #[]` (Linter/UnusedVariables.lean): its `initFn`.
pub fn init_fn_builtin_unused_variables_ignore_fns_ref() -> IoResult<lean_obj::Obj> {
    use lean_obj::Value as _;
    let empty = lean_obj::LArray::<lean_obj::Obj>::new().into_obj();
    Ok(lean_obj::monad::LeanRef::<lean_obj::Obj>::alloc(empty)
        .as_obj()
        .clone())
}
