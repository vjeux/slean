//! Port of Lake's `Lake.CLI.Error` (`src/lake/Lake/CLI/Error.lean`): the messages of the CLI's
//! errors. The derived instances are the original's. Lake code is not under a heartbeat budget.
//!
//! `CliError`'s constructors are numbered in declaration order; the nullary ones (0, 8, 26, 27)
//! are boxed, the characters of `unknownShortOption` (5) and `invalidTargetSpec` (19) are scalars
//! after the objects.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::List;
use lean_types::containers::ListApi;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use lean_types::names;

fn s(o: &Obj) -> &str {
    LString::cast_ref(o).as_str()
}

fn path(o: &Obj) -> String {
    FilePath::cast_ref(o).to_string().as_str().to_string()
}

fn ch(v: u32) -> char {
    char::from_u32(v).unwrap_or(char::REPLACEMENT_CHARACTER)
}

fn message(e: &Obj) -> String {
    let Some(c) = e.ctor() else {
        return match e.unbox() {
            Some(0) => "missing command".into(),
            Some(8) => "the `+` option is an Elan feature; rerun Lake via Elan and ensure this \
                        option comes first."
                .into(),
            Some(26) => "could not detect a Lean installation".into(),
            _ => "could not detect the configuration of the Lake installation".into(),
        };
    };
    let f = |i: usize| c.field(i);
    match c.tag() {
        1 => format!("unknown command '{}'", s(f(0))),
        2 => format!("missing {}", s(f(0))),
        3 => format!("missing {} for {}", s(f(1)), s(f(0))),
        4 => format!("invalid argument for {}; expected {}", s(f(0)), s(f(1))),
        5 => format!("unknown short option '-{}'", ch(c.u32(0))),
        6 => format!("unknown long option '{}'", s(f(0))),
        7 => {
            let args: Vec<&str> = List::<LString>::cast_ref(f(0))
                .iter()
                .map(|a| a.as_str())
                .collect();
            format!("unexpected arguments: {}", args.join(" "))
        }
        9 => format!("unknown package template `{}`", s(f(0))),
        10 => format!("unknown configuration language `{}`", s(f(0))),
        11 => format!("unknown module `{}`", names::unquoted(Name::cast_ref(f(0)))),
        12 => format!("unknown module source path `{}`", path(f(0))),
        13 => format!("unknown package `{}`", s(f(0))),
        14 => format!(
            "unknown {} facet `{}`",
            s(f(0)),
            names::unquoted(Name::cast_ref(f(1)))
        ),
        15 => format!("unknown target `{}`", names::unquoted(Name::cast_ref(f(0)))),
        16 => format!(
            "package '{}' has no module '{}'",
            names::unquoted(Name::cast_ref(f(0))),
            names::unquoted(Name::cast_ref(f(1)))
        ),
        17 => format!(
            "package '{}' has no target '{}'",
            names::unquoted(Name::cast_ref(f(0))),
            s(f(1))
        ),
        18 => format!(
            "'{}' is not a build target (perhaps you meant 'lake query'?)",
            s(f(0))
        ),
        19 => format!(
            "invalid target specifier '{}' (too many '{}')",
            s(f(0)),
            ch(c.u32(0))
        ),
        20 => format!(
            "invalid facet `{}`; target {} has no facets",
            names::unquoted(Name::cast_ref(f(1))),
            names::unquoted(Name::cast_ref(f(0)))
        ),
        21 => format!("unknown executable {}", s(f(0))),
        22 => format!("unknown script {}", s(f(0))),
        23 => format!("no documentation provided for `{}`", s(f(0))),
        24 => format!("invalid script specifier '{}' (too many '/')", s(f(0))),
        25 => format!("output configuration file already exists: {}", path(f(0))),
        28 => {
            let actual = s(f(1));
            let actual = if actual.is_empty() { "nothing" } else { actual };
            format!("expected Lean commit {}, but got {actual}", s(f(0)))
        }
        29 => s(f(0)).to_string(),
        _ => format!("workspace directory not found: {}", path(f(0))),
    }
}

/// `Lake.CliError.toString`.
#[lean_obj::lean_export("Lake.CliError.toString")]
pub fn cli_error_to_string(e: Obj) -> LString {
    LString::new(&message(&e))
}
