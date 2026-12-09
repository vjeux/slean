//! Port of Lake's `Lake.Config.Module` (`src/lake/Lake/Config/Module.lean`): a module's source and
//! build file paths. The module sets and maps, the library lookups and the rest are the
//! original's. Lake code is not under a heartbeat budget.
//!
//! A `Module` holds its `LeanLib` (field 0) and name (1); a `LeanLib` its `Package` (0) and
//! `LeanLibConfig` (2, whose `srcDir` is field 1); a `Package` its `dir` (4) and `PackageConfig`
//! (6: `srcDir` 4, `buildDir` 5, `leanLibDir` 6, `irDir` 9), as the compiled code reads them.

#![forbid(unsafe_code)]

use crate::util::file_path::join_relative_port;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::init::system::file_path::{FilePath, FilePathApi};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn fp(o: &Obj) -> FilePath {
    FilePath::cast_ref(o).clone()
}

/// `System.FilePath.normalize`: on Windows, separators become `\` and a drive letter upper case;
/// elsewhere the path itself.
pub(crate) fn normalize(p: FilePath) -> FilePath {
    if !cfg!(windows) {
        return p;
    }
    let s = p.to_string().as_str();
    let mut out: String = s.chars().map(|c| if c == '/' { '\\' } else { c }).collect();
    let b = out.as_bytes();
    if b.len() >= 2 && b[1] == b':' && b[0].is_ascii_lowercase() {
        let up = (b[0] as char).to_ascii_uppercase().to_string();
        out.replace_range(0..1, &up);
    }
    FilePath::mk(LString::new(&out))
}

const SEP: char = if cfg!(windows) { '\\' } else { '/' };

fn is_sep(c: char) -> bool {
    c == '/' || (cfg!(windows) && c == '\\')
}

fn is_absolute(p: &str) -> bool {
    let b = p.as_bytes();
    p.chars().next().is_some_and(is_sep) || (cfg!(windows) && b.len() >= 2 && b[1] == b':')
}

/// `FilePath.join`: `sub` itself when it is absolute.
pub(crate) fn join(p: &str, sub: &str) -> String {
    if is_absolute(sub) {
        sub.to_string()
    } else {
        format!("{p}{SEP}{sub}")
    }
}

fn last_sep(p: &str) -> Option<usize> {
    p.char_indices()
        .rev()
        .find(|&(_, c)| is_sep(c))
        .map(|(i, _)| i)
}

/// `FilePath.fileName`.
pub(crate) fn file_name(p: &str) -> Option<&str> {
    let last = match last_sep(p) {
        Some(i) => &p[i + 1..],
        None => p,
    };
    (!last.is_empty() && last != "." && last != "..").then_some(last)
}

/// `FilePath.parent` (Unix roots; Windows drive roots are three characters).
pub(crate) fn parent(p: &str) -> Option<String> {
    let before_last = last_sep(p).map(|i| p[..i].to_string());
    if is_absolute(p) {
        let after_root = if p.chars().next().is_some_and(is_sep) {
            1
        } else {
            3.min(p.len())
        };
        if after_root >= p.len() {
            None
        } else if last_sep(p).map(|i| i + 1) == Some(after_root) {
            Some(p[..after_root].to_string())
        } else {
            before_last
        }
    } else {
        before_last
    }
}

/// `FilePath.addExtension p ext`.
pub(crate) fn add_extension(p: &str, ext: &str) -> String {
    match file_name(p) {
        None => p.to_string(),
        Some(f) => {
            let f = if ext.is_empty() {
                f.to_string()
            } else {
                format!("{f}.{ext}")
            };
            match parent(p) {
                None => f,
                Some(q) => join(&q, &f),
            }
        }
    }
}

/// `Lean.modToFilePath base mod ext`: the module's components under `base`, then `ext`.
fn mod_to_file_path(base: &str, m: &Name, ext: &str) -> String {
    fn go(base: &str, m: &Name) -> String {
        match m.view() {
            NameView::Anonymous => base.to_string(),
            NameView::Str { pre, str } => join(&go(base, pre), str.as_str()),
            // `panic! "ill-formed import"`: the default path.
            NameView::Num { .. } => String::new(),
        }
    }
    add_extension(&go(base, m), ext)
}

/// The module's package, package configuration, library configuration and name.
fn parts(m: &Obj) -> (&Obj, &Obj, &Obj, &Name) {
    let lib = field(m, 0);
    let pkg = field(lib, 0);
    (
        pkg,
        field(pkg, 6),
        field(lib, 2),
        Name::cast_ref(field(m, 1)),
    )
}

/// `pkg.dir / buildDir / sub` with `joinRelative`, as the compiled code computes the package's
/// build subdirectories.
fn build_subdir(pkg: &Obj, cfg: &Obj, sub: usize) -> String {
    let build = join_relative_port(fp(field(pkg, 4)), normalize(fp(field(cfg, 5))));
    let dir = join_relative_port(build, normalize(fp(field(cfg, sub))));
    dir.to_string().as_str().to_string()
}

fn lib_path(m: &Obj, ext: &str) -> FilePath {
    let (pkg, cfg, _, name) = parts(m);
    FilePath::mk(LString::new(&mod_to_file_path(
        &build_subdir(pkg, cfg, 6),
        name,
        ext,
    )))
}

fn ir_path(m: &Obj, ext: &str) -> FilePath {
    let (pkg, cfg, _, name) = parts(m);
    FilePath::mk(LString::new(&mod_to_file_path(
        &build_subdir(pkg, cfg, 9),
        name,
        ext,
    )))
}

/// `Lake.Module.leanFile`: `pkg.dir / pkg.srcDir / lib.srcDir`, the module's path, `.lean`.
pub fn lean_file(m: Obj) -> FilePath {
    let (pkg, cfg, lib_cfg, name) = parts(&m);
    let src = join_relative_port(fp(field(pkg, 4)), normalize(fp(field(cfg, 4))));
    let src = join_relative_port(src, normalize(fp(field(lib_cfg, 1))));
    FilePath::mk(LString::new(&mod_to_file_path(
        src.to_string().as_str(),
        name,
        "lean",
    )))
}

/// `Lake.Module.oleanFile`.
pub fn olean_file(m: Obj) -> FilePath {
    lib_path(&m, "olean")
}

/// `Lake.Module.oleanServerFile`.
pub fn olean_server_file(m: Obj) -> FilePath {
    lib_path(&m, "olean.server")
}

/// `Lake.Module.oleanPrivateFile`.
pub fn olean_private_file(m: Obj) -> FilePath {
    lib_path(&m, "olean.private")
}

/// `Lake.Module.ileanFile`.
pub fn ilean_file(m: Obj) -> FilePath {
    lib_path(&m, "ilean")
}

/// `Lake.Module.irSigFile`.
pub fn ir_sig_file(m: Obj) -> FilePath {
    lib_path(&m, "ir.sig")
}

/// `Lake.Module.irFile`.
pub fn ir_file(m: Obj) -> FilePath {
    lib_path(&m, "ir")
}

/// `Lake.Module.traceFile`.
pub fn trace_file(m: Obj) -> FilePath {
    lib_path(&m, "trace")
}

/// `Lake.Module.irTraceFile`.
pub fn ir_trace_file(m: Obj) -> FilePath {
    lib_path(&m, "ir.trace")
}

/// `Lake.Module.setupFile`.
pub fn setup_file(m: Obj) -> FilePath {
    ir_path(&m, "setup.json")
}

/// `Lake.Module.cFile`.
pub fn c_file(m: Obj) -> FilePath {
    ir_path(&m, "c")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_split_and_extend_as_file_path_does() {
        assert_eq!(file_name("a/b.c"), Some("b.c"));
        assert_eq!(file_name("a/.."), None);
        assert_eq!(parent("/a"), Some("/".to_string()));
        assert_eq!(parent("/"), None);
        assert_eq!(parent("a"), None);
        assert_eq!(add_extension("x/Foo", "olean"), "x/Foo.olean");
        assert_eq!(add_extension("/Foo", "olean"), "//Foo.olean");
        assert_eq!(join("a", "/b"), "/b");
    }
}
