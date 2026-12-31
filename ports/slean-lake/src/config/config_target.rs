//! Port of Lake's `Lake.Config.ConfigTarget` (`src/lake/Lake/Config/ConfigTarget.lean`) and the
//! target lookups built on it: `Package.findTargetDecl?`, `Package.configTargets` and
//! `findConfigTarget?`, the packages' libraries, executables, external libraries and modules
//! (`Lake.Config.LeanLib`, `LeanExe`, `ExternLib`, `Module`, `TargetConfig`), input files and
//! directories (`Lake.Config.InputFile`), and the workspace-wide lookups
//! (`Lake.Config.Workspace`). The `Hashable`/`BEq` instances stay compiled.
//!
//! A `ConfigTarget` holds its package, name and configuration (fields 0–2). A target
//! declaration (`ConfigDecl`, and the `PConfigDecl`/`NConfigDecl` that only add proofs) holds
//! `pkg`, `name`, `kind` and `config`. A package's `targetDecls` is field 15 and its
//! `targetDeclMap` (a `NameMap` under `Name.quickCmp`) field 16. A name map's tree is a leaf
//! (`box 1`) or an inner node `[size, key, value, left, right]`.

use lean_obj::{LArray, LString, Obj, Shared, Value};
use lean_types::Option as LOption;
use lean_types::containers::{BoxedApi, OptionApi};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};
use slean_base::shares::Shares;
use slean_base::sync::{Arc, OnceLock};
use std::cmp::Ordering;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn name(o: &Obj) -> &Name {
    Name::cast_ref(o)
}

fn simple(s: &str) -> Name {
    Name::str(Name::anonymous(), LString::new(s))
}

/// The value of `k` in a `NameMap` tree (`Std.TreeMap.get?` under `Name.quickCmp`).
pub(crate) fn name_map_get<'a>(mut t: &'a Obj, k: &Name) -> Option<&'a Obj> {
    loop {
        let c = t.ctor()?;
        match slean_rt::containers::name::quick_cmp(k, name(c.field(1))) {
            Ordering::Less => t = c.field(3),
            Ordering::Greater => t = c.field(4),
            Ordering::Equal => return Some(c.field(2)),
        }
    }
}

fn target_decls(pkg: &Obj) -> &LArray<Obj> {
    LArray::cast_ref(field(pkg, 15))
}

/// `Lake.Package.findTargetDecl? name self`.
#[lean_obj::lean_export("Lake.Package.findTargetDecl?", boxed)]
pub fn find_target_decl_q(n: &Name, pkg: &Obj) -> LOption<Obj> {
    LOption::from_option(name_map_get(field(pkg, 16), n).cloned())
}

fn config_target(pkg: Obj, n: Obj, config: Obj) -> Obj {
    Obj::new_ctor(0, [pkg, n, config], 0).finish()
}

/// `Lake.PConfigDecl.mkConfigTarget pkg self`.
#[lean_obj::lean_export("Lake.PConfigDecl.mkConfigTarget", boxed)]
pub fn mk_config_target(pkg: Obj, decl: &Obj) -> Obj {
    config_target(pkg, field(decl, 1).clone(), field(decl, 3).clone())
}

fn kind_is(decl: &Obj, kind: &Name) -> bool {
    lean_types::externs::init::prelude::name_beq(name(field(decl, 2)), kind)
}

fn config_targets_of(kind: &Name, pkg: &Obj) -> Vec<Obj> {
    target_decls(pkg)
        .iter()
        .filter(|d| kind_is(d, kind))
        .map(|d| mk_config_target(pkg.clone(), d))
        .collect()
}

/// `Lake.Package.configTargets kind self`: the package's targets of that kind, in order.
#[lean_obj::lean_export("Lake.Package.configTargets")]
pub fn config_targets(kind: Name, pkg: Obj) -> LArray<Obj> {
    LArray::from_vec(config_targets_of(&kind, &pkg))
}

fn find_config_target(kind: &Name, n: &Name, pkg: &Obj) -> Option<Obj> {
    let decl = name_map_get(field(pkg, 16), n)?;
    kind_is(decl, kind).then(|| mk_config_target(pkg.clone(), decl))
}

/// `Lake.Package.findConfigTarget? kind name self`.
#[lean_obj::lean_export("Lake.Package.findConfigTarget?", boxed)]
pub fn find_config_target_q(kind: &Name, n: &Name, pkg: Obj) -> LOption<Obj> {
    LOption::from_option(find_config_target(kind, n, &pkg))
}

// ----- Libraries, executables and external libraries.

fn lean_lib_kind() -> Name {
    simple("lean_lib")
}

fn lean_exe_kind() -> Name {
    simple("lean_exe")
}

fn extern_lib_kind() -> Name {
    simple("extern_lib")
}

/// `Lake.Package.leanLibs`.
#[lean_obj::lean_export("Lake.Package.leanLibs")]
pub fn lean_libs(pkg: Obj) -> LArray<Obj> {
    LArray::from_vec(config_targets_of(&lean_lib_kind(), &pkg))
}

/// `Lake.Package.findLeanLib? name self`.
#[lean_obj::lean_export("Lake.Package.findLeanLib?", boxed)]
pub fn find_lean_lib_q(n: &Name, pkg: Obj) -> LOption<Obj> {
    LOption::from_option(find_config_target(&lean_lib_kind(), n, &pkg))
}

/// `Lake.Package.leanExes`.
#[lean_obj::lean_export("Lake.Package.leanExes")]
pub fn lean_exes(pkg: Obj) -> LArray<Obj> {
    LArray::from_vec(config_targets_of(&lean_exe_kind(), &pkg))
}

/// `Lake.Package.findLeanExe? name self`.
#[lean_obj::lean_export("Lake.Package.findLeanExe?", boxed)]
pub fn find_lean_exe_q(n: &Name, pkg: Obj) -> LOption<Obj> {
    LOption::from_option(find_config_target(&lean_exe_kind(), n, &pkg))
}

/// `Lake.Package.externLibs`.
#[lean_obj::lean_export("Lake.Package.externLibs")]
pub fn extern_libs(pkg: Obj) -> LArray<Obj> {
    LArray::from_vec(config_targets_of(&extern_lib_kind(), &pkg))
}

/// `Lake.Package.findExternLib? name self`.
#[lean_obj::lean_export("Lake.Package.findExternLib?", boxed)]
pub fn find_extern_lib_q(n: &Name, pkg: Obj) -> LOption<Obj> {
    LOption::from_option(find_config_target(&extern_lib_kind(), n, &pkg))
}

/// `Lake.ExternLib.config`.
#[lean_obj::lean_export("Lake.ExternLib.config", boxed)]
pub fn extern_lib_config(lib: &Obj) -> Obj {
    field(lib, 2).clone()
}

/// `Lake.ExternLib.linkArgs`: the package's `moreLinkArgs`.
#[lean_obj::lean_export("Lake.ExternLib.linkArgs", boxed)]
pub fn extern_lib_link_args(lib: &Obj) -> LArray<LString> {
    LArray::cast_ref(field(field(field(field(lib, 0), 6), 1), 8)).clone()
}

/// `Lake.ExternLib.staticTargetName`: `<name>.static`.
#[lean_obj::lean_export("Lake.ExternLib.staticTargetName")]
pub fn static_target_name(lib: Obj) -> Name {
    Name::str(name(field(&lib, 1)).clone(), LString::new("static"))
}

// ----- Executables (`Lake.Config.LeanExe`). A `LeanExeConfig` holds `toLeanConfig`, `srcDir`,
// `root`, `exeName`, `needs`, `extraDepTargets` and `nativeFacets` (fields 0–6), then the byte
// `supportInterpreter`.

/// `Lake.LeanExe.config`.
#[lean_obj::lean_export("Lake.LeanExe.config", boxed)]
pub fn lean_exe_config(exe: &Obj) -> Obj {
    field(exe, 2).clone()
}

/// `Lake.LeanExeConfig.name` (`src/lake/Lake/Config/LeanExeConfig.lean`): the executable's name,
/// the configuration's index.
#[lean_obj::lean_export("Lake.LeanExeConfig.name", boxed)]
pub fn lean_exe_config_name(n: &Name, _cfg: &Obj) -> Name {
    n.clone()
}

/// `Lake.LeanExeConfig.name._redArg`: the name alone.
#[lean_obj::lean_export("Lake.LeanExeConfig.name._redArg", boxed)]
pub fn lean_exe_config_name_red_arg(n: &Obj) -> Obj {
    n.clone()
}

/// `Lake.LeanExeConfig.toLeanLibConfig`: a library of no roots named after the executable.
#[lean_obj::lean_export("Lake.LeanExeConfig.toLeanLibConfig", boxed, red_arg(x1 borrowed), red_arg_boxed)]
pub fn to_lean_lib_config(_n: &Name, cfg: &Obj) -> Obj {
    let leanarts = Name::str(lean_lib_kind(), LString::new("leanArts"));
    Obj::new_ctor(
        0,
        [
            field(cfg, 0).clone(),
            field(cfg, 1).clone(),
            LArray::<Obj>::new().into_obj(),
            LArray::<Obj>::new().into_obj(),
            field(cfg, 3).clone(),
            field(cfg, 4).clone(),
            field(cfg, 5).clone(),
            LArray::from_vec(vec![leanarts.into_obj()]).into_obj(),
            field(cfg, 6).clone(),
        ],
        4,
    )
    .u8(0, 0)
    .u8(1, 0)
    .u8(2, 0)
    .u8(3, 0)
    .finish()
}

fn to_lean_lib_of(exe: &Obj) -> Obj {
    let cfg = to_lean_lib_config(name(field(exe, 1)), field(exe, 2));
    config_target(field(exe, 0).clone(), field(exe, 1).clone(), cfg)
}

/// `Lake.LeanExe.toLeanLib`.
#[lean_obj::lean_export("Lake.LeanExe.toLeanLib")]
pub fn to_lean_lib(exe: Obj) -> Obj {
    to_lean_lib_of(&exe)
}

fn root_of(exe: &Obj) -> Obj {
    let root = field(field(exe, 2), 2).clone();
    Obj::new_ctor(0, [to_lean_lib_of(exe), root], 0).finish()
}

/// `Lake.LeanExe.root`: the executable's root module.
#[lean_obj::lean_export("Lake.LeanExe.root")]
pub fn root(exe: Obj) -> Obj {
    root_of(&exe)
}

/// `Lake.LeanExe.isRoot? name self`.
#[lean_obj::lean_export("Lake.LeanExe.isRoot?", boxed)]
pub fn is_root_q(n: &Name, exe: Obj) -> LOption<Obj> {
    let r = lean_types::externs::init::prelude::name_beq(n, name(field(field(&exe, 2), 2)));
    LOption::from_option(r.then(|| root_of(&exe)))
}

fn src_path_noext(m: &Obj) -> String {
    crate::config::module::module_src_path(&LString::new(""), m.clone())
        .to_string()
        .as_str()
        .to_string()
}

/// `Lake.LeanExe.isRootSrc? path self`: the root module if `path` without its extension is
/// the root's source path.
#[lean_obj::lean_export("Lake.LeanExe.isRootSrc?")]
pub fn is_root_src_q(path: FilePath, exe: Obj) -> LOption<Obj> {
    let root = root_of(&exe);
    let p = with_extension_str(path.to_string().as_str(), "");
    let hit = p == src_path_noext(&root);
    LOption::from_option(hit.then_some(root))
}

/// `Lake.LeanExe.supportInterpreter`.
#[lean_obj::lean_export("Lake.LeanExe.supportInterpreter", boxed)]
pub fn support_interpreter(exe: &Obj) -> bool {
    field(exe, 2).ctor().expect("a LeanExeConfig").u8(0) != 0
}

/// `Lake.LeanExe.sharedLean`: Windows only.
#[lean_obj::lean_export("Lake.LeanExe.sharedLean", boxed)]
pub fn shared_lean(exe: &Obj) -> bool {
    cfg!(windows) && support_interpreter(exe)
}

/// `Lake.LeanExe.weakLinkArgs`: the package's, then the executable's.
#[lean_obj::lean_export("Lake.LeanExe.weakLinkArgs")]
pub fn weak_link_args(exe: Obj) -> LArray<LString> {
    let pkg_args = LArray::<LString>::cast_ref(field(field(field(field(&exe, 0), 6), 1), 9));
    let own = LArray::<LString>::cast_ref(field(field(field(&exe, 2), 0), 9));
    LArray::from_vec(pkg_args.iter().chain(own.iter()).cloned().collect())
}

/// `Lake.LeanExe.moreLinkObjs`.
#[lean_obj::lean_export("Lake.LeanExe.moreLinkObjs", boxed)]
pub fn more_link_objs(exe: &Obj) -> Obj {
    field(field(field(exe, 2), 0), 6).clone()
}

/// `Lake.LeanExe.moreLinkLibs`.
#[lean_obj::lean_export("Lake.LeanExe.moreLinkLibs", boxed)]
pub fn more_link_libs(exe: &Obj) -> Obj {
    field(field(field(exe, 2), 0), 7).clone()
}

// ----- Modules.

/// `Array.findSomeRev?`.
fn find_some_rev(xs: &[Obj], f: impl Fn(&Obj) -> Option<Obj>) -> Option<Obj> {
    xs.iter().rev().find_map(f)
}

fn lib_find_module(lib: &Obj, m: &Name) -> Option<Obj> {
    crate::config::module::lean_lib_find_module_q(m.clone(), lib.clone())
        .get()
        .cloned()
}

fn package_find_module(m: &Name, pkg: &Obj) -> Option<Obj> {
    let libs = config_targets_of(&lean_lib_kind(), pkg);
    find_some_rev(&libs, |l| lib_find_module(l, m))
}

/// `Lake.Package.findModule? mod self`: the module in the package's libraries (the last
/// library first).
#[lean_obj::lean_export("Lake.Package.findModule?")]
pub fn package_find_module_q(m: Name, pkg: Obj) -> LOption<Obj> {
    LOption::from_option(package_find_module(&m, &pkg))
}

fn lib_find_module_by_src(path: &FilePath, lib: &Obj) -> Option<Obj> {
    let src = crate::config::lean_lib::src_dir(lib.clone());
    let path = path.to_string();
    let rest = path.as_str().strip_prefix(src.to_string().as_str())?;
    // `String.drop 1`: the leading separator (or whatever character follows the prefix).
    let rest: String = rest.chars().skip(1).collect();
    let sep = std::path::MAIN_SEPARATOR.to_string();
    let stem = rest
        .strip_suffix(".lean")
        .or_else(|| rest.strip_suffix(sep.as_str()))?;
    let n = stem
        .split(std::path::MAIN_SEPARATOR)
        .fold(Name::anonymous(), |n, c| Name::str(n, LString::new(c)));
    lib_find_module(lib, &n)
}

/// `Lake.LeanLib.findModuleBySrc? path self`.
#[lean_obj::lean_export("Lake.LeanLib.findModuleBySrc?")]
pub fn lean_lib_find_module_by_src_q(path: FilePath, lib: Obj) -> LOption<Obj> {
    LOption::from_option(lib_find_module_by_src(&path, &lib))
}

fn package_find_module_by_src(path: &FilePath, pkg: &Obj) -> Option<Obj> {
    let libs = config_targets_of(&lean_lib_kind(), pkg);
    find_some_rev(&libs, |l| lib_find_module_by_src(path, l)).or_else(|| {
        let exes = config_targets_of(&lean_exe_kind(), pkg);
        find_some_rev(&exes, |e| {
            is_root_src_q(path.clone(), e.clone()).get().cloned()
        })
    })
}

/// `Lake.Package.findModuleBySrc? path self`: in the libraries, then the executables' roots.
#[lean_obj::lean_export("Lake.Package.findModuleBySrc?")]
pub fn package_find_module_by_src_q(path: FilePath, pkg: Obj) -> LOption<Obj> {
    LOption::from_option(package_find_module_by_src(&path, &pkg))
}

fn package_find_target_module(m: &Name, pkg: &Obj) -> Option<Obj> {
    let exes = config_targets_of(&lean_exe_kind(), pkg);
    find_some_rev(&exes, |e| is_root_q(m, e.clone()).get().cloned())
        .or_else(|| package_find_module(m, pkg))
}

/// `Lake.Package.findTargetModule? mod self`: an executable's root, else a library's module.
#[lean_obj::lean_export("Lake.Package.findTargetModule?")]
pub fn package_find_target_module_q(m: Name, pkg: Obj) -> LOption<Obj> {
    LOption::from_option(package_find_target_module(&m, &pkg))
}

/// `Lake.Module.keyName`: the module's name.
#[lean_obj::lean_export("Lake.Module.keyName", boxed)]
pub fn module_key_name(m: &Obj) -> Name {
    name(field(m, 1)).clone()
}

/// `Lake.Package.isLocalModule mod self`: some library of the package holds it.
#[lean_obj::lean_export("Lake.Package.isLocalModule", boxed)]
pub fn is_local_module(m: &Name, pkg: &Obj) -> bool {
    target_decls(pkg).iter().any(|d| {
        crate::config::config_decl::config_decl_lean_lib_config_q(d)
            .get()
            .is_some_and(|cfg| {
                crate::config::lean_lib_config::is_local_module(name(field(d, 1)), m, cfg)
            })
    })
}

/// `Lake.Package.isBuildableModule mod self`: a library can build it, or it is an
/// executable's root.
#[lean_obj::lean_export("Lake.Package.isBuildableModule", boxed)]
pub fn is_buildable_module(m: &Name, pkg: &Obj) -> bool {
    target_decls(pkg).iter().any(|d| {
        crate::config::config_decl::config_decl_lean_lib_config_q(d)
            .get()
            .is_some_and(|cfg| {
                crate::config::lean_lib_config::is_buildable_module(name(field(d, 1)), m, cfg)
            })
            || crate::config::config_decl::config_decl_lean_exe_config_q(d)
                .get()
                .is_some_and(|cfg| {
                    lean_types::externs::init::prelude::name_beq(name(field(cfg, 2)), m)
                })
    })
}

// ----- Target configurations (`Lake.Config.TargetConfig`): a declaration's `config` is its
// `TargetConfig` when it is an opaque target.

/// `Lake.Package.findTargetConfig? name self`.
#[lean_obj::lean_export("Lake.Package.findTargetConfig?", boxed)]
pub fn find_target_config_q(n: &Name, pkg: &Obj) -> LOption<Obj> {
    let r = name_map_get(field(pkg, 16), n).and_then(|d| {
        crate::config::config_decl::n_config_decl_opaque_target_config_q(name(field(pkg, 2)), n, d)
            .get()
            .cloned()
    });
    LOption::from_option(r)
}

// ----- Input files and directories. An `InputFileConfig` holds `path` then the byte `text`;
// an `InputDirConfig` holds `path` and `filter` (a `PathPat`, whose field 0 is its filter
// function), then the byte `text`.

/// `Lake.InputFile.path`: relative to the package's directory.
#[lean_obj::lean_export("Lake.InputFile.path")]
pub fn input_file_path(f: Obj) -> FilePath {
    let dir = FilePath::cast_ref(field(field(&f, 0), 4)).clone();
    let p = FilePath::cast_ref(field(field(&f, 2), 0)).clone();
    crate::util::file_path::join_relative_port(dir, p)
}

/// `Lake.InputFile.text`.
#[lean_obj::lean_export("Lake.InputFile.text", boxed)]
pub fn input_file_text(f: &Obj) -> bool {
    field(f, 2).ctor().expect("an InputFileConfig").u8(0) != 0
}

/// `Lake.InputDir.path`.
#[lean_obj::lean_export("Lake.InputDir.path")]
pub fn input_dir_path(d: Obj) -> FilePath {
    input_file_path(d)
}

/// `Lake.InputDir.text`.
#[lean_obj::lean_export("Lake.InputDir.text", boxed)]
pub fn input_dir_text(d: &Obj) -> bool {
    field(d, 2).ctor().expect("an InputDirConfig").u8(0) != 0
}

/// `Lake.InputDir.filter self path`: the directory's pattern applied to `path`.
#[lean_obj::lean_export("Lake.InputDir.filter", boxed)]
pub fn input_dir_filter(d: Obj, path: FilePath) -> bool {
    let filter = field(field(field(&d, 2), 1), 0);
    let r = lean_obj::closure::Closure::cast_ref(filter).apply1(path.into_obj());
    lean_types::Boxed::<bool>::cast_ref(&r).get()
}

#[allow(dead_code)]
fn _uses(_: FilePath) {}

/// `FilePath.withExtension p ext`: the file name's last extension replaced (or dropped).
fn with_extension_str(p: &str, ext: &str) -> String {
    let Some(fname) = crate::config::module::file_name(p) else {
        return p.to_string();
    };
    let stem = match fname.rfind('.') {
        Some(0) | None => fname,
        Some(i) => &fname[..i],
    };
    let new = if ext.is_empty() {
        stem.to_string()
    } else {
        format!("{stem}.{ext}")
    };
    match crate::config::module::parent(p) {
        None => new,
        Some(par) => crate::config::module::join(&par, &new),
    }
}

// ----- Workspace-wide lookups (`Lake.Config.Workspace`): each package in order, the root first.

fn packages(ws: &Obj) -> &LArray<Obj> {
    LArray::cast_ref(field(ws, 4))
}

fn find_some_pkg(ws: &Obj, f: impl Fn(&Obj) -> Option<Obj>) -> LOption<Obj> {
    LOption::from_option(packages(ws).iter().find_map(f))
}

/// `Lake.Workspace.findModule? mod self`: the first of [`workspace_find_modules`] (the packages in
/// the same order).
#[lean_obj::lean_export("Lake.Workspace.findModule?", boxed)]
pub fn workspace_find_module_q(m: Name, ws: &Obj) -> LOption<Obj> {
    LOption::from_option(workspace_find_modules(m, ws).iter().next().cloned())
}

/// `Lake.Workspace.findModules mod self`: the module in every package that has it. spec 031
/// FR122: answered once per module name for a workspace ([`Known`]).
#[lean_obj::lean_export("Lake.Workspace.findModules", boxed)]
pub fn workspace_find_modules(m: Name, ws: &Obj) -> LArray<Obj> {
    Finds::of(ws).modules(&m)
}

/// A workspace, for whoever looks for many modules in it, a file's imports say. (To take hold of what's known of it for each of them anew, all threads of a build write one word.)
pub(crate) struct Finds<'a> {
    ws: &'a Obj,
    known: Arc<Known>,
}

impl<'a> Finds<'a> {
    pub(crate) fn of(ws: &'a Obj) -> Finds<'a> {
        let known = known_of(ws);
        Finds { ws, known }
    }

    /// [`workspace_find_modules`].
    fn modules(&self, m: &Name) -> LArray<Obj> {
        let key = NameKey::of(m);
        if let Some(found) = self.known.modules.get(&key) {
            return LArray::cast_ref(found.get()).clone();
        }
        let mods = LArray::from_vec(
            packages(self.ws)
                .iter()
                .filter_map(|p| package_find_module(m, p))
                .collect(),
        );
        let found = Shared::new(mods.as_obj().clone());
        self.known.modules.insert(key, found);
        mods
    }

    /// [`workspace_find_imported`].
    pub(crate) fn imported(&self, m: &Name, own: Option<&Name>) -> LArray<Obj> {
        let of_libraries = self.modules(m);
        if !of_libraries.is_empty() {
            return of_libraries;
        }
        let same = lean_types::externs::init::prelude::name_beq;
        let roots = self.roots();
        let of_name = roots.iter().filter(|r| same(name(field(r.get(), 1)), m));
        let key = |r: &Obj| name(field(field(field(r, 0), 0), 2)).clone();
        let mut found: Vec<Obj> = Vec::new();
        for r in of_name {
            // (one of a package)
            if !found.iter().any(|f| same(&key(f), &key(r.get()))) {
                found.push(r.get().clone());
            }
        }
        let its = found
            .iter()
            .position(|r| own.is_some_and(|own| same(&key(r), own)));
        LArray::from_vec(its.map_or(found.clone(), |i| vec![found[i].clone()]))
    }

    /// The roots of the workspace's executables, as [`imported_root`]s, those of its first package first and of a package's last
    /// target first, as Lake looks through them.
    fn roots(&self) -> &[Shared<Obj>] {
        let of = |p: &Obj| {
            let exes = config_targets_of(&lean_exe_kind(), p).into_iter().rev();
            exes.map(|e| Shared::new(imported_root(&e, &root_of(&e))))
                .collect::<Vec<_>>()
        };
        let all = || packages(self.ws).iter().flat_map(of).collect();
        self.known.roots.get_or_init(all)
    }
}

/// The root `root` of the executable `exe`, as an import means it: the module of a library that has it and no other. (The one of
/// [`to_lean_lib_of`] has none: a shared library of it would be empty.)
fn imported_root(exe: &Obj, root: &Obj) -> Obj {
    let mut lib = to_lean_lib_of(exe);
    let glob = Obj::new_ctor(0, [field(root, 1).clone()], 0).finish();
    let globs = LArray::from_vec(vec![glob]).into_obj();
    let mut of = lib.make_mut().expect("a LeanLib");
    let mut config = of.take(2);
    config.make_mut().expect("a LeanLibConfig").set(3, globs);
    of.set(2, config);
    Obj::new_ctor(0, [lib, field(root, 1).clone()], 0).finish()
}

/// Whether `kind` is the kind of executables.
pub(crate) fn is_an_exe(kind: &Name) -> bool {
    lean_types::externs::init::prelude::name_beq(kind, &lean_exe_kind())
}

/// Whether the module `m` is the root of an executable, as [`workspace_find_imported`] gives it.
pub(crate) fn is_a_root(m: &Obj) -> bool {
    let lib = field(m, 0);
    LArray::<Obj>::cast_ref(field(field(lib, 2), 2)).is_empty()
        && find_config_target(&lean_exe_kind(), name(field(lib, 1)), field(lib, 0)).is_some()
}

/// spec 031 FR138: the modules that an import of `m` means in a module of the package of key `own`: the libraries'
/// ([`workspace_find_modules`]), else the root of an executable of that package, else those of the others' executables. Lake builds
/// a root into its package's library directory, where `lean` finds it by that name; stock Lake doesn't look for it, and
/// neither builds it before its importer nor builds that one again once it has changed. (`Main` is the root of an executable
/// in many a package: an importer means its own.)
pub fn workspace_find_imported(m: Name, own: Option<&Name>, ws: &Obj) -> LArray<Obj> {
    Finds::of(ws).imported(&m, own)
}

/// What is known of the workspace last asked, kept with it (so that no other workspace takes its address). Its packages and their
/// targets don't change once it's loaded. All threads of a build ask at the same moment, twice for each import of each module.
struct Known {
    ws: Shared<Obj>,
    /// spec 031 FR122: the answers of [`workspace_find_modules`], by the module's name. (Mathlib: about 180,000 lookups of 9,117 names,
    /// each making every package's library targets and matching their globs.)
    modules: Shares<NameKey, Shared<Obj>>,
    roots: OnceLock<Vec<Shared<Obj>>>,
    /// spec 031 FR138: the first parts of names below which every module is of Lean's own library, no package having one
    /// (`crate::build::nobodys`).
    leans: Shares<slean_base::names::Name, ()>,
}

static KNOWN: slean_base::sync::RwLock<Option<Arc<Known>>> = slean_base::sync::RwLock::new(None);

/// What's known of the workspace `ws`.
fn known_of(ws: &Obj) -> Arc<Known> {
    let its = |known: &Option<Arc<Known>>| known.clone().filter(|k| k.ws.get().ptr_eq(ws));
    let there = its(&KNOWN.read().unwrap_or_else(|e| e.into_inner()));
    there.unwrap_or_else(|| {
        let mut known = KNOWN.write().unwrap_or_else(|e| e.into_inner());
        its(&known).unwrap_or_else(|| {
            let new = Arc::new(Known {
                ws: Shared::new(ws.clone()),
                modules: Shares::new(),
                roots: OnceLock::new(),
                leans: Shares::new(),
            });
            *known = Some(new.clone());
            new
        })
    })
}

/// A name of Lean's as a key of a table that all threads look into. (Its hash is in it, and none is written out: a build asks for each import of each module.)
pub(crate) struct NameKey(Shared<Obj>);

impl NameKey {
    pub(crate) fn of(name: &Name) -> NameKey {
        NameKey(Shared::new(name.as_obj().clone()))
    }
}

impl PartialEq for NameKey {
    fn eq(&self, o: &NameKey) -> bool {
        lean_types::externs::init::prelude::name_beq(name(self.0.get()), name(o.0.get()))
    }
}
impl Eq for NameKey {}
impl std::hash::Hash for NameKey {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        h.write_u64(NameApi::hash(name(self.0.get())));
    }
}

/// Whether every module below `root` is known to be of Lean's own library.
pub(crate) fn is_known_as_leans(root: &slean_base::names::Name, ws: &Obj) -> bool {
    known_of(ws).leans.look(root, |its| its.is_some())
}

/// Notes that every module below `root` is of Lean's own library.
pub(crate) fn note_as_leans(root: slean_base::names::Name, ws: &Obj) {
    known_of(ws).leans.insert(root, ());
}

/// `Lake.Workspace.findTargetModule? mod self`.
#[lean_obj::lean_export("Lake.Workspace.findTargetModule?", boxed)]
pub fn workspace_find_target_module_q(m: Name, ws: &Obj) -> LOption<Obj> {
    find_some_pkg(ws, |p| package_find_target_module(&m, p))
}

/// `Lake.Workspace.findModuleBySrc? path self`.
#[lean_obj::lean_export("Lake.Workspace.findModuleBySrc?", boxed)]
pub fn workspace_find_module_by_src_q(path: FilePath, ws: &Obj) -> LOption<Obj> {
    find_some_pkg(ws, |p| package_find_module_by_src(&path, p))
}

/// `Lake.Workspace.findLeanLib? name self`.
#[lean_obj::lean_export("Lake.Workspace.findLeanLib?", boxed)]
pub fn workspace_find_lean_lib_q(n: &Name, ws: &Obj) -> LOption<Obj> {
    find_some_pkg(ws, |p| find_config_target(&lean_lib_kind(), n, p))
}

/// `Lake.Workspace.findLeanExe? name self`.
#[lean_obj::lean_export("Lake.Workspace.findLeanExe?", boxed)]
pub fn workspace_find_lean_exe_q(n: &Name, ws: &Obj) -> LOption<Obj> {
    find_some_pkg(ws, |p| find_config_target(&lean_exe_kind(), n, p))
}

/// `Lake.Workspace.findExternLib? name self`.
#[lean_obj::lean_export("Lake.Workspace.findExternLib?", boxed)]
pub fn workspace_find_extern_lib_q(n: &Name, ws: &Obj) -> LOption<Obj> {
    find_some_pkg(ws, |p| find_config_target(&extern_lib_kind(), n, p))
}

fn sigma(a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(0, [a, b], 0).finish()
}

/// `Lake.Workspace.findTargetConfig? name self`: the first package with that target, and its
/// configuration.
#[lean_obj::lean_export("Lake.Workspace.findTargetConfig?", boxed)]
pub fn workspace_find_target_config_q(n: &Name, ws: &Obj) -> LOption<Obj> {
    find_some_pkg(ws, |p| {
        find_target_config_q(n, p)
            .get()
            .map(|cfg| sigma(p.clone(), cfg.clone()))
    })
}

/// `Lake.Workspace.findTargetDecl? name self`.
#[lean_obj::lean_export("Lake.Workspace.findTargetDecl?", boxed)]
pub fn workspace_find_target_decl_q(n: &Name, ws: &Obj) -> LOption<Obj> {
    find_some_pkg(ws, |p| {
        name_map_get(field(p, 16), n).map(|d| sigma(p.clone(), d.clone()))
    })
}

/// `Lake.Workspace.findScript? script self`: the first package's script of that name.
#[lean_obj::lean_export("Lake.Workspace.findScript?", boxed)]
pub fn workspace_find_script_q(script: &Name, ws: &Obj) -> LOption<Obj> {
    find_some_pkg(ws, |p| name_map_get(field(p, 19), script).cloned())
}

/// `Lake.Workspace.isLocalModule mod self`.
#[lean_obj::lean_export("Lake.Workspace.isLocalModule", boxed)]
pub fn workspace_is_local_module(m: &Name, ws: &Obj) -> bool {
    packages(ws).iter().any(|p| is_local_module(m, p))
}

/// `Lake.Workspace.isBuildableModule mod self`.
#[lean_obj::lean_export("Lake.Workspace.isBuildableModule", boxed)]
pub fn workspace_is_buildable_module(m: &Name, ws: &Obj) -> bool {
    packages(ws).iter().any(|p| is_buildable_module(m, p))
}

/// `Lake.Workspace.findPackageByKey? keyName self`.
#[lean_obj::lean_export("Lake.Workspace.findPackageByKey?")]
pub fn find_package_by_key_q(key: Name, ws: Obj) -> LOption<Obj> {
    LOption::from_option(name_map_get(field(&ws, 5), &key).cloned())
}

/// `Lake.Workspace.findPackage?` (deprecated): `findPackageByKey?`.
#[lean_obj::lean_export("Lake.Workspace.findPackage?")]
pub fn find_package_q(n: Name, ws: Obj) -> LOption<Obj> {
    find_package_by_key_q(n, ws)
}

/// `Lake.Workspace.findCacheService? ws service` (v4.37): the service of that name the system
/// Lake configuration's `cache.service` entries configure, else the first package's
/// (`cache_service` entries; `Package.cacheServices` is field 18).
pub fn find_cache_service_q(ws: &Obj, service: LString) -> LOption<Obj> {
    let key = Name::str(Name::anonymous(), service);
    if let Some(s) = name_map_get(field(field(ws, 1), 3), &key) {
        return LOption::some(s.clone());
    }
    find_some_pkg(ws, |p| name_map_get(field(p, 18), &key).cloned())
}

/// `Lake.Workspace.findCacheService?` itself (v4.37 takes the workspace owned).
#[lean_obj::lean_export("Lake.Workspace.findCacheService?")]
pub fn find_cache_service_q_owned(ws: Obj, service: LString) -> LOption<Obj> {
    find_cache_service_q(&ws, service)
}

/// `Lake.Workspace.findFacetConfig? name self`.
#[lean_obj::lean_export("Lake.Workspace.findFacetConfig?", boxed)]
pub fn find_facet_config_q(n: &Name, ws: &Obj) -> LOption<Obj> {
    LOption::from_option(name_map_get(field(ws, 6), n).cloned())
}

/// `FacetConfig.toKind? kind`: the configuration if its kind (field 0) is `kind`.
fn facet_of_kind(n: &Name, ws: &Obj, kind: &str) -> LOption<Obj> {
    let r = name_map_get(field(ws, 6), n)
        .filter(|cfg| {
            lean_types::externs::init::prelude::name_beq(name(field(cfg, 0)), &simple(kind))
        })
        .cloned();
    LOption::from_option(r)
}

/// `Lake.Workspace.findModuleFacetConfig? name self`.
#[lean_obj::lean_export("Lake.Workspace.findModuleFacetConfig?", boxed)]
pub fn find_module_facet_config_q(n: &Name, ws: &Obj) -> LOption<Obj> {
    facet_of_kind(n, ws, "module")
}

/// `Lake.Workspace.findPackageFacetConfig? name self`.
#[lean_obj::lean_export("Lake.Workspace.findPackageFacetConfig?", boxed)]
pub fn find_package_facet_config_q(n: &Name, ws: &Obj) -> LOption<Obj> {
    facet_of_kind(n, ws, "package")
}

/// `Lake.Workspace.findLibraryFacetConfig? name self`.
#[lean_obj::lean_export("Lake.Workspace.findLibraryFacetConfig?", boxed)]
pub fn find_library_facet_config_q(n: &Name, ws: &Obj) -> LOption<Obj> {
    facet_of_kind(n, ws, "lean_lib")
}

/// `Lake.Package.defaultTargetRoots`: the root modules of the default targets that are
/// libraries or executables.
#[lean_obj::lean_export("Lake.Package.defaultTargetRoots", boxed)]
pub fn package_default_target_roots(pkg: &Obj) -> LArray<Name> {
    let mut out = Vec::new();
    for t in LArray::<Name>::cast_ref(field(pkg, 17)).iter() {
        if let Some(lib) = find_config_target(&lean_lib_kind(), t, pkg) {
            out.extend(crate::config::lean_lib::roots(&lib).iter().cloned());
        } else if let Some(exe) = find_config_target(&lean_exe_kind(), t, pkg) {
            out.push(name(field(field(&exe, 2), 2)).clone());
        }
    }
    LArray::from_vec(out)
}

/// `Lake.Workspace.defaultTargetRoots`: the root package's.
#[lean_obj::lean_export("Lake.Workspace.defaultTargetRoots", boxed)]
pub fn workspace_default_target_roots(ws: &Obj) -> LArray<Name> {
    let root = packages(ws)
        .iter()
        .next()
        .expect("a workspace has its root");
    package_default_target_roots(root)
}

/// `OpaqueWorkspace.unsafeGet` and `unsafeMk`: the workspace itself.
#[lean_obj::lean_export(
    "_private.Lake.Config.Workspace.0.Lake.OpaqueWorkspace.unsafeGet",
    boxed
)]
pub fn opaque_workspace_unsafe_get(w: &Obj) -> Obj {
    w.clone()
}

/// `OpaqueWorkspace.unsafeMk`.
#[lean_obj::lean_export(
    "_private.Lake.Config.Workspace.0.Lake.OpaqueWorkspace.unsafeMk",
    boxed
)]
pub fn opaque_workspace_unsafe_mk(w: &Obj) -> Obj {
    w.clone()
}

// ----- Workspace updates: packages and facet configurations (name maps updated with
// lean-containers into the structure Lean's insertion builds).

fn with_field(o: &Obj, i: usize, v: Obj) -> Obj {
    let mut o = o.clone();
    o.make_mut().expect("a structure").set(i, v);
    o
}

fn name_map_insert(map: &Obj, k: Name, v: Obj) -> Obj {
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::TreeMapExt;
    TreeMap::<Name, Obj>::from_obj(map.clone())
        .insert(slean_rt::containers::name::quick_cmp, k, v)
        .into_obj()
}

/// `Lake.FacetConfigMap.insert cfg self`: the configuration under its name.
#[lean_obj::lean_export("Lake.FacetConfigMap.insert")]
pub fn facet_config_map_insert(n: Name, cfg: Obj, map: Obj) -> Obj {
    name_map_insert(&map, n, cfg)
}

/// `Lake.Workspace.addFacetConfig cfg self`.
#[lean_obj::lean_export("Lake.Workspace.addFacetConfig")]
pub fn add_facet_config(n: Name, cfg: Obj, ws: Obj) -> Obj {
    let map = name_map_insert(field(&ws, 6), n, cfg);
    with_field(&ws, 6, map)
}

/// `Lake.Workspace.addModuleFacetConfig cfg self` (its `FacetConfig` is the configuration).
#[lean_obj::lean_export("Lake.Workspace.addModuleFacetConfig")]
pub fn add_module_facet_config(n: Name, cfg: Obj, ws: Obj) -> Obj {
    add_facet_config(n, cfg, ws)
}

/// `Lake.Workspace.addPackageFacetConfig cfg self`.
#[lean_obj::lean_export("Lake.Workspace.addPackageFacetConfig")]
pub fn add_package_facet_config(n: Name, cfg: Obj, ws: Obj) -> Obj {
    add_facet_config(n, cfg, ws)
}

/// `Lake.Workspace.addLibraryFacetConfig cfg self`.
#[lean_obj::lean_export("Lake.Workspace.addLibraryFacetConfig")]
pub fn add_library_facet_config(n: Name, cfg: Obj, ws: Obj) -> Obj {
    add_facet_config(n, cfg, ws)
}

/// `Lake.Workspace.addPackage' pkg self`: the package pushed and mapped by its key name.
#[lean_obj::lean_export("Lake.Workspace.addPackage'", erased = [2, 3])]
pub fn add_package_prime(pkg: Obj, ws: Obj) -> Obj {
    let key = name(field(&pkg, 2)).clone();
    let pkgs = LArray::<Obj>::cast_ref(field(&ws, 4))
        .clone()
        .push(pkg.clone());
    let map = name_map_insert(field(&ws, 5), key, pkg);
    with_field(&with_field(&ws, 4, pkgs.into_obj()), 5, map)
}

/// `Lake.Workspace.addPackage pkg self`: the package at the next index, with no dependencies
/// indexed yet (`wsIdx` is field 0, `depIdxs` field 13).
#[lean_obj::lean_export("Lake.Workspace.addPackage")]
pub fn add_package(pkg: Obj, ws: Obj) -> Obj {
    let idx = lean_obj::Nat::from_u64(packages(&ws).len() as u64).into_obj();
    let pkg = with_field(
        &with_field(&pkg, 0, idx),
        13,
        LArray::<Obj>::new().into_obj(),
    );
    add_package_prime(pkg, ws)
}

/// `Lake.Workspace.addPackage'._redArg`: [`add_package_prime`] without the erased proofs.
#[lean_obj::lean_export("Lake.Workspace.addPackage'._redArg")]
pub fn add_package_prime_red_arg(pkg: Obj, ws: Obj) -> Obj {
    add_package_prime(pkg, ws)
}

// ----- `Lake.LeanExeConfig`'s `configuration` code (`src/lake/Lake/Config/LeanExeConfig.lean`):
// each field's `ConfigProj` of get, set, modify and default closures (`<field>._proj`, also the
// field's `instConfigField`), `instConfigFields`, `toLeanConfig.instConfigParent` and
// `instEmptyCollection`. A `LeanExeConfig name` holds the objects `toLeanConfig` 0, `srcDir` 1,
// `root` 2, `exeName` 3, `needs` 4, `extraDepTargets` 5, `nativeFacets` 6 and the byte
// `supportInterpreter` 0. A field whose default does not read the executable's name has its
// projection built without it (`._redArg`), once (spec 002 FR16: the original's closed terms);
// `root` and `exeName` close their default over the name.

/// The name of the program that the target `name` is, where the configuration has none: `name.toStringWithSep "-" (escape := false)`.
fn exe_name(name: &Name) -> LString {
    slean_init::core_data::init::data::to_string::name::to_string_with_sep(
        "-",
        false,
        name,
        &mut |_| false,
    )
}

/// The closed terms of `LeanExeConfig`'s defaults, built once (spec 002 FR16).
mod exe_defaults {
    use lean_obj::{LArray, LString, LeanLazy, Obj, Value};

    static SRC_DIR: LeanLazy<Obj> = LeanLazy::new(|| LString::new(".").into_obj());
    static EMPTY: LeanLazy<Obj> = LeanLazy::new(|| LArray::<Obj>::new().into_obj());
    static LEAN_CONFIG: LeanLazy<Obj> =
        LeanLazy::new(crate::config::lean_config::inst_inhabited_lean_config);

    lean_obj::import! {
        /// `instInhabitedLeanExeConfig.default`'s `nativeFacets`: `fun shouldExport => #[…]`.
        pap fn native_facets_pap() -> lean_obj::closure::Closure = "l_Lake_instInhabitedLeanExeConfig_default___lam__0___boxed" / 1;
    }
    static NATIVE_FACETS: LeanLazy<Obj> = LeanLazy::new(|| native_facets_pap().into_obj());

    /// `srcDir`'s default, `"."`.
    pub fn src_dir() -> Obj {
        SRC_DIR.get().clone()
    }

    /// The empty array (the default of `needs` and `extraDepTargets`).
    pub fn empty() -> Obj {
        EMPTY.get().clone()
    }

    /// `toLeanConfig`'s default: the `LeanConfig` of default values.
    pub fn lean_config() -> Obj {
        LEAN_CONFIG.get().clone()
    }

    /// The default `nativeFacets` function.
    pub fn native_facets() -> Obj {
        NATIVE_FACETS.get().clone()
    }
}

/// The closures of `LeanExeConfig`'s field projections, exported for the projections' paps
/// (`<field>._proj._lam_N`, or `<field>._proj._redArg._lam_N` for a default that does not read
/// the name).
pub mod lean_exe_config_lams {
    use lean_obj::{LArray, Obj, Value};

    crate::config::lean_config::obj_field_lams!("LeanExeConfig.toLeanConfig": #[lean_obj::lean_export("Lake.LeanExeConfig.toLeanConfig._proj._redArg._lam_0", boxed)] to_lean_config_get, #[lean_obj::lean_export("Lake.LeanExeConfig.toLeanConfig._proj._redArg._lam_1")] to_lean_config_set, #[lean_obj::lean_export("Lake.LeanExeConfig.toLeanConfig._proj._redArg._lam_2")] to_lean_config_modify = 0);
    crate::config::lean_config::obj_field_lams!("LeanExeConfig.srcDir": #[lean_obj::lean_export("Lake.LeanExeConfig.srcDir._proj._redArg._lam_0", boxed)] src_dir_get, #[lean_obj::lean_export("Lake.LeanExeConfig.srcDir._proj._redArg._lam_1")] src_dir_set, #[lean_obj::lean_export("Lake.LeanExeConfig.srcDir._proj._redArg._lam_2")] src_dir_modify = 1);
    crate::config::lean_config::obj_field_lams!("LeanExeConfig.root": #[lean_obj::lean_export("Lake.LeanExeConfig.root._proj._lam_0", boxed)] root_get, #[lean_obj::lean_export("Lake.LeanExeConfig.root._proj._lam_1")] root_set, #[lean_obj::lean_export("Lake.LeanExeConfig.root._proj._lam_2")] root_modify = 2);
    crate::config::lean_config::obj_field_lams!("LeanExeConfig.exeName": #[lean_obj::lean_export("Lake.LeanExeConfig.exeName._proj._lam_0", boxed)] exe_name_get, #[lean_obj::lean_export("Lake.LeanExeConfig.exeName._proj._lam_1")] exe_name_set, #[lean_obj::lean_export("Lake.LeanExeConfig.exeName._proj._lam_2")] exe_name_modify = 3);
    crate::config::lean_config::obj_field_lams!("LeanExeConfig.needs": #[lean_obj::lean_export("Lake.LeanExeConfig.needs._proj._redArg._lam_0", boxed)] needs_get, #[lean_obj::lean_export("Lake.LeanExeConfig.needs._proj._redArg._lam_1")] needs_set, #[lean_obj::lean_export("Lake.LeanExeConfig.needs._proj._redArg._lam_2")] needs_modify = 4);
    crate::config::lean_config::obj_field_lams!("LeanExeConfig.extraDepTargets": #[lean_obj::lean_export("Lake.LeanExeConfig.extraDepTargets._proj._redArg._lam_0", boxed)] extra_dep_targets_get, #[lean_obj::lean_export("Lake.LeanExeConfig.extraDepTargets._proj._redArg._lam_1")] extra_dep_targets_set, #[lean_obj::lean_export("Lake.LeanExeConfig.extraDepTargets._proj._redArg._lam_2")] extra_dep_targets_modify = 5);
    crate::config::lean_config::u8_field_lams!("LeanExeConfig.supportInterpreter": #[lean_obj::lean_export("Lake.LeanExeConfig.supportInterpreter._proj._redArg._lam_0", boxed)] support_interpreter_get, #[lean_obj::lean_export("Lake.LeanExeConfig.supportInterpreter._proj._redArg._lam_1", boxed)] support_interpreter_set, #[lean_obj::lean_export("Lake.LeanExeConfig.supportInterpreter._proj._redArg._lam_2")] support_interpreter_modify = 0);

    /// The set closure of `nativeFacets` (`_proj._redArg._lam_1`).
    #[lean_obj::lean_export("Lake.LeanExeConfig.nativeFacets._proj._redArg._lam_1")]
    pub fn native_facets_set(v: Obj, cfg: Obj) -> Obj {
        crate::config::lean_config::proj_set_obj(v, cfg, 6)
    }

    /// The modify closure of `nativeFacets` (`_proj._redArg._lam_2`).
    #[lean_obj::lean_export("Lake.LeanExeConfig.nativeFacets._proj._redArg._lam_2")]
    pub fn native_facets_modify(f: Obj, cfg: Obj) -> Obj {
        crate::config::lean_config::proj_modify_obj(f, cfg, 6)
    }

    /// The get closure of `nativeFacets` (`_proj._redArg._lam_0`), eta-expanded:
    /// `cfg.nativeFacets shouldExport`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.nativeFacets._proj._redArg._lam_0", boxed)]
    pub fn native_facets_get(cfg: Obj, should_export: u8) -> Obj {
        let f = crate::config::lean_config::proj_get_obj(&cfg, 6);
        drop(cfg);
        lean_obj::closure::Closure::from_obj(f)
            .into_apply(vec![Obj::boxed(usize::from(should_export))])
    }

    /// `nativeFacets`'s default (`_proj._redArg._lam_3`), eta-expanded:
    /// `#[if shouldExport then Module.oExportFacet else Module.oFacet]`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.nativeFacets._proj._redArg._lam_3", boxed)]
    pub fn native_facets_default(_cfg: &Obj, should_export: u8) -> Obj {
        let facet = if should_export != 0 {
            crate::build::facet_names::module_o_export_facet()
        } else {
            crate::build::facet_names::module_o_facet()
        };
        LArray::from_vec(vec![facet]).into_obj()
    }

    /// `toLeanConfig`'s default: the `LeanConfig` of default values.
    #[lean_obj::lean_export("Lake.LeanExeConfig.toLeanConfig._proj._redArg._lam_3", boxed)]
    pub fn to_lean_config_default(_cfg: &Obj) -> Obj {
        super::exe_defaults::lean_config()
    }

    /// `srcDir`'s default (`"."`).
    #[lean_obj::lean_export("Lake.LeanExeConfig.srcDir._proj._redArg._lam_3", boxed)]
    pub fn src_dir_default(_cfg: &Obj) -> Obj {
        super::exe_defaults::src_dir()
    }

    /// `root`'s default (`_proj._lam_3`, over the executable's name): the name.
    #[lean_obj::lean_export("Lake.LeanExeConfig.root._proj._lam_3", boxed)]
    pub fn root_default(name: &Obj, _cfg: &Obj) -> Obj {
        name.clone()
    }

    /// `exeName`'s default (`_proj._lam_3`, over the executable's name):
    /// `name.toStringWithSep "-" (escape := false)`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.exeName._proj._lam_3", boxed)]
    pub fn exe_name_default(name: Obj, _cfg: &Obj) -> Obj {
        let n = lean_types::init::prelude::Name::from_obj(name);
        super::exe_name(&n).into_obj()
    }

    /// `needs`'s default (`#[]`).
    #[lean_obj::lean_export("Lake.LeanExeConfig.needs._proj._redArg._lam_3", boxed)]
    pub fn needs_default(_cfg: &Obj) -> Obj {
        super::exe_defaults::empty()
    }

    /// `extraDepTargets`'s default (`#[]`).
    #[lean_obj::lean_export("Lake.LeanExeConfig.extraDepTargets._proj._redArg._lam_3", boxed)]
    pub fn extra_dep_targets_default(_cfg: &Obj) -> Obj {
        super::exe_defaults::empty()
    }

    /// `supportInterpreter`'s default (`false`).
    #[lean_obj::lean_export("Lake.LeanExeConfig.supportInterpreter._proj._redArg._lam_3", boxed)]
    pub fn support_interpreter_default(_cfg: &Obj) -> u8 {
        0
    }
}

/// A field's `ConfigProj` over closures of no captured values, built once.
macro_rules! exe_config_proj {
    ($(#[$doc:meta])* $f:ident / $st:ident: $(#[$g_lean:meta])* $g:ident = $gs:tt / $ga:tt, $(#[$s_lean:meta])* $s:ident = $ss:tt, $(#[$m_lean:meta])* $m:ident = $ms:tt, $(#[$d_lean:meta])* $d:ident = $ds:tt / $da:tt;) => {
        lean_obj::import! {
            pap $(#[$g_lean])* fn $g() -> lean_obj::closure::Closure = $gs / $ga;
            pap $(#[$s_lean])* fn $s() -> lean_obj::closure::Closure = $ss / 2;
            pap $(#[$m_lean])* fn $m() -> lean_obj::closure::Closure = $ms / 2;
            pap $(#[$d_lean])* fn $d() -> lean_obj::closure::Closure = $ds / $da;
        }
        static $st: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
            crate::config::lean_config::config_proj(
                $g().into_obj(),
                $s().into_obj(),
                $m().into_obj(),
                $d().into_obj(),
            )
        });
        $(#[$doc])*
        pub fn $f() -> Obj {
            $st.get().clone()
        }
    };
}

exe_config_proj! {
    /// `Lake.LeanExeConfig.toLeanConfig._proj._redArg`, also `toLeanConfig.instConfigParent`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.toLeanConfig._proj._redArg", world, boxed)] exe_to_lean_config_proj_red_arg / EXE_TO_LEAN_CONFIG_PROJ: exe_to_lean_config_get = "l_Lake_LeanExeConfig_toLeanConfig___proj___redArg___lam__0___boxed" / 1, exe_to_lean_config_set = "l_Lake_LeanExeConfig_toLeanConfig___proj___redArg___lam__1", exe_to_lean_config_modify = "l_Lake_LeanExeConfig_toLeanConfig___proj___redArg___lam__2", exe_to_lean_config_default = "l_Lake_LeanExeConfig_toLeanConfig___proj___redArg___lam__3___boxed" / 1;
}
exe_config_proj! {
    /// `Lake.LeanExeConfig.srcDir._proj._redArg`, also `srcDir.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.srcDir._proj._redArg", world, boxed)] exe_src_dir_proj_red_arg / EXE_SRC_DIR_PROJ: exe_src_dir_get = "l_Lake_LeanExeConfig_srcDir___proj___redArg___lam__0___boxed" / 1, exe_src_dir_set = "l_Lake_LeanExeConfig_srcDir___proj___redArg___lam__1", exe_src_dir_modify = "l_Lake_LeanExeConfig_srcDir___proj___redArg___lam__2", exe_src_dir_default = "l_Lake_LeanExeConfig_srcDir___proj___redArg___lam__3___boxed" / 1;
}
exe_config_proj! {
    /// `Lake.LeanExeConfig.needs._proj._redArg`, also `needs.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.needs._proj._redArg", world, boxed)] exe_needs_proj_red_arg / EXE_NEEDS_PROJ: exe_needs_get = "l_Lake_LeanExeConfig_needs___proj___redArg___lam__0___boxed" / 1, exe_needs_set = "l_Lake_LeanExeConfig_needs___proj___redArg___lam__1", exe_needs_modify = "l_Lake_LeanExeConfig_needs___proj___redArg___lam__2", exe_needs_default = "l_Lake_LeanExeConfig_needs___proj___redArg___lam__3___boxed" / 1;
}
exe_config_proj! {
    /// `Lake.LeanExeConfig.extraDepTargets._proj._redArg`, also `extraDepTargets.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.extraDepTargets._proj._redArg", world, boxed)] exe_extra_dep_targets_proj_red_arg / EXE_EXTRA_DEP_TARGETS_PROJ: exe_extra_dep_targets_get = "l_Lake_LeanExeConfig_extraDepTargets___proj___redArg___lam__0___boxed" / 1, exe_extra_dep_targets_set = "l_Lake_LeanExeConfig_extraDepTargets___proj___redArg___lam__1", exe_extra_dep_targets_modify = "l_Lake_LeanExeConfig_extraDepTargets___proj___redArg___lam__2", exe_extra_dep_targets_default = "l_Lake_LeanExeConfig_extraDepTargets___proj___redArg___lam__3___boxed" / 1;
}
exe_config_proj! {
    /// `Lake.LeanExeConfig.supportInterpreter._proj._redArg`, also
    /// `supportInterpreter.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.supportInterpreter._proj._redArg", world, boxed)] exe_support_interpreter_proj_red_arg / EXE_SUPPORT_INTERPRETER_PROJ: exe_support_interpreter_get = "l_Lake_LeanExeConfig_supportInterpreter___proj___redArg___lam__0___boxed" / 1, exe_support_interpreter_set = "l_Lake_LeanExeConfig_supportInterpreter___proj___redArg___lam__1___boxed", exe_support_interpreter_modify = "l_Lake_LeanExeConfig_supportInterpreter___proj___redArg___lam__2", exe_support_interpreter_default = "l_Lake_LeanExeConfig_supportInterpreter___proj___redArg___lam__3___boxed" / 1;
}
exe_config_proj! {
    /// `Lake.LeanExeConfig.nativeFacets.instConfigField._redArg` (and
    /// `nativeFacets._proj._redArg`): the function field's projection, its get and default
    /// closures eta-expanded over the `shouldExport` flag.
    #[lean_obj::lean_export("Lake.LeanExeConfig.nativeFacets.instConfigField._redArg", world, boxed)] exe_native_facets_proj_red_arg / EXE_NATIVE_FACETS_PROJ: exe_native_facets_get = "l_Lake_LeanExeConfig_nativeFacets___proj___redArg___lam__0___boxed" / 2, exe_native_facets_set = "l_Lake_LeanExeConfig_nativeFacets___proj___redArg___lam__1", exe_native_facets_modify = "l_Lake_LeanExeConfig_nativeFacets___proj___redArg___lam__2", exe_native_facets_default = "l_Lake_LeanExeConfig_nativeFacets___proj___redArg___lam__3___boxed" / 2;
}

/// A closure of no captured values, built once.
macro_rules! shared_pap {
    ($($f:ident / $st:ident = $sym:tt / $n:tt;)*) => {$(
        static $st: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
            lean_obj::import! {
                pap fn pap() -> lean_obj::closure::Closure = $sym / $n;
            }
            pap().into_obj()
        });
        fn $f() -> Obj {
            $st.get().clone()
        }
    )*};
}

shared_pap! {
    exe_root_get / EXE_ROOT_GET = "l_Lake_LeanExeConfig_root___proj___lam__0___boxed" / 1;
    exe_root_set / EXE_ROOT_SET = "l_Lake_LeanExeConfig_root___proj___lam__1" / 2;
    exe_root_modify / EXE_ROOT_MODIFY = "l_Lake_LeanExeConfig_root___proj___lam__2" / 2;
    exe_exe_name_get / EXE_EXE_NAME_GET = "l_Lake_LeanExeConfig_exeName___proj___lam__0___boxed" / 1;
    exe_exe_name_set / EXE_EXE_NAME_SET = "l_Lake_LeanExeConfig_exeName___proj___lam__1" / 2;
    exe_exe_name_modify / EXE_EXE_NAME_MODIFY = "l_Lake_LeanExeConfig_exeName___proj___lam__2" / 2;
}

lean_obj::import! {
    pap fn exe_root_default(name: Obj) -> lean_obj::closure::Closure = "l_Lake_LeanExeConfig_root___proj___lam__3___boxed" / 2;
    pap fn exe_exe_name_default(name: Obj) -> lean_obj::closure::Closure = "l_Lake_LeanExeConfig_exeName___proj___lam__3___boxed" / 2;
}

/// `Lake.LeanExeConfig.root._proj name`, also `root.instConfigField`: the default is the
/// executable's name.
#[lean_obj::lean_export("Lake.LeanExeConfig.root._proj")]
pub fn exe_root_proj(name: Name) -> Obj {
    crate::config::lean_config::config_proj(
        exe_root_get(),
        exe_root_set(),
        exe_root_modify(),
        exe_root_default(name.into_obj()).into_obj(),
    )
}

/// `Lake.LeanExeConfig.exeName._proj name`, also `exeName.instConfigField`: the default is the
/// name joined with `-`.
#[lean_obj::lean_export("Lake.LeanExeConfig.exeName._proj")]
pub fn exe_exe_name_proj(name: Name) -> Obj {
    crate::config::lean_config::config_proj(
        exe_exe_name_get(),
        exe_exe_name_set(),
        exe_exe_name_modify(),
        exe_exe_name_default(name.into_obj()).into_obj(),
    )
}

/// `Lake.LeanExeConfig.root.instConfigField name`: [`exe_root_proj`].
#[lean_obj::lean_export("Lake.LeanExeConfig.root.instConfigField")]
pub fn exe_root_inst_config_field(name: Name) -> Obj {
    exe_root_proj(name)
}

/// `Lake.LeanExeConfig.exeName.instConfigField name`: [`exe_exe_name_proj`].
#[lean_obj::lean_export("Lake.LeanExeConfig.exeName.instConfigField")]
pub fn exe_exe_name_inst_config_field(name: Name) -> Obj {
    exe_exe_name_proj(name)
}

/// The instances' `._redArg`s: the field's projection.
macro_rules! exe_red_arg_inst {
    ($($(#[$doc:meta])* $f:ident = $red:ident;)*) => {
        $(
            $(#[$doc])*
            pub fn $f() -> Obj {
                $red()
            }
        )*
    };
}

exe_red_arg_inst! {
    /// `Lake.LeanExeConfig.toLeanConfig.instConfigParent._redArg`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.toLeanConfig.instConfigParent._redArg", world, boxed)] exe_to_lean_config_inst_config_parent_red_arg = exe_to_lean_config_proj_red_arg;
    /// `Lake.LeanExeConfig.srcDir.instConfigField._redArg`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.srcDir.instConfigField._redArg", world, boxed)] exe_src_dir_inst_config_field_red_arg = exe_src_dir_proj_red_arg;
    /// `Lake.LeanExeConfig.needs.instConfigField._redArg`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.needs.instConfigField._redArg", world, boxed)] exe_needs_inst_config_field_red_arg = exe_needs_proj_red_arg;
    /// `Lake.LeanExeConfig.extraDepTargets.instConfigField._redArg`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.extraDepTargets.instConfigField._redArg", world, boxed)] exe_extra_dep_targets_inst_config_field_red_arg = exe_extra_dep_targets_proj_red_arg;
    /// `Lake.LeanExeConfig.supportInterpreter.instConfigField._redArg`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.supportInterpreter.instConfigField._redArg", world, boxed)] exe_support_interpreter_inst_config_field_red_arg = exe_support_interpreter_proj_red_arg;
}

/// `Lake.LeanExeConfig.<field>.instConfigField name` (and `toLeanConfig.instConfigParent`,
/// `instConfigFields`) for the instances that do not depend on the name.
macro_rules! exe_name_free_inst {
    ($($(#[$doc:meta])* $f:ident = $red:ident;)*) => {
        $(
            $(#[$doc])*
            pub fn $f(_name: &Name) -> Obj {
                $red()
            }
        )*
    };
}

exe_name_free_inst! {
    /// `Lake.LeanExeConfig.toLeanConfig.instConfigParent`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.toLeanConfig.instConfigParent", boxed)] exe_to_lean_config_inst_config_parent = exe_to_lean_config_proj_red_arg;
    /// `Lake.LeanExeConfig.srcDir.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.srcDir.instConfigField", boxed)] exe_src_dir_inst_config_field = exe_src_dir_proj_red_arg;
    /// `Lake.LeanExeConfig.needs.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.needs.instConfigField", boxed)] exe_needs_inst_config_field = exe_needs_proj_red_arg;
    /// `Lake.LeanExeConfig.extraDepTargets.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.extraDepTargets.instConfigField", boxed)] exe_extra_dep_targets_inst_config_field = exe_extra_dep_targets_proj_red_arg;
    /// `Lake.LeanExeConfig.supportInterpreter.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.supportInterpreter.instConfigField", boxed)] exe_support_interpreter_inst_config_field = exe_support_interpreter_proj_red_arg;
    /// `Lake.LeanExeConfig.nativeFacets.instConfigField`.
    #[lean_obj::lean_export("Lake.LeanExeConfig.nativeFacets.instConfigField", boxed)] exe_native_facets_inst_config_field = exe_native_facets_proj_red_arg;
    /// `Lake.LeanExeConfig.instConfigFields`: the structure's fields (`LeanExeConfig._fields`).
    #[lean_obj::lean_export("Lake.LeanExeConfig.instConfigFields", boxed)] exe_inst_config_fields = exe_inst_config_fields_red_arg;
}

/// `Lake.LeanExeConfig.instConfigFields._redArg`: `LeanExeConfig._fields`.
#[lean_obj::lean_export("Lake.LeanExeConfig.instConfigFields._redArg", world, boxed)]
pub fn exe_inst_config_fields_red_arg() -> Obj {
    crate::config::config_target::lean_consts::c_l_lake_leanexeconfig_fields()
}

/// `Lake.LeanExeConfig.instEmptyCollection name`: the configuration of default values, named
/// `name` (its `root`; its `exeName` the name joined with `-`).
#[lean_obj::lean_export("Lake.LeanExeConfig.instEmptyCollection")]
pub fn exe_inst_empty_collection(name: Name) -> Obj {
    let exe_name = exe_name(&name).into_obj();
    let fields = [
        exe_defaults::lean_config(),
        exe_defaults::src_dir(),
        name.into_obj(),
        exe_name,
        exe_defaults::empty(),
        exe_defaults::empty(),
        exe_defaults::native_facets(),
    ];
    // `supportInterpreter := false`
    Obj::new_ctor(0, fields, 1).u8(0, 0).finish()
}

#[cfg(test)]
mod lean_exe_config_tests {
    use super::exe_name;
    use slean_base::name;

    /// spec 002 FR1: `Name.toStringWithSep "-" (escape := false)`, as Lean v4.36.0 writes an
    /// executable's default name (`foo.baz` builds `foo-baz`): the components joined, nothing
    /// escaped, `[anonymous]` alone.
    #[test]
    fn exe_names_join_the_components() {
        let joined = |lit| exe_name(&lean_types::names::of(lit)).as_str().to_string();
        assert_eq!(joined(name!("foo")), "foo");
        assert_eq!(joined(name!("foo.baz")), "foo-baz");
        assert_eq!(joined(name!("a.12.x")), "a-12-x");
        assert_eq!(joined(name!("«a b».c")), "a b-c");
        let anonymous = lean_types::names::object(&slean_base::names::Name::ANONYMOUS);
        assert_eq!(exe_name(&anonymous).as_str(), "[anonymous]");
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_array_append_redarg(a0: lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Array_append___redArg";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_private_init_data_array_basic_0_array_foldlmunsafe_fold(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: usize, a7: usize, a8: lean_obj::Obj) -> lean_obj::Obj = "l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold";
        pap fn p_l_id_instmonad_lam_0_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__0" / 4;
        pap fn p_l_id_instmonad_lam_1_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__1___boxed" / 4;
        pap fn p_l_id_instmonad_lam_2_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__2___boxed" / 2;
        pap fn p_l_id_instmonad_lam_3_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__3" / 4;
        pap fn p_l_id_instmonad_lam_4_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__4___boxed" / 4;
        pap fn p_l_id_instmonad_lam_5_boxed_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__5___boxed" / 4;
        pap fn p_l_id_instmonad_lam_6_0() -> lean_obj::closure::Closure = "l_Id_instMonad___lam__6" / 4;
        pap fn p_l_lake_leanexeconfig_instconfiginfo_lam_0_0() -> lean_obj::closure::Closure = "l_Lake_LeanExeConfig_instConfigInfo___lam__0" / 2;
    }
    lean_obj::global! {
        pub static G_L_LAKE_LEANCONFIG_FIELDS: lean_obj::Obj = "l_Lake_LeanConfig___fields";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.LeanExeConfig._fields", module = "Lake.Config.LeanExeConfig")] pub c_l_lake_leanexeconfig_fields "Lake.LeanExeConfig._fields" = {
        let v297_x_1 = 1u8;
        let v297_x_2 = 0u8;
        let v296_x_1 = s("toLeanConfig");
        let v297_x_3 = f_l_lean_name_mkstr1(v296_x_1.clone());
        let v298_x_1 = ctor(0, [v297_x_3.clone(), v297_x_3.clone()], 2).u8(0, v297_x_2).u8(1, v297_x_1).finish();
        let v293_x_1 = G_L_LAKE_LEANCONFIG_FIELDS.get().clone();
        let v291_x_1 = 0u8;
        let v291_x_2 = 1u8;
        let v290_x_1 = s("nativeFacets");
        let v291_x_3 = f_l_lean_name_mkstr1(v290_x_1.clone());
        let v292_x_1 = ctor(0, [v291_x_3.clone(), v291_x_3.clone()], 2).u8(0, v291_x_2).u8(1, v291_x_1).finish();
        let v287_x_1 = 0u8;
        let v287_x_2 = 1u8;
        let v286_x_1 = s("supportInterpreter");
        let v287_x_3 = f_l_lean_name_mkstr1(v286_x_1.clone());
        let v288_x_1 = ctor(0, [v287_x_3.clone(), v287_x_3.clone()], 2).u8(0, v287_x_2).u8(1, v287_x_1).finish();
        let v282_x_1 = 0u8;
        let v282_x_2 = 1u8;
        let v281_x_1 = s("extraDepTargets");
        let v282_x_3 = f_l_lean_name_mkstr1(v281_x_1.clone());
        let v284_x_1 = ctor(0, [v282_x_3.clone(), v282_x_3.clone()], 2).u8(0, v282_x_2).u8(1, v282_x_1).finish();
        let v278_x_1 = 0u8;
        let v278_x_2 = 1u8;
        let v277_x_1 = s("needs");
        let v278_x_3 = f_l_lean_name_mkstr1(v277_x_1.clone());
        let v279_x_1 = ctor(0, [v278_x_3.clone(), v278_x_3.clone()], 2).u8(0, v278_x_2).u8(1, v278_x_1).finish();
        let v274_x_1 = 0u8;
        let v274_x_2 = 1u8;
        let v273_x_1 = s("exeName");
        let v274_x_3 = f_l_lean_name_mkstr1(v273_x_1.clone());
        let v275_x_1 = ctor(0, [v274_x_3.clone(), v274_x_3.clone()], 2).u8(0, v274_x_2).u8(1, v274_x_1).finish();
        let v302_x_1 = 0u8;
        let v302_x_2 = 1u8;
        let v301_x_1 = s("root");
        let v302_x_3 = f_l_lean_name_mkstr1(v301_x_1.clone());
        let v303_x_1 = ctor(0, [v302_x_3.clone(), v302_x_3.clone()], 2).u8(0, v302_x_2).u8(1, v302_x_1).finish();
        let v294_x_1 = 0u8;
        let v294_x_2 = 1u8;
        let v283_x_1 = s("srcDir");
        let v294_x_3 = f_l_lean_name_mkstr1(v283_x_1.clone());
        let v299_x_1 = ctor(0, [v294_x_3.clone(), v294_x_3.clone()], 2).u8(0, v294_x_2).u8(1, v294_x_1).finish();
        let _x_1 = nat(0);
        let v299_x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v303_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v299_x_2.clone()).push(v299_x_1.clone()));
        let v275_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v303_x_2.clone()).push(v303_x_1.clone()));
        let v279_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v275_x_2.clone()).push(v275_x_1.clone()));
        let v284_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v279_x_2.clone()).push(v279_x_1.clone()));
        let v288_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v284_x_2.clone()).push(v284_x_1.clone()));
        let v292_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v288_x_2.clone()).push(v288_x_1.clone()));
        let v293_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v292_x_2.clone()).push(v292_x_1.clone()));
        let v298_x_2 = f_l_array_append_redarg(v293_x_2.clone(), &v293_x_1);
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v298_x_2.clone()).push(v298_x_1.clone()))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.LeanExeConfig.instConfigInfo", module = "Lake.Config.LeanExeConfig")] pub c_l_lake_leanexeconfig_instconfiginfo "Lake.LeanExeConfig.instConfigInfo" = {
        let x_1 = c_l_lake_leanexeconfig_fields();
        let x_5 = boxed(1);
        let x_6 = c_l_lake_leanexeconfig_instconfiginfo_closed_11();
        match x_6 {
        0 => {
        let x_2 = x_5.clone();
        let x_3 = nat(1);
        ctor(0, [x_1.clone(), x_2.clone(), x_3.clone()], 0).finish()
        }
        1 => {
        let x_7 = c_l_lake_leanexeconfig_instconfiginfo_closed_14();
        let x_2 = x_7.clone();
        let x_3 = nat(1);
        ctor(0, [x_1.clone(), x_2.clone(), x_3.clone()], 0).finish()
        }
        _ => unreachable!("a case with no alternative for its value"),
        }
    } }
    lean_obj::lean_const! { pub(crate) c_l_lake_leanexeconfig_instconfiginfo_closed_0 "Lake.LeanExeConfig.instConfigInfo._closed_0" = {
        let x_1 = c_l_lake_leanexeconfig_fields();
        nat(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::cast_ref(&x_1).len() as u64)
    } }
    /// `Lake.LeanExeConfig.instConfigInfo._closed_11`
    pub(crate) fn c_l_lake_leanexeconfig_instconfiginfo_closed_11() -> u8 {
        let x_1 = c_l_lake_leanexeconfig_instconfiginfo_closed_0();
        let x_2 = lean_obj::Value::into_obj(lean_obj::Nat::from_u64(0));
        (<lean_obj::Nat as lean_obj::Value>::cast_ref(&x_2)
            < <lean_obj::Nat as lean_obj::Value>::cast_ref(&x_1)) as u8
    }
    lean_obj::lean_const! { pub(crate) c_l_lake_leanexeconfig_instconfiginfo_closed_14 "Lake.LeanExeConfig.instConfigInfo._closed_14" = {
        let x_1 = boxed(1);
        let v308_x_1 = c_l_lake_leanexeconfig_instconfiginfo_closed_0();
        let x_2 = <lean_obj::Nat as lean_obj::Value>::cast_ref(&v308_x_1).low_u64() as usize;
        let x_3 = 0usize;
        let x_4 = c_l_lake_leanexeconfig_fields();
        let x_5 = obj(p_l_lake_leanexeconfig_instconfiginfo_lam_0_0());
        let v306_x_1 = obj(p_l_id_instmonad_lam_6_0());
        let v316_x_1 = obj(p_l_id_instmonad_lam_5_boxed_0());
        let v316_x_2 = obj(p_l_id_instmonad_lam_4_boxed_0());
        let v316_x_3 = obj(p_l_id_instmonad_lam_3_0());
        let v316_x_4 = obj(p_l_id_instmonad_lam_2_boxed_0());
        let v315_x_1 = obj(p_l_id_instmonad_lam_1_boxed_0());
        let v315_x_2 = obj(p_l_id_instmonad_lam_0_0());
        let v316_x_5 = ctor(0, [v315_x_2.clone(), v315_x_1.clone()], 0).finish();
        let v306_x_2 = ctor(0, [v316_x_5.clone(), v316_x_4.clone(), v316_x_3.clone(), v316_x_2.clone(), v316_x_1.clone()], 0).finish();
        let x_6 = ctor(0, [v306_x_2.clone(), v306_x_1.clone()], 0).finish();
        f_l_private_init_data_array_basic_0_array_foldlmunsafe_fold(boxed(0), boxed(0), boxed(0), x_6.clone(), x_5.clone(), x_4.clone(), x_3, x_2, x_1.clone())
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "config_target/derived.rs"]
pub mod derived;
