//! Port of Lake's `Lake.Build.Targets` (`src/lake/Lake/Build/Targets.lean`): fetching targets,
//! facets and declared targets as jobs. The monad-generic `*Decl.get` functions stay compiled.
//!
//! A declaration (`KConfigDecl`) holds `[pkg, name, kind, config]`; a facet declaration
//! (`NamedConfigDecl`) holds `[name, config]`. A configuration target holds `[pkg, name,
//! config]`. Packages are found by key name in the build's workspace (`BuildContext` field 1).

use crate::build::fetch::build_info_fetch;
use crate::build::infos;
use crate::build::job_m::Store;
use lean_obj::{Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn name(o: &Obj) -> Name {
    Name::cast_ref(o).clone()
}

fn name_str(n: &Obj) -> String {
    lean_calls::init::data::to_string::name::to_string(Name::cast_ref(n).clone(), true)
        .as_str()
        .to_string()
}

/// `error msg` in `FetchM`: the message logged at error level, failing at its position.
fn error(log: Obj, msg: &str) -> Obj {
    let mut log = crate::util::elog::Log::of(log);
    let failed = log.error(msg);
    log.finish(Err(failed))
}

/// The job of an `EResult` made opaque (`Job.toOpaque`).
fn opaque(r: Obj) -> Obj {
    let c = r.ctor().expect("an EResult");
    if c.tag() != 0 {
        return r;
    }
    let job = crate::build::job_basic::to_opaque(c.field(0).clone());
    Obj::new_ctor(0, [job, c.field(1).clone()], 0).finish()
}

/// `findPackageByKey? key`: the workspace's package of that key name.
fn find_package(ctx: &Obj, key: &Obj) -> Option<Obj> {
    let ws = field(ctx, 1).clone();
    crate::config::config_target::find_package_by_key_q(name(key), ws)
        .get()
        .cloned()
}

macro_rules! fetch_fns {
    ($($(#[$doc:meta])* $fname:ident($($arg:ident: $ty:ty),*) => |$($p:ident),*| $info:expr, $op:ident;)*) => {
        $(
            $(#[$doc])*
            #[allow(unused_parens)]
            #[allow(clippy::too_many_arguments)]
            pub fn $fname(
                $($arg: $ty,)*
                fetch: Obj,
                pkg: &LOption<Obj>,
                stack: &Obj,
                store: &Store,
                ctx: &Obj,
                log: Obj,
            ) -> Obj {
                let info = { let ($($p),*) = ($($arg),*); $info };
                $op(build_info_fetch(info, fetch, pkg, stack, store, ctx, log))
            }
        )*
    };
}

fn id(r: Obj) -> Obj {
    r
}

fetch_fns! {
    /// `Lake.Package.fetchTargetJob self target`: the package's target, as an opaque job.
    fetch_target_job(this: Obj, target: Name) => |this, target| infos::target(target, this), opaque;
    /// `Lake.Package.fetchFacetJob name self`: the package's facet, as an opaque job.
    package_fetch_facet_job(facet: Name, this: Obj) => |facet, this| infos::package_facet(facet, this), opaque;
    /// `Lake.Module.fetchFacetJob name self`: the module's facet, as an opaque job.
    module_fetch_facet_job(facet: Name, this: Obj) => |facet, this| infos::module_facet(facet, this), opaque;
    /// `Lake.LeanLib.fetchFacetJob name self`: the library's facet, as an opaque job.
    lean_lib_fetch_facet_job(facet: Name, this: Obj) => |facet, this| infos::lean_lib_facet(facet, this), opaque;
    /// `Lake.LibraryFacetDecl.fetch lib self`: the declared facet of the library.
    library_facet_decl_fetch(lib: Obj, this: Obj) => |lib, this| infos::lean_lib_facet_core(name(field(&this, 0)), lib), id;
    /// `Lake.ModuleFacetDecl.fetch mod self`: the declared facet of the module.
    module_facet_decl_fetch(m: Obj, this: Obj) => |m, this| infos::module_facet_core(name(field(&this, 0)), m), id;
    /// `Lake.LeanLib.fetch self`: the library's default facet.
    lean_lib_fetch(this: Obj) => |this| infos::lean_lib_default(this), id;
    /// `Lake.LeanExe.fetch self`: the executable.
    lean_exe_fetch(this: Obj) => |this| infos::lean_exe_exe(this), id;
    /// `Lake.InputFile.fetch self`: the input file.
    input_file_fetch(this: Obj) => |this| infos::input_file_default(this), id;
    /// `Lake.InputDir.fetch self`: the input directory.
    input_dir_fetch(this: Obj) => |this| infos::input_dir_default(this), id;
}

/// `Lake.PackageFacetDecl.fetch pkg self`: the declared facet of the package.
#[allow(clippy::too_many_arguments)]
pub fn package_facet_decl_fetch(
    p: Obj,
    this: &Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let info = infos::package_facet_core(name(field(this, 0)), p);
    build_info_fetch(info, fetch, pkg, stack, store, ctx, log)
}

/// A target declaration's package, else Lake's error (`TargetDecl.fetch`'s wording).
fn target_decl_package(this: &Obj, ctx: &Obj, log: Obj) -> Result<(Obj, Obj), Obj> {
    match find_package(ctx, field(this, 0)) {
        Some(p) => Ok((p, log)),
        None => {
            let msg = format!(
                "package '{}' of target '{}' does not exist in workspace",
                name_str(field(this, 0)),
                name_str(field(this, 1))
            );
            Err(error(log, &msg))
        }
    }
}

/// `Lake.TargetDecl.fetch self`: the declared target of its package.
#[allow(clippy::too_many_arguments)]
pub fn target_decl_fetch(
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    match target_decl_package(&this, ctx, log) {
        Ok((p, log)) => {
            let info = infos::target(name(field(&this, 1)), p);
            build_info_fetch(info, fetch, pkg, stack, store, ctx, log)
        }
        Err(r) => r,
    }
}

/// `Lake.TargetDecl.fetchJob self`: the declared target, as an opaque job.
#[allow(clippy::too_many_arguments)]
pub fn target_decl_fetch_job(
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    opaque(target_decl_fetch(this, fetch, pkg, stack, store, ctx, log))
}

/// `KConfigDecl.get self` in `FetchM`: the configuration target of the declaration, its package
/// found by key name.
fn config_decl_get(this: &Obj, ctx: &Obj, log: Obj) -> Result<(Obj, Obj), Obj> {
    match find_package(ctx, field(this, 0)) {
        Some(p) => {
            let t =
                Obj::new_ctor(0, [p, field(this, 1).clone(), field(this, 3).clone()], 0).finish();
            Ok((t, log))
        }
        None => {
            let msg = format!(
                "package of target '{}/{}' not found in workspace",
                name_str(field(this, 0)),
                name_str(field(this, 1))
            );
            Err(error(log, &msg))
        }
    }
}

macro_rules! decl_fetch_fns {
    ($($(#[$doc:meta])* $fname:ident => $info:path;)*) => {
        $(
            $(#[$doc])*
            #[allow(clippy::too_many_arguments)]
            pub fn $fname(
                this: Obj,
                fetch: Obj,
                pkg: &LOption<Obj>,
                stack: &Obj,
                store: &Store,
                ctx: &Obj,
                log: Obj,
            ) -> Obj {
                match config_decl_get(&this, ctx, log) {
                    Ok((t, log)) => build_info_fetch($info(t), fetch, pkg, stack, store, ctx, log),
                    Err(r) => r,
                }
            }
        )*
    };
}

decl_fetch_fns! {
    /// `Lake.LeanLibDecl.fetch self`: the declared library's default facet.
    lean_lib_decl_fetch => infos::lean_lib_default;
    /// `Lake.LeanExeDecl.fetch self`: the declared executable.
    lean_exe_decl_fetch => infos::lean_exe_exe;
    /// `Lake.InputFileDecl.fetch self`: the declared input file.
    input_file_decl_fetch => infos::input_file_default;
    /// `Lake.InputDirDecl.fetch self`: the declared input directory.
    input_dir_decl_fetch => infos::input_dir_default;
}
