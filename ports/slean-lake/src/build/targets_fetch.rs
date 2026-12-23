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
    slean_init::core_data::init::data::to_string::name::name_to_string(
        Name::cast_ref(n).clone(),
        true,
    )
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
    #[lean_obj::lean_export("Lake.Package.fetchTargetJob", world, boxed)] fetch_target_job(this: Obj, target: Name) => |this, target| infos::target(target, this), opaque;
    /// `Lake.Package.fetchFacetJob name self`: the package's facet, as an opaque job.
    #[lean_obj::lean_export("Lake.Package.fetchFacetJob", world, boxed)] package_fetch_facet_job(facet: Name, this: Obj) => |facet, this| infos::package_facet(facet, this), opaque;
    /// `Lake.Module.fetchFacetJob name self`: the module's facet, as an opaque job.
    #[lean_obj::lean_export("Lake.Module.fetchFacetJob", world, boxed)] module_fetch_facet_job(facet: Name, this: Obj) => |facet, this| infos::module_facet(facet, this), opaque;
    /// `Lake.LeanLib.fetchFacetJob name self`: the library's facet, as an opaque job.
    #[lean_obj::lean_export("Lake.LeanLib.fetchFacetJob", world, boxed)] lean_lib_fetch_facet_job(facet: Name, this: Obj) => |facet, this| infos::lean_lib_facet(facet, this), opaque;
    /// `Lake.LibraryFacetDecl.fetch lib self`: the declared facet of the library.
    #[lean_obj::lean_export("Lake.LibraryFacetDecl.fetch", erased = [0, 3], world, boxed)] library_facet_decl_fetch(lib: Obj, this: Obj) => |lib, this| infos::lean_lib_facet_core(name(field(&this, 0)), lib), id;
    /// `Lake.ModuleFacetDecl.fetch mod self`: the declared facet of the module.
    #[lean_obj::lean_export("Lake.ModuleFacetDecl.fetch", erased = [0, 3], world, boxed)] module_facet_decl_fetch(m: Obj, this: Obj) => |m, this| infos::module_facet_core(name(field(&this, 0)), m), id;
    /// `Lake.LeanLib.fetch self`: the library's default facet.
    #[lean_obj::lean_export("Lake.LeanLib.fetch", world, boxed)] lean_lib_fetch(this: Obj) => |this| infos::lean_lib_default(this), id;
    /// `Lake.LeanExe.fetch self`: the executable.
    #[lean_obj::lean_export("Lake.LeanExe.fetch", world, boxed)] lean_exe_fetch(this: Obj) => |this| infos::lean_exe_exe(this), id;
    /// `Lake.InputFile.fetch self`: the input file.
    #[lean_obj::lean_export("Lake.InputFile.fetch", world, boxed)] input_file_fetch(this: Obj) => |this| infos::input_file_default(this), id;
    /// `Lake.InputDir.fetch self`: the input directory.
    #[lean_obj::lean_export("Lake.InputDir.fetch", world, boxed)] input_dir_fetch(this: Obj) => |this| infos::input_dir_default(this), id;
}

/// `Lake.PackageFacetDecl.fetch pkg self`: the declared facet of the package.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.PackageFacetDecl.fetch", erased = [0, 3], world, boxed)]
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
#[lean_obj::lean_export("Lake.TargetDecl.fetch", erased = [0, 2], world, boxed, red_arg(x1, x3, x4 borrowed, x5 borrowed, x6 borrowed, x7 borrowed, x8, void), red_arg_boxed)]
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
#[lean_obj::lean_export("Lake.TargetDecl.fetchJob", world, boxed)]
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
    #[lean_obj::lean_export("Lake.LeanLibDecl.fetch", world, boxed)] lean_lib_decl_fetch => infos::lean_lib_default;
    /// `Lake.LeanExeDecl.fetch self`: the declared executable.
    #[lean_obj::lean_export("Lake.LeanExeDecl.fetch", world, boxed)] lean_exe_decl_fetch => infos::lean_exe_exe;
    /// `Lake.InputFileDecl.fetch self`: the declared input file.
    #[lean_obj::lean_export("Lake.InputFileDecl.fetch", world, boxed)] input_file_decl_fetch => infos::input_file_default;
    /// `Lake.InputDirDecl.fetch self`: the declared input directory.
    #[lean_obj::lean_export("Lake.InputDirDecl.fetch", world, boxed)] input_dir_decl_fetch => infos::input_dir_default;
}

// ----- `KConfigDecl.get` and its kind-specific forms (monad-generic).

/// `Lake.KConfigDecl.get self` in a monad with errors and a workspace (`MonadLake`): the
/// declaration's package looked up by key in the workspace (`map` over the workspace read),
/// then the configuration target, or the error "package of target '<pkg>/<name>' not found in
/// workspace".
#[lean_obj::lean_export(
    "Lake.KConfigDecl.get._redArg",
    types(x0 = "lean_obj::Obj", x1 = "lean_obj::Obj", x2 = "lean_obj::Obj")
)]
pub fn kconfig_decl_get(monad: impl Value, err: impl Value, lake: impl Value, this: Obj) -> Obj {
    use lean_obj::closure::Closure;
    let m = monad.as_obj().ctor().expect("a Monad");
    let app = m.field(0).ctor().expect("an Applicative");
    let map = app.field(0).ctor().expect("a Functor").field(0).clone();
    let (bind, pure) = (m.field(1).clone(), app.field(1).clone());
    let d = this.ctor().expect("a KConfigDecl");
    let (pkg, name, config) = (d.field(0).clone(), d.field(1).clone(), d.field(3).clone());
    let id = Closure::from_fn(1, |args| args[0].clone()).into_obj();
    let ws = Closure::cast_ref(&map).apply(vec![Obj::boxed(0), Obj::boxed(0), id, lake.into_obj()]);
    let ps = lean_obj::Shared::new(pkg.clone());
    let find = Closure::from_fn(1, move |args| {
        crate::config::config_target::find_package_by_key_q(
            Name::cast_ref(ps.get()).clone(),
            args[0].clone(),
        )
        .into_obj()
    })
    .into_obj();
    let found = Closure::cast_ref(&map).apply(vec![Obj::boxed(0), Obj::boxed(0), find, ws]);
    let s = lean_obj::Shared::new;
    let (n, c, p, e, pk) = (s(name), s(config), s(pure), s(err.into_obj()), s(pkg));
    let k = Closure::from_fn(1, move |args| {
        match LOption::<Obj>::cast_ref(&args[0]).get() {
            Some(v) => {
                let t = Obj::new_ctor(0, [v.clone(), n.get().clone(), c.get().clone()], 0).finish();
                Closure::cast_ref(p.get()).apply2(Obj::boxed(0), t)
            }
            None => {
                let msg = format!(
                    "package of target '{}/{}' not found in workspace",
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        Name::cast_ref(pk.get()).clone(),
                        true
                    )
                    .as_str(),
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        Name::cast_ref(n.get()).clone(),
                        true
                    )
                    .as_str()
                );
                Closure::cast_ref(e.get())
                    .apply2(Obj::boxed(0), lean_obj::LString::new(&msg).into_obj())
            }
        }
    })
    .into_obj();
    Closure::from_obj(bind).into_apply(vec![Obj::boxed(0), Obj::boxed(0), found, k])
}

/// `Lake.KConfigDecl.get` (with the kind's name).
#[lean_obj::lean_export("Lake.KConfigDecl.get", erased = [0], boxed, types(x1 = "&lean_types::init::prelude::Name", x2 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x3 = "lean_obj::Obj", x4 = "lean_obj::Obj"))]
pub fn kconfig_decl_get_kind(
    _kind: &impl Value,
    monad: impl Value,
    err: impl Value,
    lake: impl Value,
    this: Obj,
) -> Obj {
    kconfig_decl_get(monad, err, lake, this)
}

/// `Lake.LeanLibDecl.get` / `LeanExeDecl.get` / `InputFileDecl.get` / `InputDirDecl.get`.
#[lean_obj::lean_export(
    "Lake.LeanLibDecl.get._redArg",
    types(x1 = "lean_obj::Obj", x2 = "lean_obj::Obj", x3 = "lean_obj::Obj")
)]
#[lean_obj::lean_export(
    "Lake.LeanExeDecl.get._redArg",
    types(x1 = "lean_obj::Obj", x2 = "lean_obj::Obj", x3 = "lean_obj::Obj")
)]
#[lean_obj::lean_export(
    "Lake.InputFileDecl.get._redArg",
    types(x1 = "lean_obj::Obj", x2 = "lean_obj::Obj", x3 = "lean_obj::Obj")
)]
#[lean_obj::lean_export(
    "Lake.InputDirDecl.get._redArg",
    types(x1 = "lean_obj::Obj", x2 = "lean_obj::Obj", x3 = "lean_obj::Obj")
)]
#[lean_obj::lean_export("Lake.InputDirDecl.get", erased = [0], types(x2 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x3 = "lean_obj::Obj", x4 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.InputFileDecl.get", erased = [0], types(x2 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x3 = "lean_obj::Obj", x4 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.LeanExeDecl.get", erased = [0], types(x2 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x3 = "lean_obj::Obj", x4 = "lean_obj::Obj"))]
#[lean_obj::lean_export("Lake.LeanLibDecl.get", erased = [0], types(x2 = "lean_types::init::prelude::Monad<lean_obj::Obj>", x3 = "lean_obj::Obj", x4 = "lean_obj::Obj"))]
pub fn decl_get(this: Obj, monad: impl Value, err: impl Value, lake: impl Value) -> Obj {
    kconfig_decl_get(monad, err, lake, this)
}
