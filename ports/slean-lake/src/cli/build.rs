//! Port of Lake's `Lake.CLI.Build` (`src/lake/Lake/CLI/Build.lean`), its parsing of build
//! target specifiers (`[@]pkg/target:facet`, `+Module`, a source path): parsePackageSpec,
//! parseExeTargetSpec, parseTargetSpec, parseTargetSpecs and the resolution in between. The
//! build specs themselves (`mkBuildSpec`, `mkConfigBuildSpec`: format closures from type class
//! instances) come from the original's private resolvers. Lake code is not under a heartbeat
//! budget.
//!
//! Layouts: an `Except CliError α` is 0 `error e`, 1 `ok a`; `EIO CliError` results are
//! `Result<_, CliError>`. The `CliError`s built here: 11 `unknownModule (mod : Name)`, 12
//! `unknownModulePath (path : String)`, 13 `unknownPackage (spec : String)`, 15 `unknownTarget
//! (target : Name)`, 19 `invalidTargetSpec (spec : String) (tooMany : Char)` (the char a scalar
//! `u32`), 21 `unknownExe (spec : String)`. `Workspace.findTargetDecl?` returns a `Σ pkg, decl`
//! pair.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::{ListApi, OptionApi};
use lean_types::init::system::file_path::{FilePath, FilePathApi};

lean_obj::import! {
    /// `Lake.stringToLegalOrSimpleName`
    fn string_to_legal_or_simple_name(s: LString) -> Obj = "l_Lake_stringToLegalOrSimpleName";
    /// `String.toName`
    fn string_to_name(s: LString) -> Obj = "l_String_toName";
    /// `Lake.Workspace.findPackageByName?`
    fn ws_find_package(name: Obj, ws: Obj) -> Obj = "l_Lake_Workspace_findPackageByName_x3f";
    /// `Lake.Workspace.findTargetModule?`
    fn ws_find_module(name: Obj, ws: &Obj) -> Obj = "l_Lake_Workspace_findTargetModule_x3f";
    /// `Lake.Workspace.findTargetDecl?`
    fn ws_find_decl(name: &Obj, ws: &Obj) -> Obj = "l_Lake_Workspace_findTargetDecl_x3f";
    /// `Lake.Workspace.findLeanExe?`
    fn ws_find_exe(name: &Obj, ws: &Obj) -> Obj = "l_Lake_Workspace_findLeanExe_x3f";
    /// `Lake.Workspace.findModuleBySrc?`
    fn ws_find_module_by_src(path: FilePath, ws: &Obj) -> Obj = "l_Lake_Workspace_findModuleBySrc_x3f";
    /// `Lake.Package.findLeanExe?`
    fn pkg_find_exe(name: &Obj, pkg: Obj) -> Obj = "l_Lake_Package_findLeanExe_x3f";
    /// `Lake.Package.findTargetModule?`
    fn pkg_find_module(name: Obj, pkg: Obj) -> Obj = "l_Lake_Package_findTargetModule_x3f";
    /// `Lake.resolvePath?`
    fn resolve_path(p: FilePath) -> Obj = "l_Lake_resolvePath_x3f";
    /// `System.FilePath.isDir`
    fn is_dir(p: &FilePath) -> u8 = "l_System_FilePath_isDir";
}

type Cli<T> = Result<T, Obj>;

fn opt(o: &Obj) -> Option<&Obj> {
    LOption::<Obj>::cast_ref(o).get()
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor object").field(i)
}

/// An `Except CliError α`.
fn except(e: Obj) -> Cli<Obj> {
    let c = e.ctor().expect("an Except");
    if c.tag() == 1 {
        Ok(c.field(0).clone())
    } else {
        Err(c.field(0).clone())
    }
}

fn to_except(r: Cli<Obj>) -> Obj {
    match r {
        Ok(v) => Obj::new_ctor(1, [v], 0).finish(),
        Err(e) => Obj::new_ctor(0, [e], 0).finish(),
    }
}

fn cli_error(tag: u8, fields: Vec<Obj>) -> Obj {
    match fields.len() {
        1 => Obj::new_ctor(tag, [fields[0].clone()], 0).finish(),
        _ => Obj::new_ctor(tag, [fields[0].clone(), fields[1].clone()], 0).finish(),
    }
}

/// `CliError.invalidTargetSpec spec tooMany`.
fn invalid_target_spec(spec: &str, too_many: char) -> Obj {
    Obj::new_ctor(19, [LString::new(spec).into_obj()], 4)
        .u32(0, too_many as u32)
        .finish()
}

fn lstr(s: &str) -> LString {
    LString::new(s)
}

fn ws_root(ws: &Obj) -> Obj {
    LArray::<Obj>::cast_ref(field(ws, 4))
        .get(0)
        .expect("a workspace has its root")
        .clone()
}

fn singleton(v: Obj) -> Obj {
    LArray::from_vec(vec![v]).into_obj()
}

// ----- The private resolvers (`resolveModuleTarget`, `resolveConfigDeclTarget`,
// `resolveTargetInPackage`, `resolveDefaultPackageTarget`, `resolvePackageTarget`), with the
// objects their compiled code builds: a `BuildSpec` is `{info, format}` and the byte
// `buildable`; a facet's `BuildInfo` is constructor 1 `(key, kind, target, facet)`; the keys are
// `BuildKey` 1 `package keyName`, 2 `packageModule keyName name` and 3 `packageTarget keyName
// name`; a `FacetConfig`'s format is its object 3, `buildable` its first scalar.

type Name = lean_types::init::prelude::Name;

fn is_anonymous(n: &Obj) -> bool {
    n.unbox() == Some(0)
}

fn append(kind: &Obj, facet: &Obj) -> Obj {
    slean_init::core_data::init::prelude::name_append(
        Name::cast_ref(kind).clone(),
        Name::cast_ref(facet).clone(),
    )
    .into_obj()
}

/// `CliError.unknownFacet kind facet` (constructor 14).
fn unknown_facet(kind: LString, facet: Obj) -> Obj {
    cli_error(14, vec![kind.into_obj(), facet])
}

fn build_spec(info: Obj, format: Obj, buildable: u8) -> Obj {
    Obj::new_ctor(0, [info, format], 1)
        .u8(0, buildable)
        .finish()
}

/// `mkConfigBuildSpec (BuildInfo.facet key kind target facet) config`.
fn facet_spec(key: Obj, kind: Obj, target: Obj, facet: Obj, config: &Obj) -> Obj {
    let info = Obj::new_ctor(1, [key, kind, target, facet], 0).finish();
    let c = config.ctor().expect("a FacetConfig");
    build_spec(info, c.field(3).clone(), c.u8(0))
}

/// `resolveModuleTarget._lam_0`: the format of a module's default target, `formatQuery` at its
/// `irArts` data, which is `""` as text and `null` as JSON (`Json.compress Json.null`, built once).
fn module_default_format() -> Obj {
    static NULL: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        slean_lean::data::data::json::compress(lean_types::lean::data::json::basic::Json::from_obj(
            Obj::boxed(0),
        ))
        .into_obj()
    });
    static F: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
        lean_obj::closure::Closure::from_fn_with(vec![], 2, |_, args| {
            // `OutFormat.text` is 0, `json` 1
            if args[0].unbox() == Some(0) {
                LString::new("").into_obj()
            } else {
                NULL.get().clone()
            }
        })
        .into_obj()
    });
    F.get().clone()
}

/// `resolveModuleTarget ws mod facet`: the module's `irArts` without a facet, else the module
/// facet `module.<facet>`.
fn module_target(ws: &Obj, module: Obj, facet: Obj) -> Cli<Obj> {
    let pkg = field(field(&module, 0), 0);
    let key = Obj::new_ctor(2, [field(pkg, 2).clone(), field(&module, 1).clone()], 0).finish();
    let kind = crate::config::kinds::module_keyword().into_obj();
    if is_anonymous(&facet) {
        let info = Obj::new_ctor(
            1,
            [
                key,
                kind,
                module,
                crate::build::facet_names::module_ir_arts_facet(),
            ],
            0,
        )
        .finish();
        return Ok(build_spec(info, module_default_format(), 1));
    }
    let name = append(&kind, &facet);
    match crate::config::config_target::find_module_facet_config_q(Name::cast_ref(&name), ws).get()
    {
        Some(config) => Ok(facet_spec(key, kind, module, name, config)),
        None => Err(unknown_facet(LString::new("module"), facet)),
    }
}

/// `resolveConfigDeclTarget ws pkg decl facet` (`decl : NConfigDecl pkg.keyName target`: its
/// name, kind and configuration are objects 1 to 3): a custom target without a kind, else the
/// facet `kind.<facet>` (`default` without one) of the configured target.
fn config_decl_target(ws: &Obj, pkg: Obj, target: Obj, decl: &Obj, facet: Obj) -> Cli<Obj> {
    let (name, kind, config) = (
        field(decl, 1).clone(),
        field(decl, 2).clone(),
        field(decl, 3).clone(),
    );
    if is_anonymous(&kind) {
        return except(resolve_custom_target(
            pkg,
            Name::from_obj(target),
            Name::from_obj(facet),
            config,
        ))
        .map(singleton);
    }
    let facet = if is_anonymous(&facet) {
        static DEFAULT: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
            use lean_types::init::prelude::NameApi;
            Name::str(Name::anonymous(), LString::new("default")).into_obj()
        });
        DEFAULT.get().clone()
    } else {
        facet
    };
    let facet_name = append(&kind, &facet);
    match crate::config::facet_config::facet_config_map_get_q(
        Name::cast_ref(&facet_name),
        field(ws, 6),
    )
    .get()
    {
        Some(facet_config) => {
            let key = Obj::new_ctor(3, [field(&pkg, 2).clone(), name.clone()], 0).finish();
            let tgt = Obj::new_ctor(0, [pkg, name, config], 0).finish();
            Ok(singleton(facet_spec(
                key,
                kind,
                tgt,
                facet_name,
                facet_config,
            )))
        }
        None => {
            let kind = slean_init::core_data::init::data::to_string::name::name_to_string(
                Name::from_obj(kind),
                true,
            );
            Err(unknown_facet(kind, facet))
        }
    }
}

/// `resolveTargetInPackage ws pkg target facet`: a target declaration, else a module of the
/// package, else `CliError.missingTarget` (constructor 17).
fn target_in_package(ws: &Obj, pkg: Obj, target: Obj, facet: Obj) -> Cli<Obj> {
    if let Some(decl) =
        crate::config::config_target::find_target_decl_q(Name::cast_ref(&target), &pkg).get()
    {
        return config_decl_target(ws, pkg, target, decl, facet);
    }
    if let Some(module) = crate::config::config_target::package_find_target_module_q(
        Name::cast_ref(&target).clone(),
        pkg.clone(),
    )
    .get()
    {
        return module_target(ws, module.clone(), facet).map(singleton);
    }
    let base = field(&pkg, 1).clone();
    let target = slean_init::core_data::init::data::to_string::name::name_to_string(
        Name::from_obj(target),
        false,
    );
    Err(cli_error(17, vec![base, target.into_obj()]))
}

/// `resolveDefaultPackageTarget ws pkg`: the specs of the package's default targets, in order.
fn default_package_target(ws: &Obj, pkg: Obj) -> Cli<Obj> {
    let targets = LArray::<Obj>::cast_ref(field(&pkg, 17)).clone();
    let mut specs = Vec::new();
    for t in targets.iter() {
        let r = target_in_package(ws, pkg.clone(), t.clone(), Obj::boxed(0))?;
        specs.extend(LArray::<Obj>::cast_ref(&r).iter().cloned());
    }
    Ok(LArray::from_vec(specs).into_obj())
}

/// `resolvePackageTarget ws pkg facet`: the default targets without a facet, else the package
/// facet `package.<facet>`.
fn package_target(ws: &Obj, pkg: Obj, facet: Obj) -> Cli<Obj> {
    if is_anonymous(&facet) {
        return default_package_target(ws, pkg);
    }
    let kind = crate::config::kinds::package_keyword().into_obj();
    let name = append(&kind, &facet);
    match crate::config::config_target::find_package_facet_config_q(Name::cast_ref(&name), ws).get()
    {
        Some(config) => {
            let key = Obj::new_ctor(1, [field(&pkg, 2).clone()], 0).finish();
            Ok(singleton(facet_spec(key, kind, pkg, name, config)))
        }
        None => Err(unknown_facet(LString::new("package"), facet)),
    }
}

/// `Lake.resolveModuleTarget ws mod facet` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Build.0.Lake.resolveModuleTarget", boxed)]
pub fn resolve_module_target(ws: &Obj, module: Obj, facet: Name) -> Obj {
    to_except(module_target(ws, module, facet.into_obj()))
}

/// `Lake.resolveConfigDeclTarget ws pkg target decl facet` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Build.0.Lake.resolveConfigDeclTarget", boxed)]
pub fn resolve_config_decl_target(ws: &Obj, pkg: Obj, target: Name, decl: Obj, facet: Name) -> Obj {
    to_except(config_decl_target(
        ws,
        pkg,
        target.into_obj(),
        &decl,
        facet.into_obj(),
    ))
}

/// `Lake.resolveTargetInPackage ws pkg target facet` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Build.0.Lake.resolveTargetInPackage", boxed)]
pub fn resolve_target_in_package(ws: &Obj, pkg: Obj, target: Name, facet: Name) -> Obj {
    to_except(target_in_package(
        ws,
        pkg,
        target.into_obj(),
        facet.into_obj(),
    ))
}

/// `Lake.resolveDefaultPackageTarget ws pkg` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Build.0.Lake.resolveDefaultPackageTarget", boxed)]
pub fn resolve_default_package_target(ws: &Obj, pkg: Obj) -> Obj {
    to_except(default_package_target(ws, pkg))
}

/// `Lake.resolvePackageTarget ws pkg facet` (private).
#[lean_obj::lean_export("_private.Lake.CLI.Build.0.Lake.resolvePackageTarget", boxed)]
pub fn resolve_package_target(ws: &Obj, pkg: Obj, facet: Name) -> Obj {
    to_except(package_target(ws, pkg, facet.into_obj()))
}

/// `Lake.parsePackageSpec ws spec`: the root for an empty spec, else the package of that name.
#[lean_obj::lean_export("Lake.parsePackageSpec", boxed)]
pub fn parse_package_spec(ws: &Obj, spec: LString) -> Obj {
    to_except(package_spec(ws, spec.as_str()))
}

fn package_spec(ws: &Obj, spec: &str) -> Cli<Obj> {
    if spec.is_empty() {
        return Ok(ws_root(ws));
    }
    let name = string_to_legal_or_simple_name(lstr(spec));
    match opt(&ws_find_package(name, ws.clone())) {
        Some(pkg) => Ok(pkg.clone()),
        None => Err(cli_error(13, vec![lstr(spec).into_obj()])),
    }
}

/// `resolveTargetInWorkspace ws target facet`: a target declaration, a package or a module of
/// that name.
fn resolve_target_in_workspace(ws: &Obj, target: Obj, facet: &Obj) -> Cli<Obj> {
    if let Some(pair) = opt(&ws_find_decl(&target, ws)) {
        let (pkg, decl) = (field(pair, 0).clone(), field(pair, 1).clone());
        return config_decl_target(ws, pkg, target, &decl, facet.clone());
    }
    if let Some(pkg) = opt(&ws_find_package(target.clone(), ws.clone())) {
        return package_target(ws, pkg.clone(), facet.clone());
    }
    if let Some(module) = opt(&ws_find_module(target.clone(), ws)) {
        return module_target(ws, module.clone(), facet.clone()).map(singleton);
    }
    Err(cli_error(15, vec![target]))
}

/// `resolveTargetLikeSpec ws spec facet isMaybePath explicit`: `pkg/target`, `pkg/+Module`, a
/// package, or a target anywhere in the workspace.
fn resolve_target_like_spec(
    ws: &Obj,
    spec: &str,
    facet: &Obj,
    is_maybe_path: bool,
    explicit: bool,
) -> Cli<Obj> {
    let parts: Vec<&str> = spec.split('/').collect();
    match parts.as_slice() {
        [one] => {
            if one.is_empty() {
                package_target(ws, ws_root(ws), facet.clone())
            } else if explicit {
                let pkg = package_spec(ws, one)?;
                package_target(ws, pkg, facet.clone())
            } else {
                resolve_target_in_workspace(ws, string_to_legal_or_simple_name(lstr(one)), facet)
            }
        }
        [pkg_spec, target_spec] => {
            let pkg = package_spec(ws, pkg_spec)?;
            if target_spec.is_empty() {
                package_target(ws, pkg, facet.clone())
            } else if let Some(rest) = target_spec.strip_prefix('+') {
                let module = string_to_name(lstr(rest));
                match opt(&pkg_find_module(module.clone(), pkg)) {
                    Some(m) => module_target(ws, m.clone(), facet.clone()).map(singleton),
                    None => Err(cli_error(11, vec![module])),
                }
            } else {
                let target = string_to_legal_or_simple_name(lstr(target_spec));
                target_in_package(ws, pkg, target, facet.clone())
            }
        }
        _ if is_maybe_path => Err(cli_error(12, vec![lstr(spec).into_obj()])),
        _ => Err(invalid_target_spec(spec, '/')),
    }
}

/// `resolveTargetBaseSpec ws spec facet`: `@pkg…`, `+Module`, a directory, a module's source
/// file, or a target-like spec.
fn resolve_target_base_spec(ws: &Obj, spec: &str, facet: &Obj) -> Cli<Obj> {
    if let Some(rest) = spec.strip_prefix('@') {
        return resolve_target_like_spec(ws, rest, facet, false, true);
    }
    if let Some(rest) = spec.strip_prefix('+') {
        let module = string_to_name(lstr(rest));
        return match opt(&ws_find_module(module.clone(), ws)) {
            Some(m) => module_target(ws, m.clone(), facet.clone()).map(singleton),
            None => Err(cli_error(11, vec![module])),
        };
    }
    let resolved = resolve_path(FilePath::mk(lstr(spec)));
    match opt(&resolved) {
        Some(path) => {
            let path = FilePath::cast_ref(path).clone();
            if is_dir(&path) != 0 {
                resolve_target_like_spec(ws, spec, facet, false, false)
            } else if let Some(m) = opt(&ws_find_module_by_src(path, ws)) {
                module_target(ws, m.clone(), facet.clone()).map(singleton)
            } else {
                resolve_target_like_spec(ws, spec, facet, true, false)
            }
        }
        None => resolve_target_like_spec(ws, spec, facet, true, false),
    }
}

/// `Lake.parseExeTargetSpec ws spec`: `exe` or `[@]pkg/exe`.
#[lean_obj::lean_export("Lake.parseExeTargetSpec", boxed)]
pub fn parse_exe_target_spec(ws: &Obj, spec: LString) -> Obj {
    let s = spec.as_str();
    let unknown = || cli_error(21, vec![lstr(s).into_obj()]);
    let r = (|| -> Cli<Obj> {
        let parts: Vec<&str> = s.split('/').collect();
        match parts.as_slice() {
            [target_spec] => {
                let name = string_to_legal_or_simple_name(lstr(target_spec));
                opt(&ws_find_exe(&name, ws)).cloned().ok_or_else(unknown)
            }
            [pkg_spec, target_spec] => {
                let pkg_spec = pkg_spec.strip_prefix('@').unwrap_or(pkg_spec);
                let pkg = package_spec(ws, pkg_spec)?;
                let name = string_to_legal_or_simple_name(lstr(target_spec));
                opt(&pkg_find_exe(&name, pkg)).cloned().ok_or_else(unknown)
            }
            _ => Err(invalid_target_spec(s, '/')),
        }
    })();
    to_except(r)
}

/// `Lake.parseTargetSpec ws spec`: the build specs of `spec[:facet]`.
#[lean_obj::lean_export("Lake.parseTargetSpec", io, boxed)]
pub fn parse_target_spec(ws: &Obj, spec: LString) -> Result<Obj, Obj> {
    target_spec(ws, spec.as_str())
}

fn target_spec(ws: &Obj, spec: &str) -> Cli<Obj> {
    let parts: Vec<&str> = spec.split(':').collect();
    match parts.as_slice() {
        [one] => resolve_target_base_spec(ws, one, &Obj::boxed(0)),
        [root, facet] => resolve_target_base_spec(ws, root, &string_to_name(lstr(facet))),
        _ => Err(invalid_target_spec(spec, ':')),
    }
}

/// `Lake.parseTargetSpecs ws specs`: every spec's build specs, else the root's default targets.
#[lean_obj::lean_export("Lake.parseTargetSpecs", io, boxed)]
pub fn parse_target_specs(ws: &Obj, specs: &lean_types::List<LString>) -> Result<Obj, Obj> {
    let mut results: Vec<Obj> = vec![];
    for spec in specs.iter() {
        let specs = target_spec(ws, spec.as_str())?;
        results.extend(LArray::<Obj>::cast_ref(&specs).iter().cloned());
    }
    if results.is_empty() {
        return default_package_target(ws, ws_root(ws));
    }
    Ok(LArray::from_vec(results).into_obj())
}

// ----- `BuildSpec.fetch`/`build`/`query`, `buildSpecs`, `querySpecs` (in `FetchM`: the index
// build function, the package, the call stack, the store, the context and the log)

/// An `EResult`'s value and state, or the error result itself.
fn eresult_ok(r: Obj) -> Result<(Obj, Obj), Obj> {
    let c = r.ctor().expect("an EResult");
    if c.tag() == 0 {
        Ok((c.field(0).clone(), c.field(1).clone()))
    } else {
        Err(r.clone())
    }
}

fn ok(v: Obj, log: Obj) -> Obj {
    Obj::new_ctor(0, [v, log], 0).finish()
}

/// The registration caption of a spec's job: its key's simple string.
fn spec_caption(info: &Obj) -> LString {
    crate::build::key::to_simple_string(crate::build::fetch::build_info_key_port(info.clone()))
}

/// `Lake.BuildSpec.fetch self`: `maybeRegisterJob self.info.key.toSimpleString (← self.info.fetch)`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.BuildSpec.fetch", world, boxed)]
pub fn build_spec_fetch(
    spec: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &crate::build::job_m::Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let info = spec.ctor().expect("a BuildSpec").field(0).clone();
    let r = crate::build::fetch::build_info_fetch(
        info.clone(),
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        log,
    );
    match eresult_ok(r) {
        Ok((job, log)) => crate::build::register::maybe_register_job(
            spec_caption(&info),
            job,
            &fetch,
            pkg,
            stack,
            store,
            ctx,
            log,
        ),
        Err(e) => e,
    }
}

/// `Lake.BuildSpec.query self fmt`: the fetched job's value formatted with `self.format fmt`,
/// registered like `fetch`'s.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.BuildSpec.query", world, boxed)]
pub fn build_spec_query(
    spec: Obj,
    fmt: u8,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &crate::build::job_m::Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let c = spec.ctor().expect("a BuildSpec");
    let (info, format) = (c.field(0).clone(), c.field(1).clone());
    let r = crate::build::fetch::build_info_fetch(
        info.clone(),
        fetch.clone(),
        pkg,
        stack,
        store,
        ctx,
        log,
    );
    match eresult_ok(r) {
        Ok((job, log)) => {
            let f =
                lean_obj::closure::Closure::from_obj(format).into_apply1(Obj::boxed(fmt as usize));
            let job = crate::build::job_monad::job_map(
                <lean_types::init::prelude::Name as lean_types::init::prelude::NameApi>::anonymous(
                )
                .into_obj(),
                f,
                job,
                lean_obj::Nat::from_u64(0),
                false,
            );
            crate::build::register::maybe_register_job(
                spec_caption(&info),
                job,
                &fetch,
                pkg,
                stack,
                store,
                ctx,
                log,
            )
        }
        Err(e) => e,
    }
}

/// `Lake.buildSpecs specs`: `Job.mixArray (← specs.mapM (·.build))`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.buildSpecs", world, boxed)]
pub fn build_specs(
    specs: LArray<Obj>,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &crate::build::job_m::Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let mut log = log;
    let mut jobs = Vec::with_capacity(specs.len());
    for s in specs.iter() {
        let r = build_spec_fetch(s.clone(), fetch.clone(), pkg, stack, store, ctx, log);
        match eresult_ok(r) {
            Ok((job, l)) => {
                jobs.push(crate::build::job_basic::to_opaque(job));
                log = l;
            }
            Err(e) => return e,
        }
    }
    let job =
        crate::build::job_monad::mix_array(&LArray::from_vec(jobs), LString::new("<collection>"));
    ok(job, log)
}

/// `Lake.querySpecs specs fmt`: `Job.collectArray (← specs.mapM (·.query fmt))`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.querySpecs", world, boxed)]
pub fn query_specs(
    specs: LArray<Obj>,
    fmt: u8,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &crate::build::job_m::Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let mut log = log;
    let mut jobs = Vec::with_capacity(specs.len());
    for s in specs.iter() {
        let r = build_spec_query(s.clone(), fmt, fetch.clone(), pkg, stack, store, ctx, log);
        match eresult_ok(r) {
            Ok((job, l)) => {
                jobs.push(job);
                log = l;
            }
            Err(e) => return e,
        }
    }
    let job = crate::build::job_monad::collect_array(
        &LArray::from_vec(jobs),
        LString::new("<collection>"),
    );
    ok(job, log)
}

/// `Lake.mkConfigBuildSpec info config h`: `{info, buildable := config.buildable, format :=
/// config.format}` (a `FacetConfig`'s format is its object 3, `buildable` its first scalar).
#[lean_obj::lean_export("Lake.mkConfigBuildSpec", erased = [3], boxed, red_arg(x1, x2 borrowed), red_arg_boxed)]
pub fn mk_config_build_spec(
    _facet: &lean_types::init::prelude::Name,
    info: Obj,
    config: &Obj,
) -> Obj {
    let c = config.ctor().expect("a FacetConfig");
    let buildable = c.u8(0);
    Obj::new_ctor(0, [info, c.field(3).clone()], 1)
        .u8(0, buildable)
        .finish()
}

/// `Lake.BuildSpec.build self`: `return (← self.fetch).toOpaque`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.BuildSpec.build", world, boxed)]
pub fn build_spec_build(
    spec: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &crate::build::job_m::Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    match eresult_ok(build_spec_fetch(spec, fetch, pkg, stack, store, ctx, log)) {
        Ok((job, log)) => ok(crate::build::job_basic::to_opaque(job), log),
        Err(e) => e,
    }
}

/// `Lake.resolveCustomTarget pkg name facet config` (private): the target's build spec
/// (`{info := pkg.target name, format := config.format}`), or `CliError.invalidFacet` for a facet.
#[lean_obj::lean_export("_private.Lake.CLI.Build.0.Lake.resolveCustomTarget")]
pub fn resolve_custom_target(
    pkg: Obj,
    name: lean_types::init::prelude::Name,
    facet: lean_types::init::prelude::Name,
    config: Obj,
) -> Obj {
    let (name, facet) = (name.into_obj(), facet.into_obj());
    let anonymous = facet.unbox() == Some(0);
    if !anonymous {
        // `CliError.invalidFacet name facet` (constructor 20), in `Except.error`.
        let err = Obj::new_ctor(20, [name, facet], 0).finish();
        return Obj::new_ctor(0, [err], 0).finish();
    }
    let format = config.ctor().expect("a TargetConfig").field(1).clone();
    // `BuildInfo.target pkg name` (constructor 0).
    let info = Obj::new_ctor(0, [pkg, name], 0).finish();
    let spec = Obj::new_ctor(0, [info, format], 1).u8(0, 1).finish();
    Obj::new_ctor(1, [spec], 0).finish()
}
