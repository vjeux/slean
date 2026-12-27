//! Port of Lake's `Lake.Build.Target.Fetch` (`src/lake/Lake/Build/Target/Fetch.lean`): fetching
//! partial build keys (with their default package), full build keys, and typed targets.
//!
//! Build keys (and partial ones) are `module` (0) `[module]`, `package` (1) `[package]`,
//! `packageModule` (2) `[package, module]`, `packageTarget` (3) `[package, target]` and `facet`
//! (4) `[target, facet]`. A `Target α` is its partial key and a `DataKind α` its name. A job's
//! kind is field 1. A `FacetConfig` holds `[kind, fetchFn, outKind, format]`.

use crate::build::fetch::build_info_fetch;
use crate::build::job_m::Store;
use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::{Name, NameApi};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

fn eresult(tag: u8, a: Obj, s: Obj) -> Obj {
    Obj::new_ctor(tag, [a, s], 0).finish()
}

lean_obj::global! {
    pub static DATA_KIND_MODULE: Obj = "l_Lake_instDataKindModule";
    pub static DATA_KIND_PACKAGE: Obj = "l_Lake_instDataKindPackage";
}

fn is_anonymous(n: &Obj) -> bool {
    n.unbox() == Some(0)
}

/// The `FetchM` context of a port.
struct Cx<'a> {
    fetch: &'a Obj,
    pkg: &'a LOption<Obj>,
    stack: &'a Obj,
    store: &'a Store,
    ctx: &'a Obj,
}

type Res<T> = Result<(T, Obj), Obj>;

impl Cx<'_> {
    fn ws(&self) -> Obj {
        field(self.ctx, 1).clone()
    }

    /// `fetch info`: its job and the log, or the failure.
    fn fetch(&self, info: Obj, log: Obj) -> Res<Obj> {
        let r = build_info_fetch(
            info,
            self.fetch.clone(),
            self.pkg,
            self.stack,
            self.store,
            self.ctx,
            log,
        );
        crate::util::elog::parts(r)
    }

    /// `job.bindM (kind := kind) fun data => fetch (.facet target dataKind data facet)` (a
    /// `SpawnM` bind lifted into `FetchM`; the continuation runs the fetch in `JobM`).
    fn bind_facet(&self, kind: Obj, job: Obj, target: Obj, data_kind: Obj, facet: Obj) -> Obj {
        let (t, dk, f) = (
            lean_obj::Shared::new(target),
            lean_obj::Shared::new(data_kind),
            lean_obj::Shared::new(facet),
        );
        let k = Closure::from_fn(8, move |args| {
            let info = Obj::new_ctor(
                1,
                [
                    t.get().clone(),
                    dk.get().clone(),
                    args[0].clone(),
                    f.get().clone(),
                ],
                0,
            )
            .finish();
            // `JobM.runFetchM`: the fetch over the job state's log.
            let pkg = LOption::<Obj>::cast_ref(&args[2]);
            let store = Store::cast_ref(&args[4]);
            let s = args[6].clone();
            let log = field(&s, 0).clone();
            let r = build_info_fetch(info, args[1].clone(), pkg, &args[3], store, &args[5], log);
            let c = r.ctor().expect("an EResult");
            let mut s = s;
            s.make_mut().expect("a JobState").set(0, c.field(1).clone());
            eresult(c.tag(), c.field(0).clone(), s)
        })
        .into_obj();
        let trace = crate::build::trace::build_trace_nil(LString::new("<nil>"));
        crate::build::job_monad::bind_m(
            kind,
            job,
            k,
            Nat::from_u64(0),
            false,
            self.fetch.clone(),
            self.pkg,
            self.stack,
            self.store,
            self.ctx,
            &trace,
        )
    }
}

/// `error msg` in `FetchM`.
fn error<T>(log: Obj, msg: &str) -> Res<T> {
    let mut log = crate::util::elog::Log::of(log);
    let failed = log.error(msg);
    Err(log.finish(Err(failed)))
}

fn job_pure(kind: Obj, a: Obj) -> Obj {
    let s = crate::build::job_basic::job_state(
        LArray::<Obj>::new().into_obj(),
        crate::build::trace::build_trace_nil(LString::new("<nil>")),
        Nat::from_u64(0).into_obj(),
        0,
        false,
        false,
    );
    let task = lean_obj::LTask::pure(eresult(0, a, s)).into_obj();
    Obj::new_ctor(0, [task, kind, LString::new("").into_obj()], 1)
        .u8(0, 0)
        .finish()
}

fn key2(tag: u8, a: Obj, b: Obj) -> Obj {
    Obj::new_ctor(tag, [a, b], 0).finish()
}

fn key1(tag: u8, a: Obj) -> Obj {
    Obj::new_ctor(tag, [a], 0).finish()
}

/// `resolveTargetPackageD name`: the default package for an anonymous name, the package of that
/// key for a numeric one, else the package of that name.
fn package_named(ws: Obj, default_pkg: &Obj, n: &Obj) -> Option<Obj> {
    if is_anonymous(n) {
        return Some(default_pkg.clone());
    }
    let nm = Name::cast_ref(n).clone();
    let found = if n.ctor().is_some_and(|c| c.tag() == 2) {
        crate::config::config_target::find_package_by_key_q(nm, ws)
    } else {
        crate::config::workspace::find_package_by_name_q(nm, ws)
    };
    found.get().cloned()
}

/// The library that the target `key` of the package `default_pkg`'s lakefile is of: the library it names,
/// or its module's, with the module where the target is that one's own shared library (`dynlib`); `None` for
/// any other target.
pub(crate) fn library_of(key: &Obj, default_pkg: &Obj, ws: &Obj) -> Option<(Obj, Option<Obj>)> {
    use crate::config::config_target as targets;
    let k = key.ctor()?;
    let package = |n: &Obj| package_named(ws.clone(), default_pkg, n);
    let name = |i: usize| Name::cast_ref(k.field(i)).clone();
    let module = match k.tag() {
        0 => targets::workspace_find_module_q(name(0), ws),
        2 => targets::package_find_target_module_q(name(1), package(k.field(0))?),
        3 => {
            let lib = targets::find_lean_lib_q(&name(1), package(k.field(0))?);
            return lib.get().map(|lib| (lib.clone(), None));
        }
        4 => {
            use lean_types::init::prelude::NameView;
            let (lib, module) = library_of(k.field(0), default_pkg, ws)?;
            let is_dynlib =
                matches!(name(1).view(), NameView::Str { str, .. } if str.as_str() == "dynlib");
            return Some((lib, module.filter(|_| is_dynlib)));
        }
        _ => return None,
    };
    let module = module.get()?;
    Some((field(module, 0).clone(), Some(module.clone())))
}

/// The library whose shared library the target `key` of the package `default_pkg`'s lakefile is (`Foo:shared`).
pub(crate) fn shared_library_of(key: &Obj, default_pkg: &Obj, ws: &Obj) -> Option<Obj> {
    use lean_types::init::prelude::NameView;
    let k = key.ctor().filter(|k| k.tag() == 4)?;
    let is_shared = matches!(Name::cast_ref(k.field(1)).view(), NameView::Str { str, .. } if str.as_str() == "shared");
    let of = library_of(k.field(0), default_pkg, ws).filter(|_| is_shared)?;
    of.1.is_none().then_some(of.0)
}

/// [`package_named`], or Lake's error.
fn resolve_package(c: &Cx<'_>, default_pkg: &Obj, root: &str, n: &Obj, log: Obj) -> Res<Obj> {
    match package_named(c.ws(), default_pkg, n) {
        Some(p) => Ok((p, log)),
        None => error(
            log,
            &format!(
                "invalid target '{root}': package '{}' not found in workspace",
                Name::cast_ref(n)
            ),
        ),
    }
}

fn pretty(p: &Obj) -> String {
    crate::config::package::pretty_name(p.clone())
        .as_str()
        .to_string()
}

/// `PartialBuildKey.fetchInCoreAux defaultPkg root self facetless`: the full key and its job.
fn fetch_in_core_aux(
    c: &Cx<'_>,
    default_pkg: &Obj,
    root: &str,
    this: &Obj,
    facetless: bool,
    log: Obj,
) -> Res<(Obj, Obj)> {
    let k = this.ctor().expect("a PartialBuildKey");
    match k.tag() {
        0 => {
            let m = k.field(0);
            let ws = c.ws();
            match crate::config::config_target::workspace_find_module_q(
                Name::cast_ref(m).clone(),
                &ws,
            )
            .get()
            .cloned()
            {
                Some(md) => {
                    let pkg_key = field(field(field(&md, 0), 0), 2).clone();
                    Ok((
                        (
                            key2(2, pkg_key, m.clone()),
                            job_pure(DATA_KIND_MODULE.get().clone(), md),
                        ),
                        log,
                    ))
                }
                None => error(
                    log,
                    &format!(
                        "invalid target '{root}': module '{}' not found in workspace",
                        Name::cast_ref(m)
                    ),
                ),
            }
        }
        1 => {
            let (p, log) = resolve_package(c, default_pkg, root, k.field(0), log)?;
            let key = key1(1, field(&p, 2).clone());
            Ok(((key, job_pure(DATA_KIND_PACKAGE.get().clone(), p)), log))
        }
        2 => {
            let (p, log) = resolve_package(c, default_pkg, root, k.field(0), log)?;
            let m = k.field(1);
            match crate::config::config_target::package_find_target_module_q(
                Name::cast_ref(m).clone(),
                p.clone(),
            )
            .get()
            .cloned()
            {
                Some(md) => {
                    let key = key2(2, field(&p, 2).clone(), m.clone());
                    Ok(((key, job_pure(DATA_KIND_MODULE.get().clone(), md)), log))
                }
                None => error(
                    log,
                    &format!(
                        "invalid target '{root}': module target '{}' not found in package '{}'",
                        Name::cast_ref(m),
                        pretty(&p)
                    ),
                ),
            }
        }
        3 => {
            let (p, log) = resolve_package(c, default_pkg, root, k.field(0), log)?;
            let target = k.field(1).clone();
            let key = key2(3, field(&p, 2).clone(), target.clone());
            if facetless {
                let decl =
                    crate::config::config_target::find_target_decl_q(Name::cast_ref(&target), &p)
                        .get()
                        .cloned();
                let Some(decl) = decl else {
                    return error(
                        log,
                        &format!(
                            "invalid target '{root}': target not found in package '{}'",
                            pretty(&p)
                        ),
                    );
                };
                let kind = field(&decl, 2).clone();
                if is_anonymous(&kind) {
                    let (job, log) =
                        c.fetch(crate::build::infos::target(Name::from_obj(target), p), log)?;
                    Ok(((key, job), log))
                } else {
                    let facet = Name::str(Name::cast_ref(&kind).clone(), LString::new("default"));
                    let tgt = crate::config::config_target::mk_config_target(p.clone(), &decl);
                    let info =
                        Obj::new_ctor(1, [key.clone(), kind, tgt, facet.clone().into_obj()], 0)
                            .finish();
                    let (job, log) = c.fetch(info, log)?;
                    Ok(((key2(4, key, facet.into_obj()), job), log))
                }
            } else {
                let (job, log) =
                    c.fetch(crate::build::infos::target(Name::from_obj(target), p), log)?;
                Ok(((key, job), log))
            }
        }
        _ => {
            // The facet's key in the build's store has the target as it is written, its gaps as they are: two
            // packages' `lib:static` are one there, the first's (v4.36.0 has the resolved target).
            let target = k.field(0);
            let ((_, job), log) = fetch_in_core_aux(c, default_pkg, root, target, false, log)?;
            let kind = field(&job, 1).clone();
            if is_anonymous(&kind) {
                return error(
                    log,
                    &format!(
                        "invalid target '{root}': targets of opaque data kinds do not support facets"
                    ),
                );
            }
            let short = k.field(1);
            let short = if is_anonymous(short) {
                Name::str(Name::anonymous(), LString::new("default"))
            } else {
                Name::cast_ref(short).clone()
            };
            let facet = slean_init::core_data::init::prelude::name_append(
                Name::cast_ref(&kind).clone(),
                short,
            );
            let ws = c.ws();
            let Some(cfg) = crate::config::config_target::find_facet_config_q(&facet, &ws)
                .get()
                .cloned()
            else {
                return error(
                    log,
                    &format!(
                        "invalid target '{root}': unknown facet '{}'",
                        Name::cast_ref(facet.as_obj())
                    ),
                );
            };
            let out_kind = field(&cfg, 2).clone();
            let job = c.bind_facet(
                out_kind,
                job,
                target.clone(),
                kind,
                facet.clone().into_obj(),
            );
            Ok(((key2(4, target.clone(), facet.into_obj()), job), log))
        }
    }
}

fn partial_str(k: &Obj) -> String {
    crate::build::key::partial_to_string(k.clone())
        .as_str()
        .to_string()
}

/// `Lake.PartialBuildKey.fetchInCore defaultPkg self`: the full key and its job (`Σ`).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.PartialBuildKey.fetchInCore", world, boxed)]
pub fn partial_build_key_fetch_in_core(
    default_pkg: Obj,
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let c = Cx {
        fetch: &fetch,
        pkg,
        stack,
        store,
        ctx,
    };
    let root = partial_str(&this);
    match fetch_in_core_aux(&c, &default_pkg, &root, &this, true, log) {
        Ok(((key, job), log)) => eresult(0, key2(0, key, job), log),
        Err(r) => r,
    }
}

/// `Lake.PartialBuildKey.fetchIn defaultPkg self`: its job, opaque.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.PartialBuildKey.fetchIn", world, boxed)]
pub fn partial_build_key_fetch_in(
    default_pkg: Obj,
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let c = Cx {
        fetch: &fetch,
        pkg,
        stack,
        store,
        ctx,
    };
    let root = partial_str(&this);
    match fetch_in_core_aux(&c, &default_pkg, &root, &this, true, log) {
        Ok(((_, job), log)) => eresult(0, crate::build::job_basic::to_opaque(job), log),
        Err(r) => r,
    }
}

fn key_str(k: &Obj) -> String {
    crate::build::key::to_string_port(k.clone())
        .as_str()
        .to_string()
}

/// `BuildKey.fetchCore root self`.
fn fetch_core(c: &Cx<'_>, root: &str, this: &Obj, log: Obj) -> Res<Obj> {
    let k = this.ctor().expect("a BuildKey");
    let ws = c.ws();
    let by_key = |n: &Obj, log: Obj| -> Res<Obj> {
        match crate::config::config_target::find_package_by_key_q(
            Name::cast_ref(n).clone(),
            ws.clone(),
        )
        .get()
        .cloned()
        {
            Some(p) => Ok((p, log)),
            None => error(
                log,
                &format!(
                    "invalid target '{root}': package '{}' not found in workspace",
                    Name::cast_ref(n)
                ),
            ),
        }
    };
    match k.tag() {
        0 => {
            let m = k.field(0);
            match crate::config::config_target::workspace_find_module_q(
                Name::cast_ref(m).clone(),
                &ws,
            )
            .get()
            .cloned()
            {
                Some(md) => Ok((job_pure(DATA_KIND_MODULE.get().clone(), md), log)),
                None => error(
                    log,
                    &format!(
                        "invalid target '{root}': module '{}' not found in workspace",
                        Name::cast_ref(m)
                    ),
                ),
            }
        }
        1 => {
            let (p, log) = by_key(k.field(0), log)?;
            Ok((job_pure(DATA_KIND_PACKAGE.get().clone(), p), log))
        }
        2 => {
            let (p, log) = by_key(k.field(0), log)?;
            let m = k.field(1);
            match crate::config::config_target::package_find_target_module_q(
                Name::cast_ref(m).clone(),
                p.clone(),
            )
            .get()
            .cloned()
            {
                Some(md) => Ok((job_pure(DATA_KIND_MODULE.get().clone(), md), log)),
                None => error(
                    log,
                    &format!(
                        "invalid target '{root}': module '{}' not found in package '{}'",
                        Name::cast_ref(m),
                        pretty(&p)
                    ),
                ),
            }
        }
        3 => {
            let (p, log) = by_key(k.field(0), log)?;
            c.fetch(
                crate::build::infos::target(Name::cast_ref(k.field(1)).clone(), p),
                log,
            )
        }
        _ => {
            let target = k.field(0);
            let facet = k.field(1);
            let (job, log) = fetch_core(c, root, target, log)?;
            let kind = field(&job, 1).clone();
            if is_anonymous(&kind) {
                return error(
                    log,
                    &format!(
                        "invalid target '{}': targets of opaque data kinds do not support facets",
                        key_str(this)
                    ),
                );
            }
            let Some(cfg) =
                crate::config::config_target::find_facet_config_q(Name::cast_ref(facet), &ws)
                    .get()
                    .cloned()
            else {
                return error(
                    log,
                    &format!(
                        "invalid target '{root}': unknown facet '{}'",
                        Name::cast_ref(facet)
                    ),
                );
            };
            let out_kind = field(&cfg, 2).clone();
            Ok((
                c.bind_facet(out_kind, job, target.clone(), kind, facet.clone()),
                log,
            ))
        }
    }
}

/// `Lake.BuildKey.fetch self`: `fetchCore self self`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.BuildKey.fetch", erased = [0, 2], world, boxed)]
pub fn build_key_fetch(
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let c = Cx {
        fetch: &fetch,
        pkg,
        stack,
        store,
        ctx,
    };
    let root = key_str(&this);
    match fetch_core(&c, &root, &this, log) {
        Ok((job, log)) => eresult(0, job, log),
        Err(r) => r,
    }
}

/// `Target.fetchIn defaultPkg self` within a port: the partial key's job, checked against the
/// target's data kind.
fn target_fetch_in(c: &Cx<'_>, kind: &Obj, default_pkg: &Obj, key: &Obj, log: Obj) -> Res<Obj> {
    let root = partial_str(key);
    let ((_, job), log) = fetch_in_core_aux(c, default_pkg, &root, key, true, log)?;
    let jk = field(&job, 1);
    if lean_types::externs::init::prelude::name_beq(Name::cast_ref(jk), Name::cast_ref(kind)) {
        return Ok((job, log));
    }
    let actual = if is_anonymous(jk) {
        "unknown".to_string()
    } else {
        format!("'{}'", Name::cast_ref(jk))
    };
    error(
        log,
        &format!(
            "type mismatch in target '{root}': expected '{}', got {actual}",
            Name::cast_ref(kind)
        ),
    )
}

/// `Lake.Target.fetchIn defaultPkg self`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.Target.fetchIn", erased = [0], world, boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, x9, void), red_arg_boxed)]
pub fn target_fetch_in_port(
    kind: Obj,
    default_pkg: Obj,
    this: Obj,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let c = Cx {
        fetch: &fetch,
        pkg,
        stack,
        store,
        ctx,
    };
    match target_fetch_in(&c, &kind, &default_pkg, &this, log) {
        Ok((job, log)) => eresult(0, job, log),
        Err(r) => r,
    }
}

/// `Lake.TargetArray.fetchIn defaultPkg self traceCaption`: the targets' jobs collected.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lake.TargetArray.fetchIn", erased = [0], world, boxed, red_arg(x1, x2, x3, x4, x5, x6 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10, void), red_arg_boxed)]
pub fn target_array_fetch_in(
    kind: Obj,
    default_pkg: Obj,
    this: Obj,
    trace_caption: LString,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let c = Cx {
        fetch: &fetch,
        pkg,
        stack,
        store,
        ctx,
    };
    let mut jobs = Vec::new();
    let mut log = log;
    for t in LArray::<Obj>::cast_ref(&this).iter() {
        match target_fetch_in(&c, &kind, &default_pkg, t, log) {
            Ok((job, l)) => {
                jobs.push(job);
                log = l;
            }
            Err(r) => return r,
        }
    }
    let jobs = LArray::from_vec(jobs);
    eresult(
        0,
        crate::build::job_monad::collect_array(&jobs, trace_caption),
        log,
    )
}

/// `PartialBuildKey.fetchInCoreAux defaultPkg root self facetless`: the key and job of the
/// partial key (`root` names it in errors).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lake.Build.Target.Fetch.0.Lake.PartialBuildKey.fetchInCoreAux",
    world,
    boxed
)]
pub fn partial_build_key_fetch_in_core_aux(
    default_pkg: Obj,
    root: Obj,
    this: Obj,
    facetless: bool,
    fetch: Obj,
    pkg: &LOption<Obj>,
    stack: &Obj,
    store: &Store,
    ctx: &Obj,
    log: Obj,
) -> Obj {
    let c = Cx {
        fetch: &fetch,
        pkg,
        stack,
        store,
        ctx,
    };
    let root = partial_str(&root);
    match fetch_in_core_aux(&c, &default_pkg, &root, &this, facetless, log) {
        Ok(((key, job), log)) => eresult(0, key2(0, key, job), log),
        Err(r) => r,
    }
}
