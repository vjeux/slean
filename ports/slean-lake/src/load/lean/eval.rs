//! Port of Lake's `Lake.Load.Lean.Eval` (`src/lake/Lake/Load/Lean/Eval.lean`): a Lake
//! configuration read out of an elaborated configuration file's environment: its package,
//! targets, scripts, hooks, dependencies, drivers and facets, each declaration tagged with its
//! attribute evaluated (`evalConstCheck`, the original's private `unsafeEvalConstCheck`). Lake
//! code is not under a heartbeat budget.
//!
//! Layouts (`cargo xtask abi-gen --stats`): a `LakefileConfig` holds `pkgDecl`, `depConfigs`,
//! `facetDecls`, `targetDecls`, `targetDeclMap`, `defaultTargets`, `cacheServices` (v4.37),
//! `scripts`, `defaultScripts`, `postUpdateHooks`, `testDriver`, `lintDriver` (0–11). A
//! `PackageDecl`: `baseName`, `keyName`, `origName`, `config` (a `PackageConfig`, `testDriver`
//! 13, `lintDriver` 15 since v4.37's `downloadCacheService?` at 12). A
//! `ConfigDecl`: `pkg`, `name`, `kind`, `config`; `PConfigDecl`, `NConfigDecl` and
//! `KFacetConfig` are single-field wrappers (the same object). A `LeanExeConfig` holds `root`
//! (2). A `Script`: `name`, `fn`, `doc?`. A `PostUpdateHookDecl`: `pkg`, `fn`. A
//! `NamedConfigDecl`: `name`, `config`. An `Except`: 0 `error`, 1 `ok`.

#![forbid(unsafe_code)]

use crate::util::elog::{Failed, Log};
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::Name;

lean_obj::import! {
    /// `Lake.OrderedTagAttribute.getAllEntries`
    fn get_all_entries(attr: &Obj, env: Obj) -> Obj = "l_Lake_OrderedTagAttribute_getAllEntries";
    /// `Lake.ConfigDecl.config?`
    fn config_decl_config(kind: &Obj, decl: &Obj) -> Obj = "l_Lake_ConfigDecl_config_x3f";
    /// `Lean.findDocString?`
    fn find_doc_string(env: Obj, decl: Obj, include_builtin: u8, opts: Obj, ns: Obj, open_decls: Obj) -> Result<Obj, lean_types::init::system::io_error::Error> = "l_Lean_findDocString_x3f";
    /// `Lean.Name.toString`
    fn name_to_string(n: Name, escape: u8) -> LString = "l_Lean_Name_toString";
    /// `Lean.Name.beq`
    fn name_beq(a: &Name, b: &Name) -> u8 = "lean_name_eq";
    /// `Lean.NameMap.insert`
    fn name_map_insert(e: Obj, m: Obj, k: Name, v: Obj) -> Obj = "l_Lean_NameMap_insert";
    /// `Lean.NameMap.find?`
    fn name_map_find(e: Obj, m: &Obj, k: &Name) -> Obj = "l_Lean_NameMap_find_x3f";
    /// `Lean.mkNameMap`
    fn mk_name_map(e: Obj) -> Obj = "l_Lean_mkNameMap";
    /// `Lake.DNameMap.empty`
    fn dname_map_empty(e: Obj) -> Obj = "l_Lake_DNameMap_empty";
}

lean_obj::global! {
    pub static PACKAGE_ATTR: Obj = "l_Lake_packageAttr";
    pub static TARGET_ATTR: Obj = "l_Lake_targetAttr";
    pub static DEFAULT_TARGET_ATTR: Obj = "l_Lake_defaultTargetAttr";
    pub static SCRIPT_ATTR: Obj = "l_Lake_scriptAttr";
    pub static DEFAULT_SCRIPT_ATTR: Obj = "l_Lake_defaultScriptAttr";
    pub static POST_UPDATE_ATTR: Obj = "l_Lake_postUpdateAttr";
    pub static PACKAGE_DEP_ATTR: Obj = "l_Lake_packageDepAttr";
    pub static TEST_DRIVER_ATTR: Obj = "l_Lake_testDriverAttr";
    pub static LINT_DRIVER_ATTR: Obj = "l_Lake_lintDriverAttr";
    pub static MODULE_FACET_ATTR: Obj = "l_Lake_moduleFacetAttr";
    pub static PACKAGE_FACET_ATTR: Obj = "l_Lake_packageFacetAttr";
    pub static LIBRARY_FACET_ATTR: Obj = "l_Lake_libraryFacetAttr";
    /// v4.37's `Lake.cacheServiceAttr` (the cache cluster's port of `DSL.AttributesCore`).
    pub static CACHE_SERVICE_ATTR: Obj = "l_Lake_cacheServiceAttr";
    pub static INST_TYPE_NAME_CONFIG_DECL: Obj = "l_Lake_instTypeNameConfigDecl";
    pub static INST_TYPE_NAME_SCRIPT_FN: Obj = "l_Lake_instTypeNameScriptFn";
    pub static INST_TYPE_NAME_POST_UPDATE_HOOK_DECL: Obj = "l_Lake_instTypeNamePostUpdateHookDecl";
    pub static INST_TYPE_NAME_DEPENDENCY: Obj = "l_Lake_instTypeNameDependency";
    /// v4.37's `Lake.instTypeNameCacheService` (the cache cluster's port of `Config.Cache`).
    pub static INST_TYPE_NAME_CACHE_SERVICE: Obj = "l_Lake_instTypeNameCacheService";
    pub static INST_TYPE_NAME_MODULE_FACET_DECL: Obj = "l_Lake_instTypeNameModuleFacetDecl";
    pub static INST_TYPE_NAME_PACKAGE_FACET_DECL: Obj = "l_Lake_instTypeNamePackageFacetDecl";
    pub static INST_TYPE_NAME_LIBRARY_FACET_DECL: Obj = "l_Lake_instTypeNameLibraryFacetDecl";
    pub static LEAN_EXE_CONFIG_KIND: Obj = "l_Lake_LeanExe_configKind";
    pub static OPTIONS_EMPTY: Obj = "l_Lean_Options_empty";
}

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor object").field(i)
}

fn name(o: &Obj) -> &Name {
    Name::cast_ref(o)
}

fn name_eq(a: &Obj, b: &Obj) -> bool {
    name_beq(name(a), name(b)) != 0
}

/// `toString n` (escaped, as `s!` prints a `Name`).
fn name_str(n: &Obj) -> String {
    name_to_string(name(n).clone(), 1).as_str().to_string()
}

/// `n.toString (escape := false)`.
fn name_raw(n: &Obj) -> String {
    name_to_string(name(n).clone(), 0).as_str().to_string()
}

fn str_of(o: &Obj) -> &str {
    LString::cast_ref(o).as_str()
}

fn array(o: &Obj) -> &LArray<Obj> {
    LArray::<Obj>::cast_ref(o)
}

fn entries(attr: &Obj, env: &Obj) -> Vec<Obj> {
    array(&get_all_entries(attr, env.clone()))
        .iter()
        .cloned()
        .collect()
}

/// An `Except String α`: the value or the message.
fn except(e: Obj) -> Result<Obj, String> {
    let c = e.ctor().expect("an Except");
    if c.tag() == 1 {
        Ok(c.field(0).clone())
    } else {
        Err(str_of(c.field(0)).to_string())
    }
}

/// `Lake.LakefileConfig.loadFromEnv env opts`, a `LogIO` computation.
#[lean_obj::lean_export("Lake.LakefileConfig.loadFromEnv", world, boxed)]
pub fn load_from_env(
    env: lean_types::lean::environment::LeanEnvironment,
    opts: lean_types::lean::data::options::Options,
    log: Obj,
) -> Obj {
    let (env, opts) = (env.into_obj(), opts.into_obj());
    let mut log = Log::of(log);
    let r = load(&mut log, &env, &opts);
    log.finish(r)
}

fn load(log: &mut Log, env: &Obj, opts: &Obj) -> Result<Obj, Failed> {
    let eval = |inst: &Obj, n: &Obj| {
        except(
            unsafe_eval_const_check(
                lean_types::lean::environment::LeanEnvironment::from_obj(env.clone()),
                lean_types::lean::data::options::Options::cast_ref(opts),
                lean_types::init::dynamic::TypeName::from_obj(inst.clone()),
                Name::from_obj(n.clone()),
            )
            .into_obj(),
        )
    };
    // The package declaration.
    let pkg_decl = except(
        package_decl_load_from_env(
            lean_types::lean::environment::LeanEnvironment::from_obj(env.clone()),
            lean_types::lean::data::options::Options::cast_ref(opts),
        )
        .into_obj(),
    )
    .map_err(|e| log.error(&e))?;
    let pretty = name_raw(field(&pkg_decl, 0));
    let key_name = field(&pkg_decl, 1).clone();
    // Targets, in tag order, the first of each name kept (`mkOrdTagMap`, an `RBArray`).
    let mut const_targets: Vec<(Obj, Obj)> = vec![];
    for n in entries(TARGET_ATTR.get(), env) {
        let decl = eval(INST_TYPE_NAME_CONFIG_DECL.get(), &n).map_err(|e| log.error(&e))?;
        if !const_targets.iter().any(|(k, _)| name_eq(k, &n)) {
            const_targets.push((n, decl));
        }
    }
    let mut target_decls = vec![];
    for (_, decl) in &const_targets {
        if !name_eq(field(decl, 0), &key_name) {
            return Err(log.error(&format!(
                "target '{}' was defined in package '{}', but registered under '{}'",
                name_str(field(decl, 1)),
                name_str(field(decl, 0)),
                name_str(&key_name)
            )));
        }
        target_decls.push(decl.clone());
    }
    let mut target_decl_map = dname_map_empty(Obj::boxed(0));
    for decl in &target_decls {
        let n = field(decl, 1);
        let found = name_map_find(Obj::boxed(0), &target_decl_map, name(n));
        if let Some(orig) = LOption::<Obj>::cast_ref(&found).get() {
            return Err(log.error(&format!(
                "{pretty}: target '{}' was already defined as a '{}', but then redefined as a '{}'",
                name_str(n),
                name_str(field(orig, 2)),
                name_str(field(decl, 2))
            )));
        }
        target_decl_map = name_map_insert(
            Obj::boxed(0),
            target_decl_map,
            name(n).clone(),
            decl.clone(),
        );
    }
    // Executables have distinct root modules.
    let mut exe_roots: Vec<(Obj, Obj)> = vec![];
    for decl in &target_decls {
        let cfg = config_decl_config(LEAN_EXE_CONFIG_KIND.get(), decl);
        if let Some(exe) = LOption::<Obj>::cast_ref(&cfg).get() {
            let root = field(exe, 2);
            if let Some((_, orig)) = exe_roots.iter().find(|(r, _)| name_eq(r, root)) {
                return Err(log.error(&format!(
                    "{pretty}: executable '{}' has the same root module '{}' as executable '{}'",
                    name_str(field(decl, 1)),
                    name_str(root),
                    name_str(orig)
                )));
            }
            exe_roots.push((root.clone(), field(decl, 1).clone()));
        }
    }
    let target_named = |n: &Obj| {
        const_targets
            .iter()
            .find(|(k, _)| name_eq(k, n))
            .map(|(_, d)| field(d, 1).clone())
    };
    let mut default_targets = vec![];
    for n in entries(DEFAULT_TARGET_ATTR.get(), env) {
        match target_named(&n) {
            Some(t) => default_targets.push(t),
            None => {
                return Err(log.error(&format!(
                    "{pretty}: package is missing target '{}' marked as a default",
                    name_str(&n)
                )));
            }
        }
    }
    // v4.37: the cache services (`cache_service` declarations), keyed by their names
    // (`.mkSimple name.toString`); a service without one fails the load.
    let mut cache_services = mk_name_map(Obj::boxed(0));
    for n in entries(CACHE_SERVICE_ATTR.get(), env) {
        let service = eval(INST_TYPE_NAME_CACHE_SERVICE.get(), &n).map_err(|e| log.error(&e))?;
        let Some(service_name) = crate::config::cache::cache_service_name_q(&service)
            .get()
            .cloned()
        else {
            return Err(log.error(&format!(
                "{pretty}: invalid cache service {}: missing name",
                name_str(&n)
            )));
        };
        let key = {
            use lean_types::init::prelude::NameApi;
            Name::str(
                Name::anonymous(),
                crate::config::cache::cache_service_name_to_string(&service_name),
            )
        };
        cache_services = name_map_insert(Obj::boxed(0), cache_services, key, service);
    }
    // Scripts (`mkTagMap`: a `NameMap`, later tags of a name replacing earlier ones).
    let mut scripts = mk_name_map(Obj::boxed(0));
    for n in entries(SCRIPT_ATTR.get(), env) {
        let script_name = format!("{pretty}/{}", name_raw(&n));
        let f = eval(INST_TYPE_NAME_SCRIPT_FN.get(), &n).map_err(|e| log.error(&e))?;
        let doc = log.io(find_doc_string(
            env.clone(),
            n.clone(),
            1,
            OPTIONS_EMPTY.get().clone(),
            Obj::boxed(0),
            Obj::boxed(0),
        ))?;
        let script = Obj::new_ctor(0, [LString::new(&script_name).into_obj(), f, doc], 0).finish();
        scripts = name_map_insert(Obj::boxed(0), scripts, name(&n).clone(), script);
    }
    let script_named = |n: &Obj| {
        let r = name_map_find(Obj::boxed(0), &scripts, name(n));
        LOption::<Obj>::cast_ref(&r).get().cloned()
    };
    let mut default_scripts = vec![];
    for n in entries(DEFAULT_SCRIPT_ATTR.get(), env) {
        match script_named(&n) {
            Some(s) => default_scripts.push(s),
            None => {
                return Err(log.error(&format!(
                    "{pretty}: package is missing script '{}' marked as a default",
                    name_str(&n)
                )));
            }
        }
    }
    // Post-update hooks: the hook functions (an `OpaquePostUpdateHook` is the hook, whose
    // single field is its function).
    let mut hooks = vec![];
    for n in entries(POST_UPDATE_ATTR.get(), env) {
        let decl =
            eval(INST_TYPE_NAME_POST_UPDATE_HOOK_DECL.get(), &n).map_err(|e| log.error(&e))?;
        if !name_eq(field(&decl, 0), &key_name) {
            return Err(log.error(&format!(
                "post-update hook was defined in '{}', but was registered in '{}'",
                name_str(field(&decl, 0)),
                name_str(&key_name)
            )));
        }
        hooks.push(field(&decl, 1).clone());
    }
    let mut dep_configs = vec![];
    for n in entries(PACKAGE_DEP_ATTR.get(), env) {
        dep_configs.push(eval(INST_TYPE_NAME_DEPENDENCY.get(), &n).map_err(|e| log.error(&e))?);
    }
    let pkg_config = field(&pkg_decl, 3);
    let driver = |log: &mut Log,
                  attr: &Obj,
                  what: &str,
                  tag: &str,
                  configured: &Obj,
                  set: &str|
     -> Result<Obj, Failed> {
        let mut drivers: Vec<Obj> = vec![];
        for n in entries(attr, env) {
            if let Some(t) = target_named(&n) {
                drivers.push(t);
            } else if script_named(&n).is_some() {
                drivers.push(n);
            } else {
                return Err(log.error(&format!(
                    "{pretty}: package is missing script or target '{}' marked as a {what}",
                    name_str(&n)
                )));
            }
        }
        if drivers.len() > 1 {
            return Err(log.error(&format!("{pretty}: only one {tag}")));
        }
        match drivers.first() {
            Some(d) if str_of(configured).is_empty() => Ok(LString::new(&name_str(d)).into_obj()),
            Some(_) => Err(log.error(&format!("{pretty}: cannot both set {set}"))),
            None => Ok(configured.clone()),
        }
    };
    let test_driver = driver(
        log,
        TEST_DRIVER_ATTR.get(),
        "test driver",
        "script, executable, or library can be tagged @[test_driver]",
        field(pkg_config, 13),
        "testDriver and use @[test_driver]",
    )?;
    let lint_driver = driver(
        log,
        LINT_DRIVER_ATTR.get(),
        "lint driver",
        "script or executable can be tagged @[lint_driver]",
        field(pkg_config, 15),
        "lintDriver and use @[lint_driver]",
    )?;
    // Facets (a `KFacetConfig` is its `FacetConfig`).
    let mut facet_decls = vec![];
    for (attr, inst) in [
        (
            MODULE_FACET_ATTR.get(),
            INST_TYPE_NAME_MODULE_FACET_DECL.get(),
        ),
        (
            PACKAGE_FACET_ATTR.get(),
            INST_TYPE_NAME_PACKAGE_FACET_DECL.get(),
        ),
        (
            LIBRARY_FACET_ATTR.get(),
            INST_TYPE_NAME_LIBRARY_FACET_DECL.get(),
        ),
    ] {
        for n in entries(attr, env) {
            let decl = eval(inst, &n).map_err(|e| log.error(&e))?;
            facet_decls.push(
                Obj::new_ctor(0, [field(&decl, 0).clone(), field(&decl, 1).clone()], 0).finish(),
            );
        }
    }
    Ok(Obj::new_ctor(
        0,
        [
            pkg_decl.clone(),
            LArray::from_vec(dep_configs).into_obj(),
            LArray::from_vec(facet_decls).into_obj(),
            LArray::from_vec(target_decls).into_obj(),
            target_decl_map,
            LArray::from_vec(default_targets).into_obj(),
            cache_services,
            scripts,
            LArray::from_vec(default_scripts).into_obj(),
            LArray::from_vec(hooks).into_obj(),
            test_driver,
            lint_driver,
        ],
        0,
    )
    .finish())
}

/// `Lake.unsafeEvalConstCheck env opts α const` (private; the implementation of
/// `evalConstCheck`): the value of `const`, whose type must be the constant
/// `TypeName.typeName α`.
#[lean_obj::lean_export("_private.Lake.Load.Lean.Eval.0.Lake.unsafeEvalConstCheck", erased = [2], boxed, red_arg(x0, x1 borrowed, x3, x4), red_arg_boxed)]
pub fn unsafe_eval_const_check(
    env: lean_types::lean::environment::LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
    inst: lean_types::init::dynamic::TypeName<Obj>,
    name: Name,
) -> lean_types::init::prelude::Except<LString, Obj> {
    use lean_types::init::prelude::{ExceptApi, ExceptView};
    use lean_types::lean::expr::ExprView;
    let ty_name = Name::cast_ref(inst.as_obj()).clone();
    let Some(info) = slean_lean::env::environment::find_q(env.clone(), name.clone(), false)
        .get()
        .cloned()
    else {
        let n = name_to_string(name, 1);
        return lean_types::init::prelude::Except::error(LString::new(&format!(
            "unknown constant '{}'",
            n.as_str()
        )));
    };
    let ty = slean_lean::data::vocab::declaration::ci_type(&info);
    match ty.view() {
        ExprView::Const { decl_name, .. } if name_beq(decl_name, &ty_name) != 0 => {
            let value = slean_lean::env::environment::eval_const(&env, opts, &name, true);
            if let ExceptView::Ok { a0 } = value.view()
                && has_no_text(a0)
            {
                return lean_types::init::prelude::Except::error(LString::new(&format!(
                    "'{}' holds a string whose bytes are no UTF-8",
                    name_to_string(name, 1).as_str()
                )));
            }
            value
        }
        _ => throw_unexpected_type(inst, name),
    }
}

/// spec 010 FR84: whether a string in the configuration `value` is no text, which only `unsafe` code makes. Lake's paths and
/// names are texts: it would build in another directory, named by the text that stands for that string. (Stock Lean's
/// compiler finds no file by such a name.) What a function or a task of it gives later isn't asked.
fn has_no_text(value: &Obj) -> bool {
    use lean_obj::graph::{Node, node};
    let mut met = std::collections::HashSet::new();
    let mut todo = vec![value];
    while let Some(o) = todo.pop() {
        if o.is_string() {
            if !LString::cast_ref(o).is_text() {
                return true;
            }
            continue;
        }
        let parts = match node(o) {
            Node::Ctor { fields, .. } | Node::Array(fields) => fields,
            Node::Thunk(Some(value)) | Node::Ref(value) => std::slice::from_ref(value),
            _ => continue,
        };
        if met.insert(o.addr()) {
            todo.extend(parts);
        }
    }
    false
}

/// `Lake.unsafeEvalConstCheck.throwUnexpectedType` (private): "unexpected type at …".
#[lean_obj::lean_export("_private.Lake.Load.Lean.Eval.0.Lake.unsafeEvalConstCheck.throwUnexpectedType", erased = [0], red_arg(x1, x2))]
pub fn throw_unexpected_type(
    inst: lean_types::init::dynamic::TypeName<Obj>,
    name: Name,
) -> lean_types::init::prelude::Except<LString, Obj> {
    use lean_types::init::prelude::ExceptApi;
    let ty_name = Name::cast_ref(inst.as_obj()).clone();
    let msg = format!(
        "unexpected type at '{}', `{}` expected",
        name_to_string(name, 1).as_str(),
        name_to_string(ty_name, 1).as_str()
    );
    lean_types::init::prelude::Except::error(LString::new(&msg))
}

/// `Lake.PackageDecl.loadFromEnv env opts` (private): the value of the one declaration tagged
/// `package`.
#[lean_obj::lean_export("_private.Lake.Load.Lean.Eval.0.Lake.PackageDecl.loadFromEnv", boxed)]
pub fn package_decl_load_from_env(
    env: lean_types::lean::environment::LeanEnvironment,
    opts: &lean_types::lean::data::options::Options,
) -> lean_types::init::prelude::Except<LString, Obj> {
    use lean_types::init::prelude::ExceptApi;
    let entries = get_all_entries(PACKAGE_ATTR.get(), env.clone().into_obj());
    let entries = LArray::<Name>::from_obj(entries);
    match entries.len() {
        0 => lean_types::init::prelude::Except::error(LString::new(
            "configuration file is missing a `package` declaration",
        )),
        1 => {
            // `TypeName PackageDecl`: the name `Lake.PackageDecl`.
            let ty = lean_types::init::dynamic::TypeName::from_obj(
                lean_name!("Lake.PackageDecl").into_obj(),
            );
            let decl = entries.iter().next().expect("one entry").clone();
            unsafe_eval_const_check(env, opts, ty, decl)
        }
        _ => lean_types::init::prelude::Except::error(LString::new(
            "configuration file has multiple `package` declarations",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 010 FR84: a configuration with a string that is no text, wherever it is in it, is told from one without.
    #[test]
    fn a_string_that_is_no_text_is_found_in_a_configuration() {
        let config = |dir: LString| {
            let array = LArray::from_vec(vec![LString::new("a").into_obj(), dir.into_obj()]);
            let inner = Obj::new_ctor(1, [Obj::boxed(3), array.into_obj()], 0).finish();
            Obj::new_ctor(0, [inner.clone(), inner], 8).finish()
        };
        assert!(!has_no_text(&config(LString::new("ä"))));
        assert!(has_no_text(&config(LString::from_bytes(b"src/\xff"))));
    }
}
