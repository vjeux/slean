//! Port of Lake's `Lake.CLI.Translate.Toml` (`src/lake/Lake/CLI/Translate/Toml.lean`): a
//! declarative Lake configuration as a TOML table. The `toToml` functions `gen_toml_encoders%`
//! generates are generated (`gen/encoders.rs`, spec 016); the instances they read by symbol
//! are the compiled closures (at the end of this file), and the functions generic over those
//! instances run as their `_redArg` forms, translated from their IR (spec 016). Lake code is
//! not under a heartbeat budget.
//!
//! A TOML `Value` is `string` (0), `integer` (1), `float` (2), `boolean` (3), `dateTime` (4),
//! `array` (5) or `table'` (6), each with its reference syntax (`Syntax.missing` here) first; a
//! `Table` is a `NameDict Value` ordered by `Name.quickCmp`.

#![forbid(unsafe_code)]

use crate::toml::dict;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax, SyntaxApi};
use slean_base::names::NameLit;

type LeanOptionValue = lean_types::lean::util::lean_options::LeanOptionValue;
type LeanOption = lean_types::lean::util::lean_options::LeanOption;

fn missing() -> Obj {
    Syntax::missing().into_obj()
}

/// `.string .missing s`.
fn string(s: LString) -> Obj {
    Obj::new_ctor(0, [missing(), s.into_obj()], 0).finish()
}

/// `.boolean .missing b`.
fn boolean(b: bool) -> Obj {
    Obj::new_ctor(3, [missing()], 1).u8(0, b as u8).finish()
}

/// `.array .missing vs`.
fn array(vs: Vec<Obj>) -> Obj {
    Obj::new_ctor(5, [missing(), LArray::from_vec(vs).into_obj()], 0).finish()
}

/// `.table .missing t`.
fn table(t: Obj) -> Obj {
    Obj::new_ctor(6, [missing(), t], 0).finish()
}

/// `toToml n` of a name: its escaped string.
fn name_value(n: Name) -> Obj {
    string(slean_init::core_data::init::data::to_string::name::name_to_string(n, true))
}

/// `Table.insert k v t`.
fn insert(t: Obj, k: NameLit, v: Obj) -> Obj {
    dict::insert_by(
        &dict::name_order,
        slean_lean::data::names::of(k).into_obj(),
        v,
        t,
    )
}

/// `Table.insert k v t` with a name key.
fn insert_name(t: Obj, k: Name, v: Obj) -> Obj {
    dict::insert_by(&dict::name_order, k.into_obj(), v, t)
}

/// `Table.empty`.
fn empty() -> Obj {
    dict::empty_dict()
}

/// Whether a table has no entries.
fn table_is_empty(t: &Obj) -> bool {
    dict::items(t).is_empty()
}

/// `Lake.Toml.encodeLeanOptionValue v`: the string, boolean or integer.
#[lean_obj::lean_export("Lake.Toml.encodeLeanOptionValue")]
pub fn encode_lean_option_value(v: LeanOptionValue) -> Obj {
    let v = v.into_obj();
    let c = v.ctor().expect("a LeanOptionValue");
    match c.tag() {
        0 => string(LString::cast_ref(c.field(0)).clone()),
        1 => boolean(c.u8(0) != 0),
        _ => {
            let n = lean_obj::Int::of_nat(Nat::cast_ref(c.field(0)));
            Obj::new_ctor(1, [missing(), n.into_obj()], 0).finish()
        }
    }
}

/// `Lake.Toml.encodeLeanOptions opts`: each option's value under its name.
#[lean_obj::lean_export("Lake.Toml.encodeLeanOptions", boxed)]
pub fn encode_lean_options(opts: &LArray<LeanOption>) -> Obj {
    opts.iter().fold(empty(), |t, opt| {
        let c = opt.as_obj().ctor().expect("a LeanOption");
        insert_name(
            t,
            Name::cast_ref(c.field(0)).clone(),
            encode_lean_option_value(LeanOptionValue::cast_ref(c.field(1)).clone()),
        )
    })
}

/// `Lake.StrPatDescr.toToml p`: the strings, or `{startsWith = …}`/`{endsWith = …}`.
#[lean_obj::lean_export("Lake.StrPatDescr.toToml")]
pub fn str_pat_descr_to_toml(p: Obj) -> Obj {
    let c = p.ctor().expect("a StrPatDescr");
    match c.tag() {
        0 => array(
            LArray::<LString>::cast_ref(c.field(0))
                .iter()
                .map(|s| string(s.clone()))
                .collect(),
        ),
        1 => table(insert(
            empty(),
            name!("startsWith"),
            string(LString::cast_ref(c.field(0)).clone()),
        )),
        _ => table(insert(
            empty(),
            name!("endsWith"),
            string(LString::cast_ref(c.field(0)).clone()),
        )),
    }
}

/// `encodeSingleton? name a` with `a` already encoded: `{name = a}`.
fn singleton(n: NameLit, a: Option<Obj>) -> Option<Obj> {
    a.map(|v| table(insert(empty(), n, v)))
}

/// `Pattern.toToml?` of a string pattern: its description (anonymous), none (`default`), `"*"`
/// (`star`) or `{preset = name}`.
fn str_pattern_to_toml(p: &Obj) -> Option<Obj> {
    use lean_types::containers::OptionApi;
    let c = p.ctor().expect("a Pattern");
    let n = Name::cast_ref(c.field(1));
    if n.as_obj().unbox() == Some(0) {
        return lean_types::Option::<Obj>::cast_ref(c.field(2))
            .get()
            .and_then(str_pattern_descr_to_toml);
    }
    if *n == lean_name!("default") {
        return None;
    }
    if *n == lean_name!("star") {
        return Some(string(LString::new("*")));
    }
    Some(table(insert(
        empty(),
        name!("preset"),
        name_value(n.clone()),
    )))
}

/// `toToml?` of an array of string patterns (`encodeArray?`).
fn str_pattern_array_to_toml(xs: &Obj) -> Option<Obj> {
    let vs: Option<Vec<Obj>> = LArray::<Obj>::cast_ref(xs)
        .iter()
        .map(str_pattern_to_toml)
        .collect();
    vs.map(array)
}

/// `PatternDescr.toToml?` of a string pattern description.
fn str_pattern_descr_to_toml(p: &Obj) -> Option<Obj> {
    let c = p.ctor().expect("a PatternDescr");
    match c.tag() {
        0 => singleton(name!("not"), str_pattern_to_toml(c.field(0))),
        1 => singleton(name!("all"), str_pattern_array_to_toml(c.field(0))),
        2 => singleton(name!("any"), str_pattern_array_to_toml(c.field(0))),
        _ => Some(str_pat_descr_to_toml(c.field(0).clone())),
    }
}

/// `Lake.PathPatDescr.toToml? p`: `{path = …}`, `{extension = …}` or `{fileName = …}` of the
/// string pattern, none when it has no encoding.
#[lean_obj::lean_export("Lake.PathPatDescr.toToml?")]
pub fn path_pat_descr_to_toml_q(p: Obj) -> lean_types::Option<Obj> {
    use lean_types::containers::OptionApi;
    let c = p.ctor().expect("a PathPatDescr");
    let n = match c.tag() {
        0 => name!("path"),
        1 => name!("extension"),
        _ => name!("fileName"),
    };
    lean_types::Option::from_option(singleton(n, str_pattern_to_toml(c.field(0))))
}

/// `Lake.encodeFacets facets`: the facet names without their head.
#[lean_obj::lean_export("Lake.encodeFacets")]
pub fn encode_facets(facets: LArray<Name>) -> Obj {
    array(
        facets
            .iter()
            .map(|f| name_value(crate::util::name::erase_head(f.clone())))
            .collect(),
    )
}

/// `Lake.Dependency.toToml dep t`: the dependency's `require` entry.
#[lean_obj::lean_export("Lake.Dependency.toToml")]
pub fn dependency_to_toml(dep: Obj, t: Obj) -> Obj {
    use lean_types::containers::OptionApi;
    let c = dep.ctor().expect("a Dependency");
    let opt = |o: &Obj| lean_types::Option::<Obj>::cast_ref(o).get().cloned();
    let s = |o: &Obj| LString::cast_ref(o).clone();
    let mut t = insert(
        t,
        name!("name"),
        name_value(Name::cast_ref(c.field(0)).clone()),
    );
    let scope = s(c.field(1));
    if !scope.as_str().is_empty() {
        t = insert(t, name!("scope"), string(scope));
    }
    let src = opt(c.field(3));
    // `version`
    if let Some(v) = c.field(2).ctor() {
        if v.tag() == 1 {
            let rev = s(v.field(0));
            let git_rev = src.as_ref().and_then(|src| {
                let sc = src.ctor().expect("a DependencySrc");
                if sc.tag() == 1 {
                    opt(sc.field(1))
                } else {
                    None
                }
            });
            match git_rev {
                Some(g) if src.is_some() => {
                    if LString::cast_ref(&g).as_bytes() != rev.as_bytes() {
                        t = insert(
                            t,
                            name!("version"),
                            string(LString::new(&format!("git#{}", rev.as_str()))),
                        );
                    }
                }
                _ => t = insert(t, name!("rev"), string(rev)),
            }
        } else {
            // `.ver ver`: the range's string.
            let range = v.field(0);
            t = insert(
                t,
                name!("version"),
                string(s(range.ctor().expect("a VerRange").field(0))),
            );
        }
    }
    if let Some(src) = src {
        let sc = src.ctor().expect("a DependencySrc");
        if sc.tag() == 0 {
            let dir = crate::util::file_path::mk_rel_path_string(
                lean_types::init::system::file_path::FilePath::cast_ref(sc.field(0)).clone(),
            );
            t = insert(t, name!("path"), string(dir));
            if sc.u8(0) != 0 {
                t = insert(t, name!("copy"), boolean(true));
            }
        } else {
            t = insert(t, name!("git"), string(s(sc.field(0))));
            if let Some(rev) = opt(sc.field(1)) {
                t = insert(t, name!("rev"), string(s(&rev)));
            }
            if let Some(dir) = opt(sc.field(2)) {
                let dir = crate::util::file_path::mk_rel_path_string(
                    lean_types::init::system::file_path::FilePath::cast_ref(&dir).clone(),
                );
                t = insert(t, name!("subDir"), string(dir));
            }
        }
    }
    // `options`: each option's string under its name.
    let mut opts = empty();
    for (k, v) in name_map_entries(c.field(4)) {
        opts = insert_name(opts, Name::cast_ref(&k).clone(), string(s(&v)));
    }
    if !table_is_empty(&opts) {
        t = insert(t, name!("options"), table(opts));
    }
    t
}

/// The entries of a `NameMap` (a `Std.TreeMap`) in order.
fn name_map_entries(m: &Obj) -> Vec<(Obj, Obj)> {
    // `Impl.inner size k v l r`; `Impl.leaf` is a scalar.
    fn go(m: &Obj, out: &mut Vec<(Obj, Obj)>) {
        if let Some(c) = m.ctor() {
            go(c.field(3), out);
            out.push((c.field(1).clone(), c.field(2).clone()));
            go(c.field(4), out);
        }
    }
    let mut out = Vec::new();
    go(m, &mut out);
    out
}

use crate::config::encoding::{
    input_dir_config_to_toml, input_file_config_to_toml, lean_exe_config_to_toml,
    lean_lib_config_to_toml,
};

/// The tables `to_toml` makes of the package's targets of `kind`.
fn toml_targets(pkg: &Obj, kind: NameLit, to_toml: impl Fn(Name, Obj, Obj) -> Obj) -> Vec<Obj> {
    let decls = LArray::<Obj>::cast_ref(pkg.ctor().expect("a Package").field(15));
    let kind = slean_lean::data::names::of(kind);
    decls
        .iter()
        .filter_map(|t| {
            let c = t.ctor().expect("a ConfigDecl");
            if *Name::cast_ref(c.field(2)) != kind {
                return None;
            }
            Some(to_toml(
                Name::cast_ref(c.field(1)).clone(),
                c.field(3).clone(),
                empty(),
            ))
        })
        .collect()
}

/// `_private.Lake.CLI.Translate.Toml.0.Lake.Package.mkTomlTargets pkg kind toToml`: `toToml` of
/// each target of `kind`.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Toml.0.Lake.Package.mkTomlTargets")]
pub fn package_mk_toml_targets(pkg: Obj, kind: Name, to_toml: Obj) -> LArray<Obj> {
    let decls = LArray::<Obj>::cast_ref(pkg.ctor().expect("a Package").field(15));
    let f = lean_obj::closure::Closure::cast_ref(&to_toml);
    let mut out = Vec::new();
    for t in decls.iter() {
        let c = t.ctor().expect("a ConfigDecl");
        if *Name::cast_ref(c.field(2)) == kind {
            out.push(f.apply2(c.field(1).clone(), c.field(3).clone()));
        }
    }
    LArray::from_vec(out)
}

/// `Lake.Package.mkTomlConfig pkg t`: a TOML table that encodes the package's declarative
/// configuration.
#[lean_obj::lean_export("Lake.Package.mkTomlConfig")]
pub fn package_mk_toml_config(pkg: Obj, t: Obj) -> Obj {
    let c = pkg.ctor().expect("a Package");
    // `{pkg.config with testDriver := pkg.testDriver, lintDriver := pkg.lintDriver}`
    let mut cfg = c.field(6).copy_ctor().expect("a PackageConfig");
    {
        let mut m = cfg.make_mut().expect("a PackageConfig");
        m.set(13, c.field(23).clone());
        m.set(15, c.field(24).clone());
    }
    let mut t = package_config_to_toml(Name::cast_ref(c.field(3)).clone(), cfg, t);
    let default_targets = LArray::<Name>::cast_ref(c.field(17));
    if !default_targets.is_empty() {
        let vs = default_targets
            .iter()
            .map(|n| name_value(n.clone()))
            .collect();
        t = insert(t, name!("defaultTargets"), array(vs));
    }
    let deps = LArray::<Obj>::cast_ref(c.field(12));
    if !deps.is_empty() {
        let vs = deps
            .iter()
            .map(|d| table(dependency_to_toml(d.clone(), empty())))
            .collect();
        t = insert(t, name!("require"), array(vs));
    }
    // v4.37: `smartInsert `cache_service pkg.cacheServices` (the package's field 18): each
    // service's table (`CacheService.toToml`, under its name's string), unless there are none.
    let services = name_map_entries(c.field(18));
    if !services.is_empty() {
        let vs = services
            .into_iter()
            .map(|(n, s)| {
                let name = slean_lean::data::data::name::get_string_bang(Name::cast_ref(&n));
                table(cache_service_to_toml(name, &s, empty()))
            })
            .collect();
        t = insert(t, name!("cache_service"), array(vs));
    }
    let targets: [(NameLit, fn(Name, Obj, Obj) -> Obj); 4] = [
        (name!("lean_lib"), lean_lib_config_to_toml),
        (name!("lean_exe"), lean_exe_config_to_toml),
        (name!("input_file"), input_file_config_to_toml),
        (name!("input_dir"), input_dir_config_to_toml),
    ];
    for (kind, to_toml) in targets {
        let ts = toml_targets(&pkg, kind, to_toml);
        if !ts.is_empty() {
            t = insert(t, kind, array(ts.into_iter().map(table).collect()));
        }
    }
    t
}

/// `PackageConfig.toToml n cfg t` (the generated declaration; its leading argument is unused).
fn package_config_to_toml(n: Name, cfg: Obj, t: Obj) -> Obj {
    let unused = Obj::boxed(0);
    crate::config::encoding::package_config_to_toml(Name::cast_ref(&unused), n, cfg, t)
}

/// `Lake.CacheService.toToml name service t` (new in v4.37): the service's name and kind, then
/// a Reservoir service's API endpoint, or an S3 service's artifact and revision endpoints and
/// whether it has package scopes.
#[lean_obj::lean_export("Lake.CacheService.toToml", boxed)]
pub fn cache_service_to_toml(name: LString, service: &Obj, t: Obj) -> Obj {
    use crate::config::cache as cc;
    let t = insert(t, name!("name"), string(name));
    if cc::cache_service_kind(service) == 0 {
        // `.reservoir`
        let t = insert(t, name!("kind"), string(LString::new("reservoir")));
        insert(
            t,
            name!("apiEndpoint"),
            string(cc::cache_service_api_endpoint(service)),
        )
    } else {
        // `.s3`
        let t = insert(t, name!("kind"), string(LString::new("s3")));
        let t = insert(
            t,
            name!("artifactEndpoint"),
            string(cc::cache_service_artifact_endpoint(service)),
        );
        let t = insert(
            t,
            name!("revisionEndpoint"),
            string(cc::cache_service_revision_endpoint(service)),
        );
        insert(
            t,
            name!("hasPackageScopes"),
            boolean(cc::cache_service_has_package_scopes(service)),
        )
    }
}

/// The instance lambdas FR46's generated objects close over (Lake/CLI/Translate/Toml.lean).
pub mod lams {
    use super::*;

    /// `instToTomlBackend`'s `toToml` (`_lam_0`): the backend's name as a string.
    #[lean_obj::lean_export("Lake.instToTomlBackend._lam_0", boxed)]
    pub fn inst_to_toml_backend(b: u8) -> Obj {
        string(crate::config::lean_config::backend_to_string(b))
    }

    /// `instToTomlBuildType`'s `toToml` (`_lam_0`): the build type's name as a string.
    #[lean_obj::lean_export("Lake.instToTomlBuildType._lam_0", boxed)]
    pub fn inst_to_toml_build_type(t: u8) -> Obj {
        string(crate::config::lean_config::build_type_to_string(t))
    }

    /// `instToTomlCacheServiceKind`'s `toToml` (`_lam_0`, `⟨(toToml ·.toString)⟩`, new in
    /// v4.37): the kind's name as a string.
    #[lean_obj::lean_export("Lake.instToTomlCacheServiceKind._lam_0", boxed)]
    pub fn inst_to_toml_cache_service_kind(k: u8) -> Obj {
        string(crate::config::cache::cache_service_kind_to_string(k))
    }

    /// `instToTomlDependency`'s `toToml` (`_lam_0`, `⟨(toToml ·.toToml)⟩`): the dependency's
    /// table (`Dependency.toToml dep {}`) as a value.
    #[lean_obj::lean_export("Lake.instToTomlDependency._lam_0")]
    pub fn inst_to_toml_dependency(dep: Obj) -> Obj {
        table(dependency_to_toml(dep, empty()))
    }

    /// `instToTomlGlob`'s `toToml` (`_lam_0`, `⟨(toToml ·.toString)⟩`): the glob as a string.
    #[lean_obj::lean_export("Lake.instToTomlGlob._lam_0")]
    pub fn inst_to_toml_glob(g: Obj) -> Obj {
        string(crate::config::glob::to_string_port(g))
    }

    /// `instToTomlLeanVer`'s `toToml` (`_lam_0`, `⟨(toToml <| toString ·)⟩`): the version as a
    /// string (`LeanVer` is `StdVer`, whose `ToString` is `StdVer.toString`).
    #[lean_obj::lean_export("Lake.instToTomlLeanVer._lam_0")]
    pub fn inst_to_toml_lean_ver(v: Obj) -> Obj {
        string(crate::util::version::std_ver_to_string(v))
    }

    /// `instToTomlArrayLeanOption`'s `toToml` (`_lam_0`): the options as a table.
    #[lean_obj::lean_export("Lake.instToTomlArrayLeanOption._lam_0", boxed)]
    pub fn inst_to_toml_array_lean_option(opts: &Obj) -> Obj {
        table(encode_lean_options(&LArray::from_obj(opts.clone())))
    }

    /// `instSmartInsertBackend`'s `smartInsert k b t` (`_lam_0`): `t` for `.default`
    /// (constructor 2), else `b` as a string under `k`.
    #[lean_obj::lean_export("Lake.instSmartInsertBackend._lam_0", boxed)]
    pub fn inst_smart_insert_backend(k: Obj, b: u8, t: Obj) -> Obj {
        if b == 2 {
            t
        } else {
            insert_name(
                t,
                Name::from_obj(k),
                string(crate::config::lean_config::backend_to_string(b)),
            )
        }
    }
}

// ----- The instances the generated `toToml` functions (`gen/encoders.rs`) read by symbol. Each is
// its compiled closure: over the instance's function, its lambda (translated from its IR, spec
// 016 FR53) or, for `instToToml?Pattern`, `Pattern.toToml?`'s `_redArg` form with the instance
// argument (what the compiled closure, over the declaration with its erased type arguments fixed,
// calls).

lean_obj::import! {
    pap fn beq_file_path_lam() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Toml_0__Lake_instBEqFilePath__lake___lam__0___boxed" / 2;
    pap fn encode_facets_pap() -> lean_obj::closure::Closure = "l_Lake_encodeFacets" / 1;
    pap fn to_toml_partial_build_key_lam() -> lean_obj::closure::Closure = "l___private_Lake_CLI_Translate_Toml_0__Lake_instToTomlPartialBuildKey___lam__0" / 1;
    pap fn str_pat_descr_to_toml_pap() -> lean_obj::closure::Closure = "l_Lake_StrPatDescr_toToml" / 1;
    pap fn path_pat_descr_to_toml_q_pap() -> lean_obj::closure::Closure = "l_Lake_PathPatDescr_toToml_x3f" / 1;
    pap fn pattern_to_toml_q_pap(inst: Obj) -> lean_obj::closure::Closure = "l_Lake_Pattern_toToml_x3f___redArg" / 2;
}

/// `instBEqFilePath_lake` (the local `BEq FilePath`: `a.normalize == b.normalize`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Toml.0.Lake.instBEqFilePath_lake",
    module = "Lake.CLI.Translate.Toml"
)]
pub fn inst_beq_file_path() -> Obj {
    beq_file_path_lam().into_obj()
}

/// `instEncodeFieldLeanLibConfigMkStr1ArrayName n`, the `defaultFacets` field's encoder:
/// `⟨encodeFacets⟩`.
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Toml.0.Lake.instEncodeFieldLeanLibConfigMkStr1ArrayName",
    boxed,
    red_arg(void),
    red_arg_boxed
)]
pub fn inst_encode_field_lean_lib_config_default_facets(_n: &Name) -> Obj {
    encode_facets_pap().into_obj()
}

/// `instEncodeFieldOfToToml` (`encodeField := toToml`): the `ToToml` instance itself.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Toml.0.Lake.instEncodeFieldOfToToml", erased = [0, 1], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn inst_encode_field_of_to_toml(_name: &Name, inst: &Obj) -> Obj {
    inst.clone()
}

/// `instToTomlPartialBuildKey` (`toToml k := k.toString`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Toml.0.Lake.instToTomlPartialBuildKey",
    module = "Lake.CLI.Translate.Toml"
)]
pub fn inst_to_toml_partial_build_key() -> Obj {
    to_toml_partial_build_key_lam().into_obj()
}

/// `instToTomlStrPatDescr` (`⟨StrPatDescr.toToml⟩`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Toml.0.Lake.instToTomlStrPatDescr",
    module = "Lake.CLI.Translate.Toml"
)]
pub fn inst_to_toml_str_pat_descr() -> Obj {
    str_pat_descr_to_toml_pap().into_obj()
}

/// `instToTomlTarget` (`⟨(·.key.toString)⟩`): the compiler's closure is
/// `instToTomlPartialBuildKey`'s.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Toml.0.Lake.instToTomlTarget", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_to_toml_target() -> Obj {
    inst_to_toml_partial_build_key()
}

/// `instToToml?PathPatDescr` (`⟨PathPatDescr.toToml?⟩`).
#[lean_obj::lean_export(
    "_private.Lake.CLI.Translate.Toml.0.Lake.instToToml?PathPatDescr",
    module = "Lake.CLI.Translate.Toml"
)]
pub fn inst_to_toml_q_path_pat_descr() -> Obj {
    path_pat_descr_to_toml_q_pap().into_obj()
}

/// `Lake.instToToml?Pattern` (`⟨Pattern.toToml?⟩`), over the `ToToml? β` instance.
#[lean_obj::lean_export("Lake.instToToml?Pattern", erased = [0, 1], red_arg(x2))]
pub fn inst_to_toml_q_pattern(inst: Obj) -> Obj {
    pattern_to_toml_q_pap(inst).into_obj()
}

/// `Lake.Pattern.toToml? p`, over the leaves' `ToToml? β` instance `inst` (a closure): the
/// description's encoding (an anonymous pattern), none (`default`), `"*"` (`star`) or
/// `{preset = name}` (`str_pattern_to_toml`'s, generic; `PatternDescr.toToml?` with it).
#[lean_obj::lean_export("Lake.Pattern.toToml?", erased = [0, 1], red_arg(x2, x3))]
pub fn pattern_to_toml_q(inst: Obj, p: Obj) -> lean_types::Option<Obj> {
    use lean_types::containers::OptionApi;
    lean_types::Option::from_option(pattern_to_toml(&inst, &p))
}

/// [`pattern_to_toml_q`] as an `Option`.
fn pattern_to_toml(inst: &Obj, p: &Obj) -> Option<Obj> {
    use lean_types::containers::OptionApi;
    let c = p.ctor().expect("a Pattern");
    let n = Name::cast_ref(c.field(1));
    if n.as_obj().unbox() == Some(0) {
        return lean_types::Option::<Obj>::cast_ref(c.field(2))
            .get()
            .and_then(|d| pattern_descr_to_toml(inst, d));
    }
    if *n == lean_name!("default") {
        return None;
    }
    if *n == lean_name!("star") {
        return Some(string(LString::new("*")));
    }
    Some(table(insert(
        empty(),
        name!("preset"),
        name_value(n.clone()),
    )))
}

/// `toToml?` of an array of patterns (`encodeArray?`).
fn pattern_array_to_toml(inst: &Obj, xs: &Obj) -> Option<Obj> {
    let vs: Option<Vec<Obj>> = LArray::<Obj>::cast_ref(xs)
        .iter()
        .map(|p| pattern_to_toml(inst, p))
        .collect();
    vs.map(array)
}

/// `Lake.PatternDescr.toToml? p` over the leaves' instance: `{not = …}`, `{all = […]}`,
/// `{any = […]}`, or the leaf's own encoding.
fn pattern_descr_to_toml(inst: &Obj, p: &Obj) -> Option<Obj> {
    use lean_types::containers::OptionApi;
    let c = p.ctor().expect("a PatternDescr");
    match c.tag() {
        0 => singleton(name!("not"), pattern_to_toml(inst, c.field(0))),
        1 => singleton(name!("all"), pattern_array_to_toml(inst, c.field(0))),
        2 => singleton(name!("any"), pattern_array_to_toml(inst, c.field(0))),
        _ => {
            let leaf =
                lean_obj::closure::Closure::from_obj(inst.clone()).into_apply1(c.field(0).clone());
            lean_types::Option::<Obj>::from_obj(leaf).get().cloned()
        }
    }
}

/// `instToTomlPartialBuildKey`'s `toToml k` (ported, spec 016; exported for its pap): the
/// key's string, `.string .missing k.toString`.
#[lean_obj::lean_export("_private.Lake.CLI.Translate.Toml.0.Lake.instToTomlPartialBuildKey._lam_0")]
pub fn to_toml_partial_build_key(k: Obj) -> Obj {
    let s = crate::build::key::partial_to_string(k);
    Obj::new_ctor(0, [Obj::boxed(0), s.into_obj()], 0).finish()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lake_instsmartinsertbackend_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instSmartInsertBackend___lam__0___boxed" / 3;
        pap fn p_l_lake_insttotomlarrayleanoption_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instToTomlArrayLeanOption___lam__0___boxed" / 1;
        pap fn p_l_lake_insttotomlbackend_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instToTomlBackend___lam__0___boxed" / 1;
        pap fn p_l_lake_insttotomlbuildtype_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instToTomlBuildType___lam__0___boxed" / 1;
        pap fn p_l_lake_insttotomlcacheservicekind_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lake_instToTomlCacheServiceKind___lam__0___boxed" / 1;
        pap fn p_l_lake_insttotomldependency_lam_0_0() -> lean_obj::closure::Closure = "l_Lake_instToTomlDependency___lam__0" / 1;
        pap fn p_l_lake_insttotomlglob_lam_0_0() -> lean_obj::closure::Closure = "l_Lake_instToTomlGlob___lam__0" / 1;
        pap fn p_l_lake_insttotomlleanver_lam_0_0() -> lean_obj::closure::Closure = "l_Lake_instToTomlLeanVer___lam__0" / 1;
        pap fn p_l_lake_toml_encodeleanoptionvalue_0() -> lean_obj::closure::Closure = "l_Lake_Toml_encodeLeanOptionValue" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instSmartInsertBackend", module = "Lake.CLI.Translate.Toml")] pub c_l_lake_instsmartinsertbackend "Lake.instSmartInsertBackend" = { obj(p_l_lake_instsmartinsertbackend_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instToTomlArrayLeanOption", module = "Lake.CLI.Translate.Toml")] pub c_l_lake_insttotomlarrayleanoption "Lake.instToTomlArrayLeanOption" = { obj(p_l_lake_insttotomlarrayleanoption_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instToTomlBackend", module = "Lake.CLI.Translate.Toml")] pub c_l_lake_insttotomlbackend "Lake.instToTomlBackend" = { obj(p_l_lake_insttotomlbackend_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instToTomlBuildType", module = "Lake.CLI.Translate.Toml")] pub c_l_lake_insttotomlbuildtype "Lake.instToTomlBuildType" = { obj(p_l_lake_insttotomlbuildtype_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instToTomlCacheServiceKind", module = "Lake.CLI.Translate.Toml")] pub c_l_lake_insttotomlcacheservicekind "Lake.instToTomlCacheServiceKind" = { obj(p_l_lake_insttotomlcacheservicekind_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instToTomlDependency", module = "Lake.CLI.Translate.Toml")] pub c_l_lake_insttotomldependency "Lake.instToTomlDependency" = { obj(p_l_lake_insttotomldependency_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instToTomlGlob", module = "Lake.CLI.Translate.Toml")] pub c_l_lake_insttotomlglob "Lake.instToTomlGlob" = { obj(p_l_lake_insttotomlglob_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instToTomlLeanOptionValue", module = "Lake.CLI.Translate.Toml")] pub c_l_lake_insttotomlleanoptionvalue "Lake.instToTomlLeanOptionValue" = { obj(p_l_lake_toml_encodeleanoptionvalue_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lake.instToTomlLeanVer", module = "Lake.CLI.Translate.Toml")] pub c_l_lake_insttotomlleanver "Lake.instToTomlLeanVer" = { obj(p_l_lake_insttotomlleanver_lam_0_0()) } }
}
