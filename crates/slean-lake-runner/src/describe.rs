//! The description of a loaded Lake workspace (spec 031 FR14, FR25): what slean-build's native
//! build reads in place of loading a `lakefile.lean` itself (`slean_build::lake::offer`).
//!
//! Lake's own `Package.mkTomlConfig` and `Toml.ppTable` write each package's configuration as the
//! TOML `lake translate-config` writes. Two things that TOML loses or cannot hold travel beside it
//! as data: each library's `defaultFacets` under the configuration's own full names (Lake's
//! encoder writes `Name.eraseHead` of each, so an unqualified facet becomes `[anonymous]`), and
//! the target declarations a `lakefile.toml` cannot express (custom `target`s), with the libraries
//! that need them through `extraDepTargets`.

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::init::prelude::Name;

lean_obj::import! {
    /// `Lake.Package.mkTomlConfig pkg t` (Lake/CLI/Translate/Toml.lean)
    fn package_mk_toml_config(pkg: Obj, t: Obj) -> Obj = "l_Lake_Package_mkTomlConfig";
    /// `Lake.Toml.ppTable t` (Lake/Toml/Encode.lean)
    fn pp_table(t: &Obj) -> LString = "l_Lake_Toml_ppTable";
    /// `Lake.Toml.RBDict.empty`: a `Table` is an `RBDict Name Value` (Lake/Toml/Data/Dict.lean)
    fn rb_dict_empty(cmp: &Obj) -> Obj = "l_Lake_Toml_RBDict_empty"(_, _, cmp);
}

/// The kinds of target declarations a `lakefile.toml` expresses (`Lake.LeanLib.configKind`, ...).
const TOML_KINDS: [&str; 4] = ["lean_lib", "lean_exe", "input_file", "input_dir"];

/// A package as the description states it.
#[derive(Debug, Clone, PartialEq)]
pub struct Package {
    /// The package's directory and configuration file (`Package.dir`, `Package.configFile`).
    pub dir: String,
    pub config_file: String,
    /// Its configuration as `lake translate-config` writes it.
    pub toml: String,
    /// Each `lean_lib`'s name and its `defaultFacets`, as full names.
    pub facets: Vec<(String, Vec<String>)>,
    /// The target declarations its TOML cannot hold.
    pub targets: Vec<Target>,
    /// spec 031 FR54: its scripts' names (`Package.scripts`), for the native test and lint drivers
    /// (`Package.test` runs a script of the driver's name before an executable or a library).
    pub scripts: Vec<String>,
}

/// A target declaration a `lakefile.toml` cannot express.
#[derive(Debug, Clone, PartialEq)]
pub struct Target {
    pub name: String,
    /// Its configuration kind (`""` for a custom `target`).
    pub kind: String,
    /// Its package's name.
    pub pkg: String,
    /// The package's libraries that name it in their `extraDepTargets`, all of them when the
    /// package's own `extraDepTargets` names it.
    pub libs: Vec<String>,
}

/// The description's JSON text: the root's directory, the packages (in the workspace's order),
/// `setup-file`'s header (`null` without one), and whether the load that made it logged nothing
/// (`quiet`: only such a description may be recorded, spec 031 FR26, since a recorded one is
/// planned from without the load, which prints nothing then).
pub fn to_json(
    root: &str,
    packages: &[Package],
    header: Option<serde_json::Value>,
    quiet: bool,
) -> String {
    use serde_json::{Value, json};
    let packages: Vec<Value> = packages
        .iter()
        .map(|p| {
            let facets: serde_json::Map<String, Value> = p
                .facets
                .iter()
                .map(|(lib, fs)| (lib.clone(), json!(fs)))
                .collect();
            let targets: Vec<Value> = p
                .targets
                .iter()
                .map(|t| json!({"name": t.name, "kind": t.kind, "pkg": t.pkg, "libs": t.libs}))
                .collect();
            json!({
                "dir": p.dir,
                "configFile": p.config_file,
                "toml": p.toml,
                "facets": facets,
                "targets": targets,
                "scripts": p.scripts,
            })
        })
        .collect();
    json!({
        "root": root,
        "packages": packages,
        "header": header.unwrap_or(Value::Null),
        "quiet": quiet,
    })
    .to_string()
}

/// Field `i` of a structure object.
fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a constructor object").field(i)
}

/// A `Name` as `Name.toString` writes it (escaped).
fn name_string(n: &Obj) -> String {
    let n = Name::cast_ref(n).clone();
    lean_calls::init::data::to_string::name::to_string(n, true)
        .as_str()
        .to_string()
}

/// The keys of a `NameMap` (a `Std.TreeMap`: `Impl.inner size k v l r`, `Impl.leaf` a scalar), in
/// order.
fn name_map_keys(m: &Obj) -> Vec<String> {
    fn walk(n: &Obj, out: &mut Vec<String>) {
        if let Some(c) = n.ctor() {
            walk(c.field(3), out);
            out.push(name_string(c.field(1)));
            walk(c.field(4), out);
        }
    }
    let mut out = Vec::new();
    walk(m, &mut out);
    out
}

/// The names in an `Array Name`.
fn names(a: &Obj) -> Vec<String> {
    LArray::<Obj>::cast_ref(a).iter().map(name_string).collect()
}

/// The description of the loaded workspace `ws` (a `Lake.Workspace`) and `setup-file`'s header
/// (a `Lean.ModuleHeader`), `quiet` when its load logged nothing. Every target declaration a
/// `lakefile.toml` cannot express (a custom `target`, an `extern_lib`) is described as data
/// (`targets`), for slean-build's planner to decide what Lake builds (spec 031 FR25).
///
/// Layouts (Lean v4.36's Lake): a `Workspace` holds its packages at field 4; a `Package` its
/// directory (4), `PackageConfig` (6, whose `extraDepTargets` is field 2), configuration file (7)
/// and `targetDecls` (15); a `ConfigDecl` its package (0), name (1), kind (2) and configuration
/// (3); a `LeanLibConfig` its `extraDepTargets` (6) and `defaultFacets` (7).
pub fn description(ws: &Obj, header: Option<Obj>, quiet: bool) -> String {
    let packages = LArray::<Obj>::cast_ref(field(ws, 4));
    let decls_of = |pkg: &Obj| -> Vec<(String, String, String, Obj)> {
        LArray::<Obj>::cast_ref(field(pkg, 15))
            .iter()
            .map(|d| {
                (
                    name_string(field(d, 0)),
                    name_string(field(d, 1)),
                    kind_string(field(d, 2)),
                    field(d, 3).clone(),
                )
            })
            .collect()
    };
    let decls: Vec<_> = packages.iter().map(decls_of).collect();
    let mut out = Vec::new();
    for (pkg, decls) in packages.iter().zip(&decls) {
        let libs: Vec<(String, Vec<String>, Vec<String>)> = decls
            .iter()
            .filter(|(_, _, kind, _)| kind == "lean_lib")
            .map(|(_, name, _, cfg)| (name.clone(), names(field(cfg, 6)), names(field(cfg, 7))))
            .collect();
        let pkg_extra = names(field(field(pkg, 6), 2));
        let targets = decls
            .iter()
            .filter(|(_, _, kind, _)| !TOML_KINDS.contains(&kind.as_str()))
            .map(|(p, name, kind, _)| Target {
                name: name.clone(),
                kind: kind.clone(),
                pkg: p.clone(),
                libs: libs
                    .iter()
                    .filter(|(_, extra, _)| pkg_extra.contains(name) || extra.contains(name))
                    .map(|(lib, _, _)| lib.clone())
                    .collect(),
            })
            .collect();
        let table = package_mk_toml_config(pkg.clone(), rb_dict_empty(&Obj::boxed(0)));
        out.push(Package {
            dir: LString::cast_ref(field(pkg, 4)).as_str().to_string(),
            config_file: LString::cast_ref(field(pkg, 7)).as_str().to_string(),
            toml: pp_table(&table).as_str().to_string(),
            facets: libs
                .into_iter()
                .map(|(lib, _, facets)| (lib, facets))
                .collect(),
            targets,
            scripts: name_map_keys(field(pkg, 18)),
        });
    }
    // A workspace's first package is its root.
    let root = out.first().map(|p| p.dir.clone()).unwrap_or_default();
    let header = header.map(|h| {
        let json = slean_env::derived::lean_inst_to_json_module_header_to_json(
            lean_types::lean::setup::ModuleHeader::from_obj(h),
        );
        let text = slean_data::data::json::compress(json);
        serde_json::from_str(text.as_str()).expect("Lean's JSON is JSON")
    });
    to_json(&root, &out, header, quiet)
}

/// A configuration kind as the description names it: `""` for the anonymous kind (a custom
/// `target`).
fn kind_string(k: &Obj) -> String {
    let s = name_string(k);
    if s == "[anonymous]" { String::new() } else { s }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 031 FR25: a description carries each library's `defaultFacets` under their full names
    /// and each custom target with the libraries that need it, beside the TOML.
    #[test]
    fn descriptions_carry_full_facet_names_and_targets() {
        let pkg = Package {
            dir: "/w".into(),
            config_file: "/w/lakefile.lean".into(),
            toml: "name = \"w\"\n".into(),
            facets: vec![("W".into(), vec!["shared".into(), "lean_lib.static".into()])],
            targets: vec![Target {
                name: "ffi".into(),
                kind: String::new(),
                pkg: "w".into(),
                libs: vec!["W".into()],
            }],
            scripts: vec!["fmt".into()],
        };
        let v: serde_json::Value =
            serde_json::from_str(&to_json("/w", &[pkg], None, true)).unwrap();
        assert_eq!(v["root"], "/w");
        assert_eq!(v["header"], serde_json::Value::Null);
        assert_eq!(v["quiet"], true);
        assert_eq!(v["packages"][0]["scripts"], serde_json::json!(["fmt"]));
        let p = &v["packages"][0];
        assert_eq!(p["dir"], "/w");
        assert_eq!(p["configFile"], "/w/lakefile.lean");
        assert_eq!(p["toml"], "name = \"w\"\n");
        assert_eq!(
            p["facets"]["W"],
            serde_json::json!(["shared", "lean_lib.static"])
        );
        assert_eq!(
            p["targets"][0],
            serde_json::json!({"name": "ffi", "kind": "", "pkg": "w", "libs": ["W"]})
        );
    }
}

/// spec 031 FR34: a loaded package's configuration as the TOML `translate-config` writes
/// (`Package.mkTomlConfig`, `Toml.ppTable`).
pub fn package_toml(pkg: &Obj) -> String {
    let table = package_mk_toml_config(pkg.clone(), rb_dict_empty(&Obj::boxed(0)));
    pp_table(&table).as_str().to_string()
}
