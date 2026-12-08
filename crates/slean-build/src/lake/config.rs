//! Lake package configuration: `lakefile.toml` decoding (`lake/Lake/Load/Toml.lean` and the
//! configuration structures in `lake/Lake/Config/`), and `lakefile.lean` through the reference
//! `lake translate-config`, cached by the hash of the lakefile.

use super::hash::{Hash, ID_BEGIN_ESCAPE, ID_END_ESCAPE, Name, NamePart, is_id_first, is_id_rest};
use std::path::{Path, PathBuf};
use toml::Value;

/// `Lean.LeanOptionValue`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionValue {
    Str(String),
    Bool(bool),
    Nat(u64),
}

impl OptionValue {
    /// `LeanOptionValue.asCliFlagValue`.
    pub fn as_cli_flag_value(&self) -> String {
        match self {
            OptionValue::Str(s) => format!("\"{s}\""),
            OptionValue::Bool(b) => b.to_string(),
            OptionValue::Nat(n) => n.to_string(),
        }
    }

    pub fn to_json(&self) -> serde_json::Value {
        match self {
            OptionValue::Str(s) => serde_json::Value::String(s.clone()),
            OptionValue::Bool(b) => serde_json::Value::Bool(*b),
            OptionValue::Nat(n) => serde_json::Value::from(*n),
        }
    }
}

/// `Lean.LeanOptions`: a `NameMap`, so iteration follows `Name.quickCmp`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LeanOptions(pub Vec<(Name, OptionValue)>);

impl LeanOptions {
    /// Inserts or replaces, keeping the `Name.quickCmp` order of a `NameMap`.
    pub fn insert(&mut self, name: Name, value: OptionValue) {
        match self.0.binary_search_by(|(n, _)| n.quick_cmp(&name)) {
            Ok(i) => self.0[i].1 = value,
            Err(i) => self.0.insert(i, (name, value)),
        }
    }

    /// `LeanOptions.append`: options from `other` override.
    pub fn append(&self, other: &LeanOptions) -> LeanOptions {
        let mut r = self.clone();
        for (n, v) in &other.0 {
            r.insert(n.clone(), v.clone());
        }
        r
    }

    pub fn get(&self, name: &Name) -> Option<&OptionValue> {
        self.0.iter().find(|(n, _)| n == name).map(|(_, v)| v)
    }
}

/// `Lake.Glob`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Glob {
    One(Name),
    Submodules(Name),
    AndSubmodules(Name),
}

impl Glob {
    /// `Glob.matches`.
    pub fn matches(&self, m: &Name) -> bool {
        match self {
            Glob::One(n) => n == m,
            Glob::Submodules(n) => n.is_prefix_of(m) && n != m,
            Glob::AndSubmodules(n) => n.is_prefix_of(m),
        }
    }

    /// `Glob.ofString?`.
    pub fn parse(s: &str) -> Option<Glob> {
        let (rest, n) = take_name(s);
        if n.is_anonymous() {
            return None;
        }
        match rest {
            "" => Some(Glob::One(n)),
            ".+" => Some(Glob::Submodules(n)),
            ".*" => Some(Glob::AndSubmodules(n)),
            _ if rest.starts_with(".+") || rest.starts_with(".*") => {
                // Lake only looks at the character after the dot.
                if rest.as_bytes()[1] == b'+' {
                    Some(Glob::Submodules(n))
                } else {
                    Some(Glob::AndSubmodules(n))
                }
            }
            _ => None,
        }
    }
}

/// Lake's `takeName` (used by `Glob.ofString?`): the longest name prefix of `s`.
fn take_name(s: &str) -> (&str, Name) {
    fn part(s: &str) -> Option<(&str, NamePart)> {
        let c = s.chars().next()?;
        if c == ID_BEGIN_ESCAPE {
            let body = &s[c.len_utf8()..];
            let end = body.find(ID_END_ESCAPE)?;
            Some((
                &body[end + ID_END_ESCAPE.len_utf8()..],
                NamePart::Str(body[..end].to_string()),
            ))
        } else if is_id_first(c) {
            let end = s
                .char_indices()
                .skip(1)
                .find(|(_, c)| !is_id_rest(*c))
                .map(|(i, _)| i)
                .unwrap_or(s.len());
            Some((&s[end..], NamePart::Str(s[..end].to_string())))
        } else if c.is_ascii_digit() {
            let end = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
            Some((&s[end..], NamePart::Num(s[..end].parse().ok()?)))
        } else {
            None
        }
    }
    let Some((mut rest, first)) = part(s) else {
        return (s, Name::anonymous());
    };
    let mut parts = vec![first];
    while let Some(after_dot) = rest.strip_prefix('.') {
        match part(after_dot) {
            Some((r, p)) => {
                parts.push(p);
                rest = r;
            }
            None => break,
        }
    }
    (rest, Name(parts))
}

/// `String.toName`: a name literal without the backtick, or anonymous if it does not parse.
pub fn string_to_name(s: &str) -> Name {
    let (rest, n) = take_name(s);
    if rest.is_empty() {
        n
    } else {
        Name::anonymous()
    }
}

/// Lake's `stringToLegalOrSimpleName`.
pub fn legal_or_simple_name(s: &str) -> Name {
    let n = string_to_name(s);
    if n.is_anonymous() {
        Name(vec![NamePart::Str(s.to_string())])
    } else {
        n
    }
}

/// `Lake.BuildType`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum BuildType {
    Debug,
    RelWithDebInfo,
    MinSizeRel,
    #[default]
    Release,
}

impl BuildType {
    /// `BuildType.leanOptions`.
    pub fn lean_options(self) -> LeanOptions {
        let mut o = LeanOptions::default();
        if self == BuildType::Debug {
            o.insert(
                Name::from_dotted("debugAssertions"),
                OptionValue::Bool(true),
            );
        }
        o
    }
}

/// The fields of `Lake.LeanConfig` that affect module builds.
#[derive(Clone, Debug, Default)]
pub struct LeanConfig {
    pub build_type: BuildType,
    pub lean_options: LeanOptions,
    pub more_server_options: LeanOptions,
    pub more_lean_args: Vec<String>,
    pub weak_lean_args: Vec<String>,
    pub platform_independent: Option<bool>,
    pub precompile_imports: bool,
    pub requires_module_system: bool,
    pub allow_non_modules: bool,
    /// Non-empty `dynlibs`/`plugins`/`moreLinkLibs` are not supported yet; recorded so that
    /// slean can refuse instead of computing a wrong trace.
    pub unsupported: Vec<String>,
}

/// A `[[lean_lib]]` (`Lake.LeanLibConfig`).
#[derive(Clone, Debug)]
pub struct LeanLibConfig {
    pub name: Name,
    pub src_dir: PathBuf,
    pub roots: Vec<Name>,
    pub globs: Vec<Glob>,
    pub lean: LeanConfig,
    pub extra_dep_targets: Vec<Name>,
    pub needs: Vec<String>,
    pub precompile_modules: bool,
    pub allow_import_all: bool,
}

impl LeanLibConfig {
    /// `LeanLibConfig.isBuildableModule`.
    pub fn is_buildable_module(&self, m: &Name) -> bool {
        self.globs.iter().any(|g| g.matches(m))
            || self
                .roots
                .iter()
                .any(|r| r.is_prefix_of(m) && self.globs.iter().any(|g| g.matches(r)))
    }
}

/// A `[[require]]` (`Lake.Dependency`).
#[derive(Clone, Debug)]
pub struct Dependency {
    pub name: Name,
    pub scope: String,
    pub rev: Option<String>,
    pub src: Option<DependencySrc>,
    pub opts: Vec<(String, String)>,
}

#[derive(Clone, Debug)]
pub enum DependencySrc {
    Path(PathBuf),
    Git {
        url: String,
        sub_dir: Option<String>,
    },
}

/// A package configuration (`Lake.PackageConfig` plus the target declarations).
#[derive(Clone, Debug)]
pub struct PackageConfig {
    pub orig_name: Name,
    pub version: String,
    pub src_dir: PathBuf,
    pub build_dir: PathBuf,
    pub lean_lib_dir: PathBuf,
    pub ir_dir: PathBuf,
    pub lean: LeanConfig,
    pub extra_dep_targets: Vec<Name>,
    pub precompile_modules: bool,
    pub allow_import_all: bool,
    pub bootstrap: bool,
    pub enable_artifact_cache: Option<bool>,
    pub default_targets: Vec<Name>,
    pub requires: Vec<Dependency>,
    pub lean_libs: Vec<LeanLibConfig>,
    pub lean_exes: Vec<Name>,
    /// Declared input files and directories (`input_file`, `input_dir`).
    pub inputs: Vec<Name>,
}

#[derive(Debug)]
pub struct ConfigError(pub String);

impl std::fmt::Display for ConfigError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

fn get_str(t: &toml::Table, k: &str) -> Option<String> {
    t.get(k).and_then(Value::as_str).map(str::to_string)
}

fn get_bool(t: &toml::Table, k: &str) -> Option<bool> {
    t.get(k).and_then(Value::as_bool)
}

fn get_strings(t: &toml::Table, k: &str) -> Vec<String> {
    match t.get(k) {
        Some(Value::Array(a)) => a
            .iter()
            .filter_map(|v| v.as_str().map(str::to_string))
            .collect(),
        Some(Value::String(s)) => vec![s.clone()],
        _ => Vec::new(),
    }
}

fn get_names(t: &toml::Table, k: &str) -> Vec<Name> {
    get_strings(t, k)
        .iter()
        .map(|s| string_to_name(s))
        .collect()
}

fn option_value(v: &Value) -> Option<OptionValue> {
    match v {
        Value::String(s) => Some(OptionValue::Str(s.clone())),
        Value::Boolean(b) => Some(OptionValue::Bool(*b)),
        Value::Integer(i) if *i >= 0 => Some(OptionValue::Nat(*i as u64)),
        _ => None,
    }
}

/// `decodeLeanOptions`: a table (nested tables flatten into dotted names) or an array of
/// `[name, value]` pairs or `{name, value}` tables.
fn decode_lean_options(v: &Value) -> LeanOptions {
    fn aux(v: &Value, k: &Name, out: &mut LeanOptions) {
        match v {
            Value::Table(t) => {
                for (k2, v2) in t {
                    aux(v2, &k.append(&string_to_name(k2)), out);
                }
            }
            v => {
                if let Some(ov) = option_value(v) {
                    out.insert(k.clone(), ov);
                }
            }
        }
    }
    let mut out = LeanOptions::default();
    match v {
        Value::Table(t) => {
            for (k, v) in t {
                aux(v, &string_to_name(k), &mut out);
            }
        }
        Value::Array(a) => {
            for e in a {
                let (n, val) = match e {
                    Value::Array(p) if p.len() == 2 => {
                        (p[0].as_str().map(string_to_name), option_value(&p[1]))
                    }
                    Value::Table(t) => (
                        t.get("name").and_then(Value::as_str).map(string_to_name),
                        t.get("value").and_then(option_value),
                    ),
                    _ => (None, None),
                };
                if let (Some(n), Some(val)) = (n, val) {
                    out.insert(n, val);
                }
            }
        }
        _ => {}
    }
    out
}

fn decode_lean_config(t: &toml::Table) -> LeanConfig {
    let build_type = match get_str(t, "buildType").as_deref() {
        Some("debug") => BuildType::Debug,
        Some("relWithDebInfo") => BuildType::RelWithDebInfo,
        Some("minSizeRel") => BuildType::MinSizeRel,
        _ => BuildType::Release,
    };
    let mut unsupported = Vec::new();
    for k in ["dynlibs", "plugins", "moreLinkLibs", "moreLinkObjs"] {
        if matches!(t.get(k), Some(Value::Array(a)) if !a.is_empty()) {
            unsupported.push(k.to_string());
        }
    }
    LeanConfig {
        build_type,
        lean_options: t
            .get("leanOptions")
            .map(decode_lean_options)
            .unwrap_or_default(),
        more_server_options: t
            .get("moreServerOptions")
            .map(decode_lean_options)
            .unwrap_or_default(),
        more_lean_args: get_strings(t, "moreLeanArgs"),
        weak_lean_args: get_strings(t, "weakLeanArgs"),
        platform_independent: get_bool(t, "platformIndependent"),
        precompile_imports: get_bool(t, "precompileImports").unwrap_or(false),
        requires_module_system: get_bool(t, "requiresModuleSystem").unwrap_or(false),
        allow_non_modules: get_bool(t, "allowNonModules").unwrap_or(false),
        unsupported,
    }
}

fn decode_lean_lib(t: &toml::Table) -> Option<LeanLibConfig> {
    let name = legal_or_simple_name(t.get("name")?.as_str()?);
    let roots = if t.contains_key("roots") {
        get_names(t, "roots")
    } else {
        vec![name.clone()]
    };
    let globs = if t.contains_key("globs") {
        get_strings(t, "globs")
            .iter()
            .filter_map(|s| Glob::parse(s))
            .collect()
    } else {
        roots.iter().cloned().map(Glob::One).collect()
    };
    Some(LeanLibConfig {
        src_dir: get_str(t, "srcDir")
            .map(PathBuf::from)
            .unwrap_or_else(|| ".".into()),
        roots,
        globs,
        lean: decode_lean_config(t),
        extra_dep_targets: get_names(t, "extraDepTargets"),
        needs: get_strings(t, "needs"),
        precompile_modules: get_bool(t, "precompileModules").unwrap_or(false),
        allow_import_all: get_bool(t, "allowImportAll").unwrap_or(false),
        name,
    })
}

fn decode_dependency(t: &toml::Table) -> Option<Dependency> {
    let name = legal_or_simple_name(t.get("name")?.as_str()?);
    let rev = get_str(t, "rev");
    let src = if let Some(dir) = get_str(t, "path") {
        Some(DependencySrc::Path(dir.into()))
    } else if let Some(g) = t.get("git") {
        match g {
            Value::String(url) => Some(DependencySrc::Git {
                url: url.clone(),
                sub_dir: get_str(t, "subDir"),
            }),
            Value::Table(g) => Some(DependencySrc::Git {
                url: get_str(g, "url")?,
                sub_dir: get_str(g, "subDir"),
            }),
            _ => None,
        }
    } else if let Some(Value::Table(s)) = t.get("source") {
        match get_str(s, "type").as_deref() {
            Some("path") => Some(DependencySrc::Path(get_str(s, "dir")?.into())),
            Some("git") => Some(DependencySrc::Git {
                url: get_str(s, "url")?,
                sub_dir: get_str(s, "subDir"),
            }),
            _ => None,
        }
    } else {
        None
    };
    let opts = match t.get("options") {
        Some(Value::Table(o)) => o
            .iter()
            .filter_map(|(k, v)| Some((k.clone(), v.as_str()?.to_string())))
            .collect(),
        _ => Vec::new(),
    };
    Some(Dependency {
        name,
        scope: get_str(t, "scope").unwrap_or_default(),
        rev,
        src,
        opts,
    })
}

fn tables<'a>(t: &'a toml::Table, k: &str) -> impl Iterator<Item = &'a toml::Table> {
    t.get(k)
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_table)
}

/// Decodes a `lakefile.toml`.
pub fn parse_toml_config(text: &str) -> Result<PackageConfig, ConfigError> {
    let t: toml::Table = text
        .parse()
        .map_err(|e: toml::de::Error| ConfigError(e.to_string()))?;
    let orig_name = legal_or_simple_name(
        t.get("name")
            .and_then(Value::as_str)
            .ok_or_else(|| ConfigError("missing required field 'name'".into()))?,
    );
    let mut inputs = Vec::new();
    for kw in ["input_file", "input_dir"] {
        inputs.extend(
            tables(&t, kw).filter_map(|t| Some(legal_or_simple_name(t.get("name")?.as_str()?))),
        );
    }
    Ok(PackageConfig {
        orig_name,
        version: get_str(&t, "version").unwrap_or_default(),
        src_dir: get_str(&t, "srcDir")
            .map(PathBuf::from)
            .unwrap_or_else(|| ".".into()),
        build_dir: get_str(&t, "buildDir")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from(".lake").join("build")),
        lean_lib_dir: get_str(&t, "leanLibDir")
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("lib").join("lean")),
        ir_dir: get_str(&t, "irDir")
            .map(PathBuf::from)
            .unwrap_or_else(|| "ir".into()),
        lean: decode_lean_config(&t),
        extra_dep_targets: get_names(&t, "extraDepTargets"),
        precompile_modules: get_bool(&t, "precompileModules").unwrap_or(false),
        allow_import_all: get_bool(&t, "allowImportAll").unwrap_or(false),
        bootstrap: get_bool(&t, "bootstrap").unwrap_or(false),
        enable_artifact_cache: get_bool(&t, "enableArtifactCache"),
        default_targets: get_strings(&t, "defaultTargets")
            .iter()
            .map(|s| legal_or_simple_name(s))
            .collect(),
        requires: tables(&t, "require")
            .filter_map(decode_dependency)
            .collect(),
        lean_libs: tables(&t, "lean_lib").filter_map(decode_lean_lib).collect(),
        lean_exes: tables(&t, "lean_exe")
            .filter_map(|t| Some(legal_or_simple_name(t.get("name")?.as_str()?)))
            .collect(),
        inputs,
    })
}

/// Which configuration file a package uses: `lakefile.lean` wins over `lakefile.toml`, as in
/// Lake's `resolvePath` for the default `lakefile` stem.
pub fn find_config_file(dir: &Path, config_file: Option<&Path>) -> Option<PathBuf> {
    if let Some(f) = config_file {
        let p = dir.join(f);
        if p.extension().is_some() {
            return p.exists().then_some(p);
        }
        for ext in ["lean", "toml"] {
            let q = p.with_extension(ext);
            if q.exists() {
                return Some(q);
            }
        }
        return None;
    }
    for name in ["lakefile.lean", "lakefile.toml"] {
        let p = dir.join(name);
        if p.exists() {
            return Some(p);
        }
    }
    None
}

/// Loads a package configuration. A `lakefile.lean` is translated to TOML by the reference
/// `lake translate-config`, once per lakefile content: the translation is cached next to Lake's
/// own `.lake/lakefile.olean`, keyed by the lakefile's hash.
pub fn load_config(config_file: &Path, lake: &Path) -> Result<PackageConfig, ConfigError> {
    let text = std::fs::read_to_string(config_file)
        .map_err(|e| ConfigError(format!("{}: {e}", config_file.display())))?;
    if config_file.extension().and_then(|e| e.to_str()) == Some("toml") {
        return parse_toml_config(&text);
    }
    let dir = config_file.parent().unwrap_or(Path::new("."));
    let hash = Hash::of_text(&text).hex();
    let cache = dir
        .join(".lake")
        .join("slean")
        .join(format!("lakefile-{hash}.toml"));
    if let Ok(cached) = std::fs::read_to_string(&cache) {
        return parse_toml_config(&cached);
    }
    std::fs::create_dir_all(cache.parent().unwrap())
        .map_err(|e| ConfigError(format!("{}: {e}", cache.display())))?;
    let tmp = cache.with_extension(format!("tmp.{}", std::process::id()));
    let _ = std::fs::remove_file(&tmp);
    let out = std::process::Command::new(lake)
        .arg("translate-config")
        .arg("toml")
        .arg(&tmp)
        .current_dir(dir)
        .output()
        .map_err(|e| ConfigError(format!("running {}: {e}", lake.display())))?;
    if !out.status.success() {
        return Err(ConfigError(format!(
            "{}: lake translate-config failed:\n{}{}",
            config_file.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )));
    }
    let translated = std::fs::read_to_string(&tmp)
        .map_err(|e| ConfigError(format!("{}: {e}", tmp.display())))?;
    std::fs::rename(&tmp, &cache).map_err(|e| ConfigError(format!("{}: {e}", cache.display())))?;
    parse_toml_config(&translated)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn globs_and_names() {
        assert_eq!(
            Glob::parse("Cache.+"),
            Some(Glob::Submodules(Name::from_dotted("Cache")))
        );
        assert_eq!(
            Glob::parse("A.B.*"),
            Some(Glob::AndSubmodules(Name::from_dotted("A.B")))
        );
        assert_eq!(
            Glob::parse("Mathlib"),
            Some(Glob::One(Name::from_dotted("Mathlib")))
        );
        assert_eq!(Glob::parse("A.-"), None);
        assert_eq!(
            legal_or_simple_name("lean4-cli"),
            Name(vec![NamePart::Str("lean4-cli".into())])
        );
        assert_eq!(
            string_to_name("a.«b.c».1"),
            Name(vec![
                NamePart::Str("a".into()),
                NamePart::Str("b.c".into()),
                NamePart::Num(1)
            ])
        );
    }

    #[test]
    fn decode_mathlib_style() {
        let cfg = parse_toml_config(
            r#"
name = "mathlib"
platformIndependent = true
defaultTargets = ["Mathlib"]

[[require]]
name = "batteries"
scope = "leanprover-community"
rev = "main"

[[lean_lib]]
name = "Mathlib"
leanOptions = {pp.unicode.fun = true, autoImplicit = false, maxSynthPendingDepth = 3}

[[lean_lib]]
name = "Cache"
globs = ["Cache.+"]
"#,
        )
        .unwrap();
        assert_eq!(cfg.lean.platform_independent, Some(true));
        assert_eq!(cfg.requires[0].name, Name::from_dotted("batteries"));
        let lib = &cfg.lean_libs[0];
        assert_eq!(
            lib.lean
                .lean_options
                .get(&Name::from_dotted("pp.unicode.fun")),
            Some(&OptionValue::Bool(true))
        );
        assert_eq!(
            lib.lean
                .lean_options
                .get(&Name::from_dotted("maxSynthPendingDepth")),
            Some(&OptionValue::Nat(3))
        );
        assert!(lib.is_buildable_module(&Name::from_dotted("Mathlib.Logic.Basic")));
        assert!(!cfg.lean_libs[1].is_buildable_module(&Name::from_dotted("Cache")));
        assert!(cfg.lean_libs[1].is_buildable_module(&Name::from_dotted("Cache.IO")));
    }
}
