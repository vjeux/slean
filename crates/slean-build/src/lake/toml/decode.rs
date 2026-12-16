//! Lake's decoding of `lakefile.toml` (`src/lake/Lake/Toml/Decode.lean` and
//! `src/lake/Lake/Load/Toml.lean`) in Rust: from the TOML table to slean-build's package
//! configuration, with Lake's errors, in Lake's order, at Lake's positions. Errors are byte
//! positions (the start of the value they are about, or 0 where Lake has no syntax) and messages;
//! [`load_toml_config`] formats them as Lake prints them.

use super::elab::{Table, Value};
use crate::lake::config::{
    BuildType, Dependency, DependencySrc, Glob, LeanConfig, LeanExeConfig, LeanLibConfig,
    LeanOptions, OptionValue, PackageConfig, StrPat, legal_or_simple_name,
};
use crate::lake::hash::{Name, NamePart};
use std::path::PathBuf;

/// `EDecodeM`: `Err(())` after logging errors.
type E<T> = Result<T, ()>;

/// The decode state: the errors logged so far (`DecodeM`'s `Array DecodeError`).
#[derive(Default)]
struct D {
    errs: Vec<(usize, String)>,
}

/// `ppSimpleKey`/`ppKey`.
fn pp_key(k: &str) -> String {
    if k.chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    {
        k.to_string()
    } else {
        pp_string(k)
    }
}

/// `Lake.Toml.ppString`.
fn pp_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '\x08' => out.push_str("\\b"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\x0c' => out.push_str("\\f"),
            '\r' => out.push_str("\\r"),
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\u{:04X}", c as u32))
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn is_letter_like(c: char) -> bool {
    let v = c as u32;
    (0x3b1..=0x3c9).contains(&v) && v != 0x3bb
        || (0x391..=0x3a9).contains(&v) && v != 0x3a0 && v != 0x3a3
        || (0x3ca..=0x3fb).contains(&v)
        || (0x1f00..=0x1ffe).contains(&v)
        || (0x2100..=0x214f).contains(&v)
        || (0x1d49c..=0x1d59f).contains(&v)
}

fn is_sub_script_alnum(c: char) -> bool {
    let v = c as u32;
    (0x2080..=0x2089).contains(&v)
        || (0x2090..=0x209c).contains(&v)
        || (0x1d62..=0x1d6a).contains(&v)
        || v == 0x2c7c
}

fn is_id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || is_letter_like(c)
}

fn is_id_rest(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(c, '_' | '\'' | '!' | '?')
        || is_letter_like(c)
        || is_sub_script_alnum(c)
}

/// `takeNamePart` (`src/lake/Lake/Load/Toml.lean`): one component and the rest. An escaped
/// component leaves its closing `»` in the rest, as Lake's does.
fn take_name_part(s: &str) -> Option<(NamePart, &str)> {
    let c = s.chars().next()?;
    if c == '«' {
        let body = &s['«'.len_utf8()..];
        let end = body.find('»')?;
        Some((NamePart::Str(body[..end].to_string()), &body[end..]))
    } else if is_id_first(c) {
        let n = s[c.len_utf8()..]
            .find(|d: char| !is_id_rest(d))
            .map_or(s.len(), |i| i + c.len_utf8());
        Some((NamePart::Str(s[..n].to_string()), &s[n..]))
    } else if c.is_ascii_digit() {
        let n = s.find(|d: char| !d.is_ascii_digit()).unwrap_or(s.len());
        Some((NamePart::Num(s[..n].parse().ok()?), &s[n..]))
    } else {
        None
    }
}

/// `takeName`: the longest name at the start of `s` and the rest (a `.` not followed by a
/// component stays in the rest).
fn take_name(s: &str) -> (Option<Name>, &str) {
    let Some((p, mut rest)) = take_name_part(s) else {
        return (None, s);
    };
    let mut parts = vec![p];
    while let Some(after) = rest.strip_prefix('.') {
        match take_name_part(after) {
            Some((p, r)) => {
                parts.push(p);
                rest = r;
            }
            None => break,
        }
    }
    (Some(Name(parts)), rest)
}

/// Lean's `String.toName` (`splitNameLitAux`): `None` for the anonymous name.
pub fn to_name(s: &str) -> Option<Name> {
    let mut parts = Vec::new();
    let mut rest = s;
    loop {
        let c = rest.chars().next()?;
        let len = if c == '«' {
            let end = rest.find('»')?;
            let comp = &rest['«'.len_utf8()..end];
            parts.push(NamePart::Str(comp.to_string()));
            end + '»'.len_utf8()
        } else if is_id_first(c) {
            let n = rest.find(|d: char| !is_id_rest(d)).unwrap_or(rest.len());
            parts.push(NamePart::Str(rest[..n].to_string()));
            n
        } else if c.is_ascii_digit() {
            let n = rest
                .find(|d: char| !d.is_ascii_digit())
                .unwrap_or(rest.len());
            parts.push(NamePart::Num(rest[..n].parse().ok()?));
            n
        } else {
            return None;
        };
        rest = &rest[len..];
        if rest.is_empty() {
            return Some(Name(parts));
        }
        rest = rest.strip_prefix('.')?;
        if rest.is_empty() {
            return None;
        }
    }
}

impl D {
    fn err<T>(&mut self, pos: usize, msg: impl Into<String>) -> E<T> {
        self.errs.push((pos, msg.into()));
        Err(())
    }

    fn string(&mut self, v: &Value) -> E<String> {
        match v {
            Value::String(_, s) => Ok(s.clone()),
            x => self.err(x.range().start, "expected string"),
        }
    }

    fn name(&mut self, v: &Value) -> E<Name> {
        let s = self.string(v)?;
        match to_name(&s) {
            Some(n) => Ok(n),
            None => self.err(v.range().start, "expected name"),
        }
    }

    fn bool(&mut self, v: &Value) -> E<bool> {
        match v {
            Value::Boolean(_, b) => Ok(*b),
            x => self.err(x.range().start, "expected boolean"),
        }
    }

    fn values<'v>(&mut self, v: &'v Value) -> E<&'v [Value]> {
        match v {
            Value::Array(_, vs) => Ok(vs),
            x => self.err(x.range().start, "expected array"),
        }
    }

    fn table<'v>(&mut self, v: &'v Value) -> E<&'v Table> {
        match v {
            Value::Table(_, t) => Ok(t),
            x => self.err(x.range().start, "expected table"),
        }
    }

    /// `decodeArray`: every element decoded (all errors logged), an error if any failed.
    fn each<T>(&mut self, vs: &[Value], mut f: impl FnMut(&mut Self, &Value) -> E<T>) -> E<Vec<T>> {
        let mut out = Vec::new();
        let mut ok = true;
        for v in vs {
            match f(self, v) {
                Ok(x) => out.push(x),
                Err(()) => ok = false,
            }
        }
        if ok { Ok(out) } else { Err(()) }
    }

    fn array<T>(&mut self, v: &Value, f: impl FnMut(&mut Self, &Value) -> E<T>) -> E<Vec<T>> {
        let vs = self.values(v)?;
        self.each(vs, f)
    }

    /// `decodeArrayOrSingleton`.
    fn array_or_singleton<T>(
        &mut self,
        v: &Value,
        mut f: impl FnMut(&mut Self, &Value) -> E<T>,
    ) -> E<Vec<T>> {
        match v {
            Value::Array(_, vs) => self.each(vs, f),
            v => Ok(vec![f(self, v)?]),
        }
    }

    /// `decodeKeyval`: the errors `f` logs get the prefix "key k: ".
    fn keyval<T>(&mut self, k: &str, f: impl FnOnce(&mut Self) -> E<T>) -> E<T> {
        let ini = self.errs.len();
        let r = f(self);
        for e in &mut self.errs[ini..] {
            e.1 = format!("key {}: {}", pp_key(k), e.1);
        }
        r
    }

    /// `Table.decode`: required, prefixed.
    fn req<T>(
        &mut self,
        t: &Table,
        k: &str,
        at: usize,
        f: impl FnOnce(&mut Self, &Value) -> E<T>,
    ) -> E<T> {
        match t.get(k) {
            None => self.err(at, format!("missing required key: {}", pp_key(k))),
            Some(v) => self.keyval(k, |d| f(d, v)),
        }
    }

    /// `Table.decode?`: optional, prefixed.
    fn opt<T>(
        &mut self,
        t: &Table,
        k: &str,
        f: impl FnOnce(&mut Self, &Value) -> E<T>,
    ) -> E<Option<T>> {
        match t.get(k) {
            None => Ok(None),
            Some(v) => self.keyval(k, |d| f(d, v)).map(Some),
        }
    }

    /// `Table.tryDecode?`/`tryDecodeD`: not prefixed, errors logged, no failure.
    fn try_opt<T>(
        &mut self,
        t: &Table,
        k: &str,
        f: impl FnOnce(&mut Self, &Value) -> E<T>,
    ) -> Option<T> {
        t.get(k).and_then(|v| f(self, v).ok())
    }

    fn file_path(&mut self, v: &Value) -> E<PathBuf> {
        self.string(v).map(PathBuf::from)
    }

    fn strings(&mut self, v: &Value) -> E<Vec<String>> {
        self.array(v, |d, v| d.string(v))
    }

    fn names(&mut self, v: &Value) -> E<Vec<Name>> {
        self.array(v, |d, v| d.name(v))
    }

    /// `Glob.decodeToml` (`Glob.ofString?` over Lake's `takeName`).
    fn glob(&mut self, v: &Value) -> E<Glob> {
        let s = self.string(v)?;
        let g = match take_name(&s) {
            (Some(n), "") => Some(Glob::One(n)),
            (Some(n), rest) if rest.starts_with('.') => match rest[1..].chars().next() {
                Some('+') => Some(Glob::Submodules(n)),
                Some('*') => Some(Glob::AndSubmodules(n)),
                _ => None,
            },
            _ => None,
        };
        match g {
            Some(g) => Ok(g),
            None => self.err(v.range().start, "expected glob"),
        }
    }

    /// `LeanOptionValue.decodeToml`.
    fn option_value(&mut self, v: &Value) -> E<OptionValue> {
        match v {
            Value::String(_, s) => Ok(OptionValue::Str(s.clone())),
            Value::Boolean(_, b) => Ok(OptionValue::Bool(*b)),
            Value::Integer(_, n) if *n >= 0 => Ok(OptionValue::Nat(*n as u64)),
            x => self.err(
                x.range().start,
                "expected string, boolean, or nonnegative integer",
            ),
        }
    }

    /// `LeanOption.decodeToml`.
    fn lean_option(&mut self, v: &Value) -> E<(Name, OptionValue)> {
        match v {
            Value::Array(r, vs) => {
                if vs.len() != 2 {
                    return self.err(r.start, "expected array of size 2");
                }
                let ini = self.errs.len();
                let name = self.name(&vs[0]).unwrap_or_else(|()| Name::anonymous());
                let value = self
                    .option_value(&vs[1])
                    .unwrap_or(OptionValue::Bool(false));
                if self.errs.len() > ini {
                    Err(())
                } else {
                    Ok((name, value))
                }
            }
            Value::Table(r, t) => {
                let ini = self.errs.len();
                let name = self
                    .req(t, "name", r.start, |d, v| d.name(v))
                    .unwrap_or_else(|()| Name::anonymous());
                let value = self
                    .req(t, "value", r.start, |d, v| d.option_value(v))
                    .unwrap_or(OptionValue::Bool(false));
                if self.errs.len() > ini {
                    Err(())
                } else {
                    Ok((name, value))
                }
            }
            v => self.err(v.range().start, "expected array or table"),
        }
    }

    /// `decodeLeanOptions`.
    fn lean_options(&mut self, v: &Value) -> E<LeanOptions> {
        fn aux(d: &mut D, v: &Value, k: Name, out: &mut LeanOptions, ok: &mut bool) {
            match v {
                Value::Table(_, t) => {
                    for (k2, v) in &t.0 {
                        let mut n = k.clone();
                        n.0.push(NamePart::Str(k2.clone()));
                        aux(d, v, n, out, ok);
                    }
                }
                v => match d.option_value(v) {
                    Ok(o) => out.insert(k, o),
                    Err(()) => *ok = false,
                },
            }
        }
        match v {
            Value::Array(_, vs) => {
                let opts = self.each(vs, |d, v| d.lean_option(v))?;
                let mut o = LeanOptions::default();
                for (n, v) in opts {
                    o.insert(n, v);
                }
                Ok(o)
            }
            Value::Table(_, t) => {
                let mut o = LeanOptions::default();
                let mut ok = true;
                for (k, v) in &t.0 {
                    aux(
                        self,
                        v,
                        Name(vec![NamePart::Str(k.clone())]),
                        &mut o,
                        &mut ok,
                    );
                }
                if ok { Ok(o) } else { Err(()) }
            }
            v => self.err(v.range().start, "expected array or table"),
        }
    }

    fn build_type(&mut self, v: &Value) -> E<BuildType> {
        let s = self.string(v)?;
        match s.as_str() {
            "debug" => Ok(BuildType::Debug),
            "relWithDebInfo" => Ok(BuildType::RelWithDebInfo),
            "minSizeRel" => Ok(BuildType::MinSizeRel),
            "release" => Ok(BuildType::Release),
            _ => self.err(
                v.range().start,
                "expected one of 'debug', 'relWithDebInfo', 'minSizeRel', 'release'",
            ),
        }
    }

    fn backend(&mut self, v: &Value) -> E<()> {
        let s = self.string(v)?;
        match s.as_str() {
            "c" | "llvm" | "default" => Ok(()),
            _ => self.err(v.range().start, "expected one of 'c', 'llvm', or 'default'"),
        }
    }

    /// `StdVer.decodeToml` (`Lake.Util.Version`'s `StdVer.parse`).
    fn std_ver(&mut self, v: &Value) -> E<String> {
        let s = self.string(v)?;
        match parse_std_ver(&s) {
            Ok(()) => Ok(s),
            Err(e) => self.err(v.range().start, e),
        }
    }

    /// `PartialBuildKey.decodeToml`.
    fn build_key(&mut self, v: &Value) -> E<String> {
        let s = self.string(v)?;
        match check_partial_build_key(&s) {
            Ok(()) => Ok(s),
            Err(e) => self.err(v.range().start, e),
        }
    }

    fn opt_bool(&mut self, v: &Value) -> E<Option<bool>> {
        self.bool(v).map(Some)
    }

    /// `StrPat` with the version-tag presets (`decodeVersionTags`).
    /// `decodeVersionTags` (`Pattern.decodeToml` with `versionTagPresets`): `"*"`, a preset
    /// (`verLike` and `default` are both `isVerLike`), or a `PatternDescr`.
    fn version_tags(&mut self, v: &Value) -> E<StrPat> {
        self.str_pattern(v, true)
    }

    /// `Pattern.decodeToml`; only the top level has the presets (`PatternDescr.decodeToml` decodes
    /// the patterns within with none).
    fn str_pattern(&mut self, v: &Value, presets: bool) -> E<StrPat> {
        match v {
            Value::String(_, s) if s == "*" => Ok(StrPat::All(Vec::new())),
            Value::Table(r, t) => match self.opt(t, "preset", |d, v| d.name(v))? {
                Some(n)
                    if presets
                        && (n == Name::from_dotted("verLike")
                            || n == Name::from_dotted("default")) =>
                {
                    Ok(StrPat::VerLike)
                }
                Some(n) => self.err(r.start, format!("unknown preset '{}'", n)),
                None => self.pattern_descr(v),
            },
            v => self.pattern_descr(v),
        }
    }

    /// `PatternDescr.decodeToml` over `StrPatDescr`: `not` (a pattern), `any`/`all` (an array of
    /// patterns), else a `StrPatDescr`.
    fn pattern_descr(&mut self, v: &Value) -> E<StrPat> {
        if let Value::Table(_, t) = v {
            if let Some(p) = self.opt(t, "not", |d, v| d.str_pattern(v, false))? {
                return Ok(StrPat::Not(Box::new(p)));
            }
            let patterns = |d: &mut Self, v: &Value| match v {
                Value::Array(_, vs) => d.each(vs, |d, v| d.str_pattern(v, false)),
                v => d.err(v.range().start, "expected array"),
            };
            if let Some(ps) = self.opt(t, "any", patterns)? {
                return Ok(StrPat::Any(ps));
            }
            if let Some(ps) = self.opt(t, "all", patterns)? {
                return Ok(StrPat::All(ps));
            }
        }
        self.str_pat_descr(v)
    }

    /// `StrPatDescr.decodeToml`: an array of strings (`mem`), `startsWith` or `endsWith`.
    fn str_pat_descr(&mut self, v: &Value) -> E<StrPat> {
        match v {
            Value::Array(_, vs) => self.each(vs, |d, v| d.string(v)).map(StrPat::Mem),
            Value::Table(r, t) => {
                if let Some(a) = self.opt(t, "startsWith", |d, v| d.string(v))? {
                    Ok(StrPat::StartsWith(a))
                } else if let Some(a) = self.opt(t, "endsWith", |d, v| d.string(v))? {
                    Ok(StrPat::EndsWith(a))
                } else {
                    self.err(r.start, "expected string pattern")
                }
            }
            v => self.err(v.range().start, "expected string pattern"),
        }
    }

    /// `PathPatDescr` (an input directory's `filter`) as a `Pattern`.
    fn path_pat(&mut self, v: &Value) -> E<()> {
        match v {
            Value::String(_, s) if s == "*" => Ok(()),
            Value::Table(_, t) => {
                for k in ["not", "any", "all"] {
                    if self.opt(t, k, |d, v| d.path_pat(v))?.is_some() {
                        return Ok(());
                    }
                }
                self.path_pat_descr(v)
            }
            v => self.path_pat_descr(v),
        }
    }

    fn path_pat_descr(&mut self, v: &Value) -> E<()> {
        match v {
            Value::Table(r, t) => {
                if self.opt(t, "path", |d, v| d.path_pat(v))?.is_some()
                    || self
                        .opt(t, "extension", |d, v| d.str_pat_or_star(v))?
                        .is_some()
                    || self
                        .opt(t, "fileName", |d, v| d.str_pat_or_star(v))?
                        .is_some()
                {
                    Ok(())
                } else {
                    self.err(r.start, "expected file path pattern")
                }
            }
            v => self.err(v.range().start, "expected file path pattern"),
        }
    }

    fn str_pat_or_star(&mut self, v: &Value) -> E<()> {
        match v {
            Value::String(_, s) if s == "*" => Ok(()),
            Value::Table(_, t) => {
                for k in ["not", "any", "all"] {
                    if self.opt(t, k, |d, v| d.str_pat_or_star(v))?.is_some() {
                        return Ok(());
                    }
                }
                self.str_pat_descr(v).map(drop)
            }
            v => self.str_pat_descr(v).map(drop),
        }
    }

    /// The fields of `LeanConfig` (shared by packages and targets): `true` when `k` is one.
    fn lean_config_field(&mut self, k: &str, v: &Value, c: &mut LeanConfig) -> bool {
        match k {
            "buildType" => {
                if let Ok(b) = self.build_type(v) {
                    c.build_type = b;
                }
            }
            "leanOptions" => {
                if let Ok(o) = self.lean_options(v) {
                    c.lean_options = o;
                }
            }
            "moreServerOptions" => {
                if let Ok(o) = self.lean_options(v) {
                    c.more_server_options = o;
                }
            }
            "moreLeanArgs" => {
                if let Ok(a) = self.strings(v) {
                    c.more_lean_args = a;
                }
            }
            "weakLeanArgs" => {
                if let Ok(a) = self.strings(v) {
                    c.weak_lean_args = a;
                }
            }
            "moreLeancArgs" | "weakLeancArgs" | "moreLinkArgs" | "weakLinkArgs" => {
                if let Ok(a) = self.strings(v) {
                    match k {
                        "moreLeancArgs" => c.more_leanc_args = a,
                        "weakLeancArgs" => c.weak_leanc_args = a,
                        "moreLinkArgs" => c.more_link_args = a,
                        _ => c.weak_link_args = a,
                    }
                }
            }
            "moreLinkObjs" | "moreLinkLibs" | "dynlibs" | "plugins" => {
                if let Ok(keys) = self.array(v, |d, v| d.build_key(v))
                    && !keys.is_empty()
                {
                    c.unsupported.push(k.to_string());
                }
            }
            "backend" => {
                if self.backend(v).is_ok()
                    && let Ok(s) = self.string(v)
                {
                    c.backend = Some(s);
                }
            }
            "platformIndependent" => {
                if let Ok(b) = self.opt_bool(v) {
                    c.platform_independent = b;
                }
            }
            "precompileImports" => {
                if let Ok(b) = self.bool(v) {
                    c.precompile_imports = b;
                }
            }
            "requiresModuleSystem" => {
                if let Ok(b) = self.bool(v) {
                    c.requires_module_system = b;
                }
            }
            "allowNonModules" => {
                if let Ok(b) = self.bool(v) {
                    c.allow_non_modules = b;
                }
            }
            _ => return false,
        }
        true
    }

    /// `PackageConfig.decodeToml` (`decodeTomlConfig`: the table's keys in order, known fields
    /// decoded unprefixed, unknown keys ignored).
    fn package(&mut self, t: &Table, p: &mut PackageConfig) {
        for (k, v) in &t.0 {
            if self.lean_config_field(k, v, &mut p.lean) {
                continue;
            }
            match k.as_str() {
                "packagesDir" | "srcDir" | "buildDir" | "leanLibDir" | "nativeLibDir"
                | "binDir" | "irDir" | "readmeFile" => {
                    if let Ok(f) = self.file_path(v) {
                        match k.as_str() {
                            "readmeFile" => p.readme_file = Some(f.display().to_string()),
                            "srcDir" => p.src_dir = f,
                            "buildDir" => p.build_dir = f,
                            "leanLibDir" => p.lean_lib_dir = f,
                            "irDir" => p.ir_dir = f,
                            "nativeLibDir" => p.native_lib_dir = f,
                            "binDir" => p.bin_dir = f,
                            "packagesDir" => p.packages_dir = f.display().to_string(),
                            _ => {}
                        }
                    }
                }
                "bootstrap" => {
                    if let Ok(b) = self.bool(v) {
                        p.bootstrap = b;
                    }
                }
                "precompileModules" => {
                    if let Ok(b) = self.bool(v) {
                        p.precompile_modules = b;
                    }
                }
                "allowImportAll" => {
                    if let Ok(b) = self.bool(v) {
                        p.allow_import_all = b;
                    }
                }
                "fixedToolchain" => {
                    if let Ok(b) = self.bool(v) {
                        p.fixed_toolchain = b;
                    }
                }
                "preferReleaseBuild" => {
                    if let Ok(b) = self.bool(v) {
                        p.prefer_release_build = b;
                    }
                }
                "reservoir" => {
                    if let Ok(b) = self.bool(v) {
                        p.reservoir = b;
                    }
                }
                "libPrefixOnWindows" => {
                    let _ = self.bool(v);
                }
                "extraDepTargets" => {
                    if let Ok(n) = self.names(v) {
                        p.extra_dep_targets = n;
                    }
                }
                "checks" => {
                    let _ = self.names(v);
                }
                "testDriverArgs" => {
                    if let Ok(a) = self.strings(v) {
                        p.test_driver_args = a;
                    }
                }
                "lintDriverArgs" => {
                    if let Ok(a) = self.strings(v) {
                        p.lint_driver_args = a;
                    }
                }
                "moreGlobalServerArgs" | "moreServerArgs" => {
                    if let Ok(a) = self.strings(v) {
                        p.more_global_server_args = a;
                    }
                }
                "keywords" => {
                    if let Ok(a) = self.strings(v) {
                        p.keywords = a;
                    }
                }
                "releaseRepo" | "releaseRepo?" => {
                    if let Ok(s) = self.string(v) {
                        p.release_repo = Some(s);
                    }
                }
                "buildArchive" | "buildArchive?" => {
                    if let Ok(s) = self.string(v) {
                        p.build_archive = Some(s);
                    }
                }
                "testDriver" | "testRunner" => {
                    if let Ok(s) = self.string(v) {
                        p.test_driver = s;
                    }
                }
                "lintDriver" => {
                    if let Ok(s) = self.string(v) {
                        p.lint_driver = s;
                    }
                }
                "description" | "homepage" | "license" => {
                    if let Ok(s) = self.string(v) {
                        match k.as_str() {
                            "description" => p.description = s,
                            "homepage" => p.homepage = s,
                            _ => p.license = s,
                        }
                    }
                }
                "licenseFiles" => {
                    if let Ok(a) = self.array(v, |d, v| d.file_path(v)) {
                        p.license_files = Some(a.iter().map(|f| f.display().to_string()).collect());
                    }
                }
                "version" => {
                    if let Ok(s) = self.std_ver(v) {
                        p.version = s;
                    }
                }
                "versionTags" => {
                    if let Ok(pat) = self.version_tags(v) {
                        p.version_tags = Some(pat);
                    }
                    p.version_tags_set = true;
                }
                "enableArtifactCache" | "enableArtifactCache?" => {
                    if let Ok(b) = self.opt_bool(v) {
                        p.enable_artifact_cache = b;
                    }
                }
                "restoreAllArtifacts" | "restoreAllArtifacts?" => {
                    if let Ok(b) = self.opt_bool(v) {
                        p.restore_all_artifacts = b;
                    }
                }
                "builtinLint" | "builtinLint?" => {
                    if let Ok(b) = self.opt_bool(v) {
                        p.builtin_lint = b;
                    }
                }
                _ => {}
            }
        }
    }

    /// `LeanLibConfig.decodeToml`.
    fn lean_lib(&mut self, name: Name, t: &Table) -> LeanLibConfig {
        let mut l = LeanLibConfig {
            name: name.clone(),
            src_dir: PathBuf::from("."),
            roots: vec![name.clone()],
            globs: vec![Glob::One(name.clone())],
            lean: LeanConfig::default(),
            extra_dep_targets: Vec::new(),
            needs: Vec::new(),
            precompile_modules: false,
            precompile_library: false,
            allow_import_all: false,
            default_facets: None,
            lib_name: String::new(),
        };
        for (k, v) in &t.0 {
            if self.lean_config_field(k, v, &mut l.lean) {
                continue;
            }
            match k.as_str() {
                "srcDir" => {
                    if let Ok(f) = self.file_path(v) {
                        l.src_dir = f;
                    }
                }
                "roots" => {
                    // `decodeRoots`: the globs default to the roots unless `globs` is set.
                    if let Ok(r) = self.names(v) {
                        l.roots = r;
                    }
                    if t.get("globs").is_none() {
                        l.globs = l.roots.iter().cloned().map(Glob::One).collect();
                    }
                }
                "globs" => {
                    if let Ok(g) = self.array_or_singleton(v, |d, v| d.glob(v)) {
                        l.globs = g;
                    }
                }
                "libName" => {
                    if let Ok(s) = self.string(v) {
                        l.lib_name = s;
                    }
                }
                "libPrefixOnWindows" => {
                    let _ = self.bool(v);
                }
                "precompileLibrary" => {
                    if let Ok(b) = self.bool(v) {
                        l.precompile_library = b;
                    }
                }
                "needs" => {
                    if let Ok(n) = self.array(v, |d, v| d.build_key(v)) {
                        l.needs = n;
                    }
                }
                "extraDepTargets" => {
                    if let Ok(n) = self.names(v) {
                        l.extra_dep_targets = n;
                    }
                }
                "precompileModules" => {
                    if let Ok(b) = self.bool(v) {
                        l.precompile_modules = b;
                    }
                }
                "defaultFacets" => {
                    if let Ok(n) = self.names(v) {
                        l.default_facets = Some(n);
                    }
                }
                "allowImportAll" => {
                    if let Ok(b) = self.bool(v) {
                        l.allow_import_all = b;
                    }
                }
                _ => {}
            }
        }
        l
    }

    /// `LeanExeConfig.decodeToml`.
    fn lean_exe(&mut self, name: Name, t: &Table) -> LeanExeConfig {
        let mut e = LeanExeConfig {
            root: name.clone(),
            src_dir: PathBuf::from("."),
            exe_name: crate::lake::exe::default_exe_name(
                &name
                    .0
                    .iter()
                    .map(|p| match p {
                        NamePart::Str(s) => s.clone(),
                        NamePart::Num(n) => n.to_string(),
                    })
                    .collect::<Vec<_>>(),
            ),
            lean: LeanConfig::default(),
            needs: Vec::new(),
            extra_dep_targets: Vec::new(),
            support_interpreter: false,
            name,
        };
        for (k, v) in &t.0 {
            if self.lean_config_field(k, v, &mut e.lean) {
                continue;
            }
            match k.as_str() {
                "srcDir" => {
                    if let Ok(f) = self.file_path(v) {
                        e.src_dir = f;
                    }
                }
                "root" => {
                    if let Ok(n) = self.name(v) {
                        e.root = n;
                    }
                }
                "exeName" => {
                    if let Ok(s) = self.string(v) {
                        e.exe_name = s;
                    }
                }
                "needs" => {
                    if let Ok(n) = self.array(v, |d, v| d.build_key(v)) {
                        e.needs = n;
                    }
                }
                "extraDepTargets" => {
                    if let Ok(n) = self.names(v) {
                        e.extra_dep_targets = n;
                    }
                }
                "supportInterpreter" => {
                    if let Ok(b) = self.bool(v) {
                        e.support_interpreter = b;
                    }
                }
                _ => {}
            }
        }
        e
    }

    /// `InputFileConfig.decodeToml` (`dir`: `InputDirConfig`).
    fn input(&mut self, t: &Table, dir: bool) {
        for (k, v) in &t.0 {
            match k.as_str() {
                "path" => {
                    let _ = self.file_path(v);
                }
                "text" => {
                    let _ = self.bool(v);
                }
                "filter" if dir => {
                    let _ = self.path_pat(v);
                }
                _ => {}
            }
        }
    }

    /// `Dependency.decodeToml`.
    fn dependency(&mut self, v: &Value) -> E<Dependency> {
        let t = self.table(v)?;
        let ref_ = v.range().start;
        let ini = self.errs.len();
        let name = self
            .req(t, "name", ref_, |d, v| d.string(v))
            .map(|s| legal_or_simple_name(&s));
        let mut rev = self.try_opt(t, "rev", |d, v| d.string(v));
        let mut copy = false;
        let src: Option<DependencySrc> = (|| -> E<Option<DependencySrc>> {
            if let Some(dir) = self.opt(t, "path", |d, v| d.file_path(v))? {
                copy = self.opt(t, "copy", |d, v| d.bool(v))?.unwrap_or(false);
                return Ok(Some(DependencySrc::Path(dir)));
            }
            if let Some(g) = t.get("git") {
                return match g {
                    Value::String(_, url) => {
                        let i = self.errs.len();
                        let sub_dir = self.try_opt(t, "subDir", |d, v| d.string(v));
                        if self.errs.len() > i {
                            return Err(());
                        }
                        Ok(Some(DependencySrc::Git {
                            url: url.clone(),
                            sub_dir,
                        }))
                    }
                    Value::Table(r, gt) => {
                        let i = self.errs.len();
                        let url = self
                            .req(gt, "url", r.start, |d, v| d.string(v))
                            .unwrap_or_default();
                        let sub_dir = self.try_opt(t, "subDir", |d, v| d.string(v));
                        if self.errs.len() > i {
                            return Err(());
                        }
                        Ok(Some(DependencySrc::Git { url, sub_dir }))
                    }
                    g => self.err(g.range().start, "expected string or table"),
                };
            }
            match t.get("source") {
                None => Ok(None),
                Some(s) => self.keyval("source", |d| d.dependency_src(s)).map(
                    |(src, src_rev, src_copy)| {
                        // A `source`'s own `rev` and `copy` (`DependencySrc.decodeToml`).
                        if matches!(src, DependencySrc::Git { .. }) {
                            rev = src_rev;
                        }
                        copy = src_copy;
                        Some(src)
                    },
                ),
            }
        })()
        .unwrap_or(None);
        let scope = self
            .try_opt(t, "scope", |d, v| d.string(v))
            .unwrap_or_default();
        let version = match t.get("version") {
            Some(ver) => self.input_ver(ver).ok(),
            None => None,
        };
        let opts = self.try_opt(t, "options", |d, v| {
            let t = d.table(v)?;
            let mut out = Vec::new();
            let mut ok = true;
            for (k, v) in &t.0 {
                match d.string(v) {
                    Ok(s) => out.push((k.clone(), s)),
                    Err(()) => ok = false,
                }
            }
            if ok { Ok(out) } else { Err(()) }
        });
        if self.errs.len() > ini {
            return Err(());
        }
        Ok(Dependency {
            name: name.unwrap_or_else(|()| Name::anonymous()),
            scope,
            rev,
            src,
            opts: opts.unwrap_or_default(),
            copy,
            version,
        })
    }

    /// `DependencySrc.decodeToml`: the source, a Git source's `rev` and a path source's `copy`.
    fn dependency_src(&mut self, v: &Value) -> E<(DependencySrc, Option<String>, bool)> {
        let t = self.table(v)?;
        let ref_ = v.range().start;
        let Some(type_val) = t.get("type") else {
            return self.err(0, "missing required key: type");
        };
        let ty = self.string(type_val)?;
        match ty.as_str() {
            "path" => {
                let i = self.errs.len();
                let dir = self
                    .req(t, "dir", 0, |d, v| d.file_path(v))
                    .unwrap_or_default();
                let copy = self.try_opt(t, "copy", |d, v| d.bool(v));
                if self.errs.len() > i {
                    Err(())
                } else {
                    Ok((DependencySrc::Path(dir), None, copy.unwrap_or(false)))
                }
            }
            "git" => {
                let i = self.errs.len();
                let url = self
                    .req(t, "url", ref_, |d, v| d.string(v))
                    .unwrap_or_default();
                let rev = self.try_opt(t, "rev", |d, v| d.string(v));
                let sub_dir = self.try_opt(t, "subDir", |d, v| d.string(v));
                if self.errs.len() > i {
                    Err(())
                } else {
                    Ok((DependencySrc::Git { url, sub_dir }, rev, false))
                }
            }
            _ => self.err(type_val.range().start, "expected one of 'path' or 'git'"),
        }
    }

    /// `InputVer.decodeToml`: a version constraint, a `git#rev` or a version range.
    fn input_ver(&mut self, v: &Value) -> E<super::super::ver_range::InputVer> {
        let s = self.string(v)?;
        match super::super::ver_range::parse_input_ver(&s) {
            Ok(ver) => Ok(ver),
            Err(e) => self.err(
                v.range().start,
                format!("invalid dependency version constraint: {e}"),
            ),
        }
    }
}

/// `Lake.StdVer.parse` (`src/lake/Lake/Util/Version.lean`): `Ok` or Lake's message.
pub fn parse_std_ver(s: &str) -> Result<(), String> {
    let (core, rest) = parse_ver_components(s);
    if core.len() != 3 {
        return Err(format!(
            "invalid version core: incorrect number of components: got {}, expected 3",
            core.len()
        ));
    }
    for (c, what) in core.iter().zip(["major", "minor", "patch"]) {
        if !is_nat(c) {
            return Err(format!(
                "invalid version core: invalid {what} version: expected numeral, got '{c}'"
            ));
        }
    }
    let mut rest = rest;
    if let Some(r) = rest.strip_prefix('-') {
        let end = r.find(char::is_whitespace).unwrap_or(r.len());
        if end == 0 {
            return Err("invalid version: '-' suffix cannot be empty".into());
        }
        rest = &r[end..];
    }
    if !rest.is_empty() {
        return Err(format!("unexpected characters at end of version: {rest}"));
    }
    Ok(())
}

/// `parseVerComponents`: `.`-separated components of alphanumerics or `*` from the start.
fn parse_ver_components(s: &str) -> (Vec<&str>, &str) {
    let mut out = Vec::new();
    let mut start = 0;
    for (i, c) in s.char_indices() {
        if c == '.' {
            out.push(&s[start..i]);
            start = i + 1;
        } else if !(c.is_ascii_alphanumeric() || c == '*') {
            out.push(&s[start..i]);
            return (out, &s[i..]);
        }
    }
    out.push(&s[start..]);
    (out, "")
}

/// `String.Slice.isNat`: digits with single `_` separators.
pub(crate) fn is_nat(s: &str) -> bool {
    let mut last_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_digit {
                return false;
            }
            last_digit = false;
        } else if c.is_ascii_digit() {
            last_digit = true;
        } else {
            return false;
        }
    }
    last_digit
}

/// `PartialBuildKey.parse` (`src/lake/Lake/Build/Key.lean`): `Ok` or Lake's message.
pub fn check_partial_build_key(s: &str) -> Result<(), String> {
    if s.is_empty() {
        return Err("ill-formed target: empty string".into());
    }
    let mut parts = s.split(':');
    let target = parts.next().unwrap_or("");
    let segs: Vec<&str> = target.split('/').collect();
    let package_target = |t: &str| -> Result<(), String> {
        if t.is_empty() {
            Err("ill-formed target: default package targets are not supported in partial build keys".into())
        } else {
            Ok(())
        }
    };
    match segs.as_slice() {
        [t] => {
            if !t.is_empty() && !t.starts_with('@') {
                if let Some(m) = t.strip_prefix('+') {
                    if m.is_empty() {
                        return Err("ill-formed target: expected module name after '+'".into());
                    }
                } else {
                    package_target(t)?;
                }
            }
        }
        [_, t] => package_target(t)?,
        _ => return Err("ill-formed target: too many '/'".into()),
    }
    for f in parts {
        if f.is_empty() {
            return Err("ill-formed target: empty facet".into());
        }
    }
    Ok(())
}

/// `loadTomlConfig`: the package configuration of `lakefile.toml`, or the messages Lake prints
/// (each `file:line:col: message`; parse errors are Lean messages: their `toString` carries the
/// `error: ` severity inside and ends with a line break).
pub fn load_toml_config(input: &str, file_name: &str) -> Result<PackageConfig, Vec<String>> {
    let pos = |p: usize| super::grammar::line_col(input, p);
    let table = match super::load(input) {
        Ok(t) => t,
        Err(errs) => {
            return Err(errs
                .into_iter()
                .map(|(p, m)| {
                    let (l, c) = pos(p);
                    format!("{file_name}:{l}:{c}: error: {m}\n")
                })
                .collect());
        }
    };
    let mut d = D::default();
    let orig_name = d
        .req(&table, "name", 0, |d, v| d.string(v))
        .map(|s| legal_or_simple_name(&s))
        .unwrap_or_else(|()| Name::anonymous());
    let mut p = PackageConfig {
        orig_name,
        version: String::new(),
        src_dir: PathBuf::from("."),
        build_dir: PathBuf::from(".lake").join("build"),
        lean_lib_dir: PathBuf::from("lib").join("lean"),
        ir_dir: PathBuf::from("ir"),
        native_lib_dir: PathBuf::from("lib"),
        bin_dir: PathBuf::from("bin"),
        packages_dir: ".lake/packages".into(),
        fixed_toolchain: false,
        lean: LeanConfig::default(),
        extra_dep_targets: Vec::new(),
        precompile_modules: false,
        prefer_release_build: false,
        release_repo: None,
        build_archive: None,
        test_driver: String::new(),
        test_driver_args: Vec::new(),
        more_global_server_args: Vec::new(),
        description: String::new(),
        homepage: String::new(),
        license: String::new(),
        keywords: Vec::new(),
        license_files: None,
        readme_file: None,
        reservoir: true,
        version_tags_set: false,
        version_tags: None,
        scripts: Vec::new(),
        builtin_lint: None,
        lint_driver: String::new(),
        lint_driver_args: Vec::new(),
        allow_import_all: false,
        bootstrap: false,
        enable_artifact_cache: None,
        restore_all_artifacts: None,
        default_targets: Vec::new(),
        requires: Vec::new(),
        lean_libs: Vec::new(),
        lean_exes: Vec::new(),
        inputs: Vec::new(),
        described_targets: Vec::new(),
    };
    d.package(&table, &mut p);
    // `decodeTargetDecls`: per kind, the tables with a decodable name, first definition wins.
    let pretty = p.orig_name.to_string();
    let mut defined: Vec<(Name, &str)> = Vec::new();
    let mut exe_roots: Vec<(Name, Name)> = Vec::new();
    for (kw, kind) in [
        ("lean_lib", "lean_lib"),
        ("lean_exe", "lean_exe"),
        ("input_file", "input_file"),
        ("input_dir", "input_dir"),
    ] {
        let Some(arr) = table.get(kw) else { continue };
        let Ok(vals) = d.values(arr) else { continue };
        for val in vals {
            let Ok(t) = d.table(val) else { continue };
            let Ok(name) = d
                .req(t, "name", 0, |d, v| d.string(v))
                .map(|s| legal_or_simple_name(&s))
            else {
                continue;
            };
            if let Some((_, orig)) = defined.iter().find(|(n, _)| *n == name) {
                let at = val.range().start;
                let _ = d.err::<()>(
                    at,
                    format!(
                        "{pretty}: target '{name}' was already defined as a '{orig}', but then redefined as a '{kind}'"
                    ),
                );
                continue;
            }
            defined.push((name.clone(), kind));
            match kw {
                "lean_lib" => {
                    let l = d.lean_lib(name, t);
                    p.lean_libs.push(l);
                }
                "lean_exe" => {
                    let exe = d.lean_exe(name.clone(), t);
                    let root = exe.root.clone();
                    if let Some((_, orig)) = exe_roots.iter().find(|(r, _)| *r == root) {
                        let at = val.range().start;
                        let _ = d.err::<()>(
                            at,
                            format!(
                                "{pretty}: executable '{name}' has the same root module '{root}' as executable '{orig}'"
                            ),
                        );
                    } else {
                        exe_roots.push((root, name.clone()));
                    }
                    p.lean_exes.push(exe);
                }
                _ => {
                    d.input(t, kw == "input_dir");
                    p.inputs.push(name);
                }
            }
        }
    }
    if let Some(v) = table.get("defaultTargets")
        && let Ok(ts) = d.strings(v)
    {
        p.default_targets = ts.iter().map(|s| legal_or_simple_name(s)).collect();
    }
    if let Some(v) = table.get("require")
        && let Ok(deps) = d.array(v, |d, v| d.dependency(v))
    {
        p.requires = deps;
    }
    if d.errs.is_empty() {
        Ok(p)
    } else {
        Err(d
            .errs
            .into_iter()
            .map(|(at, m)| {
                let (l, c) = pos(at);
                format!("{file_name}:{l}:{c}: {m}")
            })
            .collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn errs(input: &str) -> Vec<String> {
        match load_toml_config(input, "lakefile.toml") {
            Ok(_) => vec![],
            Err(e) => e,
        }
    }

    #[test]
    fn lake_messages() {
        // As printed (after `error: `) by Lean v4.36.0's lake for these lakefile.toml contents (a
        // syntax error, a Lean message, ends with a line break: a blank line follows it).
        assert_eq!(
            errs("name = 5\n"),
            ["lakefile.toml:1:7: key name: expected string"]
        );
        assert_eq!(
            errs("name = \"x\"\n[[lean_lib]]\nname = 3\n"),
            ["lakefile.toml:3:7: key name: expected string"]
        );
        assert_eq!(
            errs("[[lean_lib]]\nname = \"A\"\n"),
            ["lakefile.toml:1:0: missing required key: name"]
        );
        assert_eq!(
            errs("name = \"x\"\nversion = \"abc\"\n"),
            [
                "lakefile.toml:2:10: invalid version core: incorrect number of components: got 1, expected 3"
            ]
        );
        assert!(errs("name = \"x\"\nunknownKey = 1\n").is_empty());
        assert_eq!(
            errs("name = \n"),
            [
                "lakefile.toml:1:7: error: unexpected '\n'; expected 'false', 'true', array, date-time, float, inline-table, integer or string\n"
            ]
        );
    }

    #[test]
    fn names_parse_as_lean() {
        assert_eq!(to_name("Foo.Bar"), Some(Name::from_dotted("Foo.Bar")));
        assert_eq!(to_name("foo-bar"), None);
        assert_eq!(
            to_name("«a-b».c"),
            Some(Name(vec![
                NamePart::Str("a-b".into()),
                NamePart::Str("c".into())
            ]))
        );
        assert_eq!(to_name(""), None);
    }
}
