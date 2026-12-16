//! Compile-time Lean target version selection (v4.33–v4.37, default v4.36), capability flags,
//! and multi-version generated-ABI module routing.
//!
//! One `main` codebase targets any supported Lean minor via mutually exclusive Cargo features:
//! `lean_4_33`, `lean_4_34`, `lean_4_35`, `lean_4_36`, `lean_4_37`. When none is explicitly
//! enabled (the workspace default), `v4.36.0` is active so every default `cargo build`/`cargo test`
//! targets `v4.36.0` without requiring `default-features = false` on dependency edges across the
//! workspace. Enabling more than one version feature is a compile error.

#![forbid(unsafe_code)]

#[cfg(any(
    all(feature = "lean_4_33", feature = "lean_4_34"),
    all(feature = "lean_4_33", feature = "lean_4_35"),
    all(feature = "lean_4_33", feature = "lean_4_36"),
    all(feature = "lean_4_33", feature = "lean_4_37"),
    all(feature = "lean_4_34", feature = "lean_4_35"),
    all(feature = "lean_4_34", feature = "lean_4_36"),
    all(feature = "lean_4_34", feature = "lean_4_37"),
    all(feature = "lean_4_35", feature = "lean_4_36"),
    all(feature = "lean_4_35", feature = "lean_4_37"),
    all(feature = "lean_4_36", feature = "lean_4_37"),
))]
compile_error!(
    "at most one of lean_4_33, lean_4_34, lean_4_35, lean_4_36, lean_4_37 may be enabled"
);

/// Pinned upstream Lean 4 GitHub source tarball (spec 036 FR7): release version, official
/// archive URL, and verified lowercase hex SHA-256 digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceTarball {
    /// Upstream git tag without leading `v`, matching the archive's `lean4-<version>/` root dir.
    pub version: &'static str,
    /// Official GitHub source archive URL (`https://github.com/leanprover/lean4/archive/refs/tags/v<version>.tar.gz`).
    pub url: &'static str,
    /// Verified lowercase hex SHA-256 digest of the `.tar.gz` archive.
    pub sha256: &'static str,
}

/// Supported Lean 4 minor releases.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LeanMinor {
    V4_33,
    V4_34,
    V4_35,
    V4_36,
    V4_37,
}

impl LeanMinor {
    pub const ALL: [LeanMinor; 5] = [
        LeanMinor::V4_33,
        LeanMinor::V4_34,
        LeanMinor::V4_35,
        LeanMinor::V4_36,
        LeanMinor::V4_37,
    ];

    /// Parse a version string such as `"4.35"`, `"4.35.0"`, `"v4.35.0"`, `"4.37.0-rc2"`,
    /// `"lean_4_35"`, or `"leanprover/lean4:v4.35.0"`.
    pub fn parse(raw: &str) -> Result<LeanMinor, String> {
        let s = raw.trim();
        let s = s.strip_prefix("leanprover/lean4:").unwrap_or(s);
        let s = s.strip_prefix('v').unwrap_or(s);
        if let Some(m) = s.strip_prefix("lean_4_") {
            return match m {
                "33" => Ok(LeanMinor::V4_33),
                "34" => Ok(LeanMinor::V4_34),
                "35" => Ok(LeanMinor::V4_35),
                "36" => Ok(LeanMinor::V4_36),
                "37" => Ok(LeanMinor::V4_37),
                _ => Err(format!("unsupported Lean version `{raw}`")),
            };
        }
        let core = s.split('-').next().unwrap_or(s);
        let mut parts = core.split('.');
        let major = parts.next();
        let minor = parts.next();
        match (major, minor) {
            (Some("4"), Some("33")) => Ok(LeanMinor::V4_33),
            (Some("4"), Some("34")) => Ok(LeanMinor::V4_34),
            (Some("4"), Some("35")) => Ok(LeanMinor::V4_35),
            (Some("4"), Some("36")) => Ok(LeanMinor::V4_36),
            (Some("4"), Some("37")) => Ok(LeanMinor::V4_37),
            _ => Err(format!(
                "unsupported Lean version `{raw}` (expected 4.33, 4.34, 4.35, 4.36, or 4.37)"
            )),
        }
    }

    pub const fn minor(self) -> usize {
        match self {
            LeanMinor::V4_33 => 33,
            LeanMinor::V4_34 => 34,
            LeanMinor::V4_35 => 35,
            LeanMinor::V4_36 => 36,
            LeanMinor::V4_37 => 37,
        }
    }

    pub const fn default_patch(self) -> usize {
        match self {
            LeanMinor::V4_33 | LeanMinor::V4_34 => 1,
            LeanMinor::V4_35 | LeanMinor::V4_36 | LeanMinor::V4_37 => 0,
        }
    }

    pub const fn minor_str(self) -> &'static str {
        match self {
            LeanMinor::V4_33 => "4.33",
            LeanMinor::V4_34 => "4.34",
            LeanMinor::V4_35 => "4.35",
            LeanMinor::V4_36 => "4.36",
            LeanMinor::V4_37 => "4.37",
        }
    }

    pub const fn default_version_str(self) -> &'static str {
        match self {
            LeanMinor::V4_33 => "4.33.1",
            LeanMinor::V4_34 => "4.34.1",
            LeanMinor::V4_35 => "4.35.0",
            LeanMinor::V4_36 => "4.36.0",
            LeanMinor::V4_37 => "4.37.0",
        }
    }

    /// `Lean.version.specialDesc` of the release slean targets for this minor (`LEAN_SPECIAL_VERSION_DESC`):
    /// empty for all final releases (`v4.33.1`–`v4.37.0`).
    pub const fn special_desc(self) -> &'static str {
        ""
    }

    /// The release string of this minor's target (`LEAN_VERSION_STRING`): the version, then `-` and the
    /// special description when there is one.
    pub const fn release_str(self) -> &'static str {
        self.default_version_str()
    }

    pub const fn feature_name(self) -> &'static str {
        match self {
            LeanMinor::V4_33 => "lean_4_33",
            LeanMinor::V4_34 => "lean_4_34",
            LeanMinor::V4_35 => "lean_4_35",
            LeanMinor::V4_36 => "lean_4_36",
            LeanMinor::V4_37 => "lean_4_37",
        }
    }

    pub const fn is_default(self) -> bool {
        matches!(self, LeanMinor::V4_36)
    }

    /// Preferred elan toolchain directory names under `$ELAN_HOME/toolchains/`, in priority order.
    pub const fn elan_toolchain_dirs(self) -> &'static [&'static str] {
        match self {
            LeanMinor::V4_33 => &["leanprover--lean4---v4.33.1", "leanprover--lean4---v4.33.0"],
            LeanMinor::V4_34 => &["leanprover--lean4---v4.34.1", "leanprover--lean4---v4.34.0"],
            LeanMinor::V4_35 => &["leanprover--lean4---v4.35.0"],
            LeanMinor::V4_36 => &["leanprover--lean4---v4.36.0"],
            LeanMinor::V4_37 => &[
                "leanprover--lean4---v4.37.0",
                "leanprover--lean4---v4.37.0-rc2",
            ],
        }
    }

    /// Pinned official GitHub source tarball URL and SHA-256 digest for this minor (spec 036 FR7).
    pub const fn source_tarball(self) -> SourceTarball {
        match self {
            LeanMinor::V4_33 => SourceTarball {
                version: "4.33.1",
                url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.33.1.tar.gz",
                sha256: "561b500da16419aec0baeba5dc47ad11979b5bdcd30a02aafc88c3eed599b766",
            },
            LeanMinor::V4_34 => SourceTarball {
                version: "4.34.1",
                url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.34.1.tar.gz",
                sha256: "9bb0bed7bae752a281e9923163d50da4193e36480cf5f639658e2e1502294056",
            },
            LeanMinor::V4_35 => SourceTarball {
                version: "4.35.0",
                url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.35.0.tar.gz",
                sha256: "6747b099d03d3675f2716e7cf5924a16bfbf75822b13a3d36f51f933ffcc307b",
            },
            LeanMinor::V4_36 => SourceTarball {
                version: "4.36.0",
                url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.36.0.tar.gz",
                sha256: "9057b59c21958c68b2052fb0411e575f8ed5479b7f931a219b86be7833602eaf",
            },
            LeanMinor::V4_37 => SourceTarball {
                version: "4.37.0",
                url: "https://github.com/leanprover/lean4/archive/refs/tags/v4.37.0.tar.gz",
                sha256: "6d5a6f42f3d58eefe280f51ce5364fcca54c2f677b10a37fd189606804302a9b",
            },
        }
    }

    /// Official GitHub source tarball URL for this minor (spec 036 FR7).
    pub const fn source_tarball_url(self) -> &'static str {
        self.source_tarball().url
    }

    /// Verified lowercase hex SHA-256 digest of the official GitHub source tarball (spec 036 FR7).
    pub const fn source_tarball_sha256(self) -> &'static str {
        self.source_tarball().sha256
    }
}

/// The active compile-time Lean target minor.
pub const TARGET: LeanMinor = if cfg!(feature = "lean_4_33") {
    LeanMinor::V4_33
} else if cfg!(feature = "lean_4_34") {
    LeanMinor::V4_34
} else if cfg!(feature = "lean_4_35") {
    LeanMinor::V4_35
} else if cfg!(feature = "lean_4_37") {
    LeanMinor::V4_37
} else {
    LeanMinor::V4_36
};

pub const LEAN_MAJOR: usize = 4;
pub const LEAN_MINOR: usize = TARGET.minor();
pub const LEAN_PATCH: usize = TARGET.default_patch();
pub const LEAN_MINOR_STR: &str = TARGET.minor_str();
pub const LEAN_VERSION_STR: &str = TARGET.default_version_str();

pub const LEAN_MANUAL_ROOT: &str = match TARGET {
    LeanMinor::V4_33 => "https://lean-lang.org/doc/reference/4.33.1/",
    LeanMinor::V4_34 => "https://lean-lang.org/doc/reference/4.34.1/",
    LeanMinor::V4_35 => "https://lean-lang.org/doc/reference/4.35.0/",
    LeanMinor::V4_36 => "https://lean-lang.org/doc/reference/4.36.0/",
    LeanMinor::V4_37 => "https://lean-lang.org/doc/reference/4.37.0/",
};

/// The Lean git commit hash corresponding to [`TARGET`] (used by `lean_get_githash`).
pub const LEAN_GITHASH: &str = match TARGET {
    LeanMinor::V4_33 => "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    LeanMinor::V4_34 => "5045d0056413266e57c625dcd7c365b10e377c52",
    LeanMinor::V4_35 => "eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
    LeanMinor::V4_36 => "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
    LeanMinor::V4_37 => "8ace68f13a4e75a6379035dc8cb6366221ca8c1d",
};

/// The exact release string of the Lean slean targets, as its binaries report it and write it in
/// `.olean` headers (`get_short_version_string`).
pub const LEAN_RELEASE_STR: &str = TARGET.release_str();

/// `Lean.version.specialDesc` of the Lean slean targets (`LEAN_SPECIAL_VERSION_DESC`): empty for
/// final releases (`v4.33.1`–`v4.37.0`). `Lean.versionString` appends it after a `-` when nonempty.
pub const LEAN_SPECIAL_DESC: &str = TARGET.special_desc();

/// `Lean.toolchain` gained the `"v"` prefix (`"leanprover/lean4:v4.36.0"`) in v4.36.0.
pub const HAS_TOOLCHAIN_V_PREFIX: bool = LEAN_MINOR >= 36;

/// `.olean` format version 4 (length-prefixed, replacing v2/v3) introduced in v4.37.0.
pub const HAS_OLEAN_V4: bool = LEAN_MINOR >= 37;
pub const OLEAN_DEFAULT_VERSION: u8 = if HAS_OLEAN_V4 { 4 } else { 2 };

/// `.ilean` format version 6 (array JSON + optional `.ilean.mmap`) introduced in v4.37.0.
pub const HAS_ILEAN_V6: bool = LEAN_MINOR >= 37;

/// `Expr.app` cached 32-bit hash uses `lean_uint32_mix_hash` from v4.37.0 onward.
pub const HAS_EXPR_APP_MIX_HASH: bool = LEAN_MINOR >= 37;

/// `lean_expr_mk_data` narrowed its hash parameter from `u64` to `u32` in v4.37.0.
pub const HAS_EXPR_MK_DATA_U32: bool = LEAN_MINOR >= 37;

/// `Lean.ConstMap` switched from `SMap` to `ConstTrie` in v4.37.0.
pub const HAS_CONST_TRIE: bool = LEAN_MINOR >= 37;

/// `Lake.BuildStore` switched from `IO.Ref` to `Std.Mutex` in v4.37.0.
pub const HAS_LAKE_MUTEX_BUILD_STORE: bool = LEAN_MINOR >= 37;

/// `Lean.Meta.DiscrTree.Trie` added `| chain` (shifting `| node` tag 0 -> 1) in v4.36.0.
pub const HAS_DISCR_TREE_CHAIN: bool = LEAN_MINOR >= 36;

/// `Lean.Meta.DiscrTree.Trie` added `| lazy` and `| suffix` in v4.37.0.
pub const HAS_DISCR_TREE_LAZY_SUFFIX: bool = LEAN_MINOR >= 37;

/// `Lean.EnvironmentHeader` added `moduleNames : Array Name` in v4.36.0.
pub const HAS_ENV_HEADER_MODULE_NAMES: bool = LEAN_MINOR >= 36;

/// `Lean.MonadOptions` flipped from unboxed 1-field to boxed 2-field in v4.36.0.
pub const HAS_BOXED_MONAD_OPTIONS: bool = LEAN_MINOR >= 36;

/// In-process `libcadical` (46 `lean_cadical_*` C FFI symbols) added in v4.36.0.
pub const HAS_CADICAL: bool = LEAN_MINOR >= 36;

/// `lean_string_to_utf8` flipped from borrowed (`b_obj_arg`) to owned (`obj_arg`) in v4.36.0.
pub const HAS_OWNED_STRING_TO_UTF8: bool = LEAN_MINOR >= 36;

/// `lean_uv_tcp_keepalive` changed `enable` from `int32_t` to `uint8_t` in v4.36.0.
pub const HAS_TCP_KEEPALIVE_U8: bool = LEAN_MINOR >= 36;

/// `lean_get_max_ctor_fields` was replaced by `lean_get_max_ctor_num_objs` in v4.36.0.
pub const HAS_MAX_CTOR_NUM_OBJS: bool = LEAN_MINOR >= 36;

/// `docComment` CST `raw[1]` changed from `Syntax.atom` to `commentBody` node in v4.36.0.
pub const HAS_DOC_COMMENT_BODY_NODE: bool = LEAN_MINOR >= 36;

/// `Lean.Core.Context` hot/cold split (`extends Context.Cold`) introduced in v4.35.0.
pub const HAS_CORE_COLD_SPLIT: bool = LEAN_MINOR >= 35;

/// `Decidable` changed from 2-ctor `inductive` to `class` (`decide : Bool`) in v4.35.0.
pub const HAS_DECIDABLE_CLASS: bool = LEAN_MINOR >= 35;

/// `lake-manifest.json` bumped 1.2.0 -> 1.3.0 (`copy` field on `path` deps) in v4.35.0.
pub const HAS_LAKE_MANIFEST_V1_3: bool = LEAN_MINOR >= 35;

/// Kernel `reduce_native` (`Lean.reduceBool`/`Lean.reduceNat`) existed through v4.34.1.
pub const HAS_KERNEL_REDUCE_NATIVE: bool = LEAN_MINOR <= 34;

/// `Lean.addInheritedDocString` eagerly copies a private target's docstring into `docStringExt` /
/// `versoDocStringExt` starting in v4.36.0 (`<= v4.35` always inserts into `inheritDocStringExt`).
pub const HAS_INHERIT_DOC_PRIVATE_COPY: bool = LEAN_MINOR >= 36;

/// `Lean.Elab.Command.runModuleLintersAsync` was split out of `runLintersAsync` in v4.36.0
/// (`<= v4.35` runs module linters inside `runLintersAsync` and pushes both code-quality tasks per
/// command).
pub const HAS_SPLIT_MODULE_LINTERS_ASYNC: bool = LEAN_MINOR >= 36;

// ---- Compile-time conditional compilation macros ----
//
// Because `slean-version` is compiled once with Cargo's unified feature set, downstream crates
// using these macros compile only the active version's branch without needing to declare or
// forward `lean_4_3X` features in every crate's `Cargo.toml`.

#[cfg(feature = "lean_4_33")]
#[macro_export]
macro_rules! if_4_33 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(not(feature = "lean_4_33"))]
#[macro_export]
macro_rules! if_4_33 {
    ($($tt:tt)*) => {};
}

#[cfg(feature = "lean_4_34")]
#[macro_export]
macro_rules! if_4_34 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(not(feature = "lean_4_34"))]
#[macro_export]
macro_rules! if_4_34 {
    ($($tt:tt)*) => {};
}

#[cfg(feature = "lean_4_35")]
#[macro_export]
macro_rules! if_4_35 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(not(feature = "lean_4_35"))]
#[macro_export]
macro_rules! if_4_35 {
    ($($tt:tt)*) => {};
}

#[cfg(not(any(
    feature = "lean_4_33",
    feature = "lean_4_34",
    feature = "lean_4_35",
    feature = "lean_4_37"
)))]
#[macro_export]
macro_rules! if_4_36 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(any(
    feature = "lean_4_33",
    feature = "lean_4_34",
    feature = "lean_4_35",
    feature = "lean_4_37"
))]
#[macro_export]
macro_rules! if_4_36 {
    ($($tt:tt)*) => {};
}

#[cfg(feature = "lean_4_37")]
#[macro_export]
macro_rules! if_4_37 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(not(feature = "lean_4_37"))]
#[macro_export]
macro_rules! if_4_37 {
    ($($tt:tt)*) => {};
}

#[cfg(not(any(feature = "lean_4_33", feature = "lean_4_34")))]
#[macro_export]
macro_rules! if_ge_4_35 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(any(feature = "lean_4_33", feature = "lean_4_34"))]
#[macro_export]
macro_rules! if_ge_4_35 {
    ($($tt:tt)*) => {};
}

#[cfg(any(feature = "lean_4_33", feature = "lean_4_34"))]
#[macro_export]
macro_rules! if_lt_4_35 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(not(any(feature = "lean_4_33", feature = "lean_4_34")))]
#[macro_export]
macro_rules! if_lt_4_35 {
    ($($tt:tt)*) => {};
}

#[cfg(not(any(feature = "lean_4_33", feature = "lean_4_34", feature = "lean_4_35")))]
#[macro_export]
macro_rules! if_ge_4_36 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(any(feature = "lean_4_33", feature = "lean_4_34", feature = "lean_4_35"))]
#[macro_export]
macro_rules! if_ge_4_36 {
    ($($tt:tt)*) => {};
}

#[cfg(any(feature = "lean_4_33", feature = "lean_4_34", feature = "lean_4_35"))]
#[macro_export]
macro_rules! if_lt_4_36 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(not(any(feature = "lean_4_33", feature = "lean_4_34", feature = "lean_4_35")))]
#[macro_export]
macro_rules! if_lt_4_36 {
    ($($tt:tt)*) => {};
}

#[cfg(feature = "lean_4_37")]
#[macro_export]
macro_rules! if_ge_4_37 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(not(feature = "lean_4_37"))]
#[macro_export]
macro_rules! if_ge_4_37 {
    ($($tt:tt)*) => {};
}

#[cfg(not(feature = "lean_4_37"))]
#[macro_export]
macro_rules! if_lt_4_37 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(feature = "lean_4_37")]
#[macro_export]
macro_rules! if_lt_4_37 {
    ($($tt:tt)*) => {};
}

/// Two-branch compile-time selection (`>= v4.36` vs `< v4.36`), usable in item, statement, or
/// expression position.
#[cfg(not(any(feature = "lean_4_33", feature = "lean_4_34", feature = "lean_4_35")))]
#[macro_export]
macro_rules! if_else_ge_4_36 {
    ({ $($then:tt)* } else { $($els:tt)* }) => { $($then)* };
}
#[cfg(any(feature = "lean_4_33", feature = "lean_4_34", feature = "lean_4_35"))]
#[macro_export]
macro_rules! if_else_ge_4_36 {
    ({ $($then:tt)* } else { $($els:tt)* }) => { $($els)* };
}

/// Two-branch compile-time selection (`>= v4.37` vs `< v4.37`).
#[cfg(feature = "lean_4_37")]
#[macro_export]
macro_rules! if_else_ge_4_37 {
    ({ $($then:tt)* } else { $($els:tt)* }) => { $($then)* };
}
#[cfg(not(feature = "lean_4_37"))]
#[macro_export]
macro_rules! if_else_ge_4_37 {
    ({ $($then:tt)* } else { $($els:tt)* }) => { $($els)* };
}

/// Two-branch compile-time selection (`>= v4.35` vs `< v4.35`).
#[cfg(not(any(feature = "lean_4_33", feature = "lean_4_34")))]
#[macro_export]
macro_rules! if_else_ge_4_35 {
    ({ $($then:tt)* } else { $($els:tt)* }) => { $($then)* };
}
#[cfg(any(feature = "lean_4_33", feature = "lean_4_34"))]
#[macro_export]
macro_rules! if_else_ge_4_35 {
    ({ $($then:tt)* } else { $($els:tt)* }) => { $($els)* };
}

/// spec 036 FR1: the `v4.34` boundary (`>= v4.34` is every minor except `v4.33`).
#[cfg(not(feature = "lean_4_33"))]
#[macro_export]
macro_rules! if_ge_4_34 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(feature = "lean_4_33")]
#[macro_export]
macro_rules! if_ge_4_34 {
    ($($tt:tt)*) => {};
}

#[cfg(feature = "lean_4_33")]
#[macro_export]
macro_rules! if_lt_4_34 { ($($tt:tt)*) => { $($tt)* }; }
#[cfg(not(feature = "lean_4_33"))]
#[macro_export]
macro_rules! if_lt_4_34 {
    ($($tt:tt)*) => {};
}

/// Two-branch compile-time selection (`>= v4.34` vs `< v4.34`).
#[cfg(not(feature = "lean_4_33"))]
#[macro_export]
macro_rules! if_else_ge_4_34 {
    ({ $($then:tt)* } else { $($els:tt)* }) => { $($then)* };
}
#[cfg(feature = "lean_4_33")]
#[macro_export]
macro_rules! if_else_ge_4_34 {
    ({ $($then:tt)* } else { $($els:tt)* }) => { $($els)* };
}

/// Declare `lean-types`'s non-default generated `generated` and `prelude` modules under
/// `target/lean-abi/<minor>/lean-types/`. Default `v4.36.0` keeps its literal `#[path = "gen/mod.rs"]`
/// in `crates/lean-types/src/lib.rs` so `rustfmt` and IDEs continue to see the checked-in tree.
/// Declare `lean-types`'s non-default generated `generated` and `prelude` modules from checked-in
/// deduplicated overlays (`crates/lean-types/compat/v4_3X.rs` & `prelude_v4_3X.rs`, zero
/// `target/lean-abi/<V>/lean-types` needed at build time, spec 036 FR2).
#[cfg(not(any(
    feature = "lean_4_33",
    feature = "lean_4_34",
    feature = "lean_4_35",
    feature = "lean_4_37"
)))]
#[macro_export]
macro_rules! lean_types_non_default_abi_mods {
    () => {};
}
#[cfg(feature = "lean_4_33")]
#[macro_export]
macro_rules! lean_types_non_default_abi_mods {
    () => {
        #[allow(
            clippy::all,
            non_camel_case_types,
            non_snake_case,
            unused_attributes,
            unused_imports
        )]
        #[path = "../compat/v4_33.rs"]
        pub mod generated;
        #[path = "../compat/prelude_v4_33.rs"]
        pub mod prelude;
    };
}
#[cfg(feature = "lean_4_34")]
#[macro_export]
macro_rules! lean_types_non_default_abi_mods {
    () => {
        #[allow(
            clippy::all,
            non_camel_case_types,
            non_snake_case,
            unused_attributes,
            unused_imports
        )]
        #[path = "../compat/v4_34.rs"]
        pub mod generated;
        #[path = "../compat/prelude_v4_34.rs"]
        pub mod prelude;
    };
}
#[cfg(feature = "lean_4_35")]
#[macro_export]
macro_rules! lean_types_non_default_abi_mods {
    () => {
        #[allow(
            clippy::all,
            non_camel_case_types,
            non_snake_case,
            unused_attributes,
            unused_imports
        )]
        #[path = "../compat/v4_35.rs"]
        pub mod generated;
        #[path = "../compat/prelude_v4_35.rs"]
        pub mod prelude;
    };
}
#[cfg(feature = "lean_4_37")]
#[macro_export]
macro_rules! lean_types_non_default_abi_mods {
    () => {
        #[allow(
            clippy::all,
            non_camel_case_types,
            non_snake_case,
            unused_attributes,
            unused_imports
        )]
        #[path = "../compat/v4_37.rs"]
        pub mod generated;
        #[path = "../compat/prelude_v4_37.rs"]
        pub mod prelude;
    };
}

/// Declare `lean-glue`'s `instances` and `overrides` modules across all 5 supported Lean versions
/// directly from checked-in sources (zero `target/lean-abi/<V>/lean-glue`, spec 036 FR2).
#[macro_export]
macro_rules! lean_glue_compat_mods {
    () => {
        mod compat_instances;
        mod compat_overrides;
        #[path = "instances.rs"]
        mod gen_instances;
        #[path = "overrides.rs"]
        mod gen_overrides;

        pub mod instances {
            pub use crate::compat_instances::*;
            pub use crate::gen_instances::*;
        }

        pub mod overrides {
            pub use crate::compat_overrides::*;
            pub use crate::gen_overrides::*;
        }
    };
}

/// Declare `lean-calls`'s non-default generated `init`, `lean`, and `lean_std` modules from
/// checked-in deduplicated overlays (`crates/lean-calls/compat/v4_3X.rs`, zero
/// `target/lean-abi/<V>/lean-calls` needed at build time, spec 036 FR2).
#[cfg(not(any(
    feature = "lean_4_33",
    feature = "lean_4_34",
    feature = "lean_4_35",
    feature = "lean_4_37"
)))]
#[macro_export]
macro_rules! lean_calls_non_default_abi_mods {
    () => {};
}
#[cfg(feature = "lean_4_33")]
#[macro_export]
macro_rules! lean_calls_non_default_abi_mods {
    () => {
        #[path = "../compat/v4_33.rs"]
        mod generated;
        pub use generated::*;
    };
}
#[cfg(feature = "lean_4_34")]
#[macro_export]
macro_rules! lean_calls_non_default_abi_mods {
    () => {
        #[path = "../compat/v4_34.rs"]
        mod generated;
        pub use generated::*;
    };
}
#[cfg(feature = "lean_4_35")]
#[macro_export]
macro_rules! lean_calls_non_default_abi_mods {
    () => {
        #[path = "../compat/v4_35.rs"]
        mod generated;
        pub use generated::*;
    };
}
#[cfg(feature = "lean_4_37")]
#[macro_export]
macro_rules! lean_calls_non_default_abi_mods {
    () => {
        #[path = "../compat/v4_37.rs"]
        mod generated;
        pub use generated::*;
    };
}

/// Declare a non-default leaf generated module under `target/lean-abi/<minor>/$abi_rel`.
/// Default `v4.36.0` expands to nothing so the crate keeps its literal `#[cfg(not(slean_non_default_abi))]`
/// `#[path = "gen/..."]` declaration for `rustfmt` and `xtask` scanners.
#[cfg(not(any(
    feature = "lean_4_33",
    feature = "lean_4_34",
    feature = "lean_4_35",
    feature = "lean_4_37"
)))]
#[macro_export]
macro_rules! abi_non_default_leaf_mod {
    ($vis:vis mod $name:ident = $abi_rel:literal;) => {};
}
#[cfg(feature = "lean_4_33")]
#[macro_export]
macro_rules! abi_non_default_leaf_mod {
    ($vis:vis mod derived = $abi_rel:literal;) => {
        #[path = concat!("../../slean-version/compat/v4_33/", $abi_rel)]
        $vis mod derived;
    };
    ($vis:vis mod lean_globals = $abi_rel:literal;) => {
        $vis mod lean_globals {
            include!(concat!("../../slean-version/compat/v4_33/", $abi_rel));
        }
    };
    ($vis:vis mod $name:ident = $abi_rel:literal;) => {
        $vis mod $name {
            include!(concat!("../../../target/lean-abi/4.33/", $abi_rel));
        }
    };
}
#[cfg(feature = "lean_4_34")]
#[macro_export]
macro_rules! abi_non_default_leaf_mod {
    ($vis:vis mod derived = $abi_rel:literal;) => {
        #[path = concat!("../../slean-version/compat/v4_34/", $abi_rel)]
        $vis mod derived;
    };
    ($vis:vis mod lean_globals = $abi_rel:literal;) => {
        $vis mod lean_globals {
            include!(concat!("../../slean-version/compat/v4_34/", $abi_rel));
        }
    };
    ($vis:vis mod $name:ident = $abi_rel:literal;) => {
        $vis mod $name {
            include!(concat!("../../../target/lean-abi/4.34/", $abi_rel));
        }
    };
}
#[cfg(feature = "lean_4_35")]
#[macro_export]
macro_rules! abi_non_default_leaf_mod {
    ($vis:vis mod derived = $abi_rel:literal;) => {
        #[path = concat!("../../slean-version/compat/v4_35/", $abi_rel)]
        $vis mod derived;
    };
    ($vis:vis mod lean_globals = $abi_rel:literal;) => {
        $vis mod lean_globals {
            include!(concat!("../../slean-version/compat/v4_35/", $abi_rel));
        }
    };
    ($vis:vis mod $name:ident = $abi_rel:literal;) => {
        $vis mod $name {
            include!(concat!("../../../target/lean-abi/4.35/", $abi_rel));
        }
    };
}
#[cfg(feature = "lean_4_37")]
#[macro_export]
macro_rules! abi_non_default_leaf_mod {
    ($vis:vis mod derived = $abi_rel:literal;) => {
        #[path = concat!("../../slean-version/compat/v4_37/", $abi_rel)]
        $vis mod derived;
    };
    ($vis:vis mod lean_globals = $abi_rel:literal;) => {
        $vis mod lean_globals {
            include!(concat!("../../slean-version/compat/v4_37/", $abi_rel));
        }
    };
    ($vis:vis mod $name:ident = $abi_rel:literal;) => {
        $vis mod $name {
            include!(concat!("../../../target/lean-abi/4.37/", $abi_rel));
        }
    };
}

/// Declare a leaf generated module (no inner `//!` / `#![...]` attributes and no child `pub mod`
/// declarations): loads `$default_path` on default `v4.36.0` and `include!`s the versioned file
/// under `target/lean-abi/<minor>/$abi_rel` on any other minor.
#[cfg(not(any(
    feature = "lean_4_33",
    feature = "lean_4_34",
    feature = "lean_4_35",
    feature = "lean_4_37"
)))]
#[macro_export]
macro_rules! abi_leaf_mod {
    ($vis:vis mod $name:ident = $default_path:literal, $abi_rel:literal;) => {
        #[path = $default_path]
        $vis mod $name;
    };
}
#[cfg(feature = "lean_4_33")]
#[macro_export]
macro_rules! abi_leaf_mod {
    ($vis:vis mod $name:ident = $default_path:literal, $abi_rel:literal;) => {
        $vis mod $name {
            include!(concat!("../../../target/lean-abi/4.33/", $abi_rel));
        }
    };
}
#[cfg(feature = "lean_4_34")]
#[macro_export]
macro_rules! abi_leaf_mod {
    ($vis:vis mod $name:ident = $default_path:literal, $abi_rel:literal;) => {
        $vis mod $name {
            include!(concat!("../../../target/lean-abi/4.34/", $abi_rel));
        }
    };
}
#[cfg(feature = "lean_4_35")]
#[macro_export]
macro_rules! abi_leaf_mod {
    ($vis:vis mod $name:ident = $default_path:literal, $abi_rel:literal;) => {
        $vis mod $name {
            include!(concat!("../../../target/lean-abi/4.35/", $abi_rel));
        }
    };
}
#[cfg(feature = "lean_4_37")]
#[macro_export]
macro_rules! abi_leaf_mod {
    ($vis:vis mod $name:ident = $default_path:literal, $abi_rel:literal;) => {
        $vis mod $name {
            include!(concat!("../../../target/lean-abi/4.37/", $abi_rel));
        }
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 036 FR3: the release string is the version with its special description after a `-`, as
    /// `Lean.versionString` builds it (`4.37.0-rc2` for v4.37).
    #[test]
    fn release_string_is_the_version_and_its_special_desc() {
        let expected = if LEAN_SPECIAL_DESC.is_empty() {
            LEAN_VERSION_STR.to_string()
        } else {
            format!("{LEAN_VERSION_STR}-{LEAN_SPECIAL_DESC}")
        };
        assert_eq!(LEAN_RELEASE_STR, expected);
    }

    /// spec 036 FR1: version parser accepts minor, patch, `v`-prefixed, feature, and elan forms.
    #[test]
    fn parse_minor_variants() {
        assert_eq!(LeanMinor::parse("4.33").unwrap(), LeanMinor::V4_33);
        assert_eq!(LeanMinor::parse("v4.33.1").unwrap(), LeanMinor::V4_33);
        assert_eq!(LeanMinor::parse("4.34.1").unwrap(), LeanMinor::V4_34);
        assert_eq!(LeanMinor::parse("4.35.0").unwrap(), LeanMinor::V4_35);
        assert_eq!(LeanMinor::parse("lean_4_35").unwrap(), LeanMinor::V4_35);
        assert_eq!(
            LeanMinor::parse("leanprover/lean4:v4.36.0").unwrap(),
            LeanMinor::V4_36
        );
        assert_eq!(LeanMinor::parse("v4.37.0").unwrap(), LeanMinor::V4_37);
        assert_eq!(LeanMinor::parse("v4.37.0-rc2").unwrap(), LeanMinor::V4_37);
        assert!(LeanMinor::parse("4.32.0").is_err());
        assert!(LeanMinor::parse("4.38.0").is_err());
    }

    /// spec 036 FR1: compile-time capability flags match the selected target minor.
    #[test]
    fn capability_flags_match_minor() {
        assert_eq!(LEAN_MAJOR, 4);
        assert_eq!(LEAN_MINOR, TARGET.minor());
        assert_eq!(HAS_OLEAN_V4, LEAN_MINOR >= 37);
        assert_eq!(HAS_EXPR_APP_MIX_HASH, LEAN_MINOR >= 37);
        assert_eq!(HAS_CONST_TRIE, LEAN_MINOR >= 37);
        assert_eq!(HAS_DISCR_TREE_CHAIN, LEAN_MINOR >= 36);
        assert_eq!(HAS_ENV_HEADER_MODULE_NAMES, LEAN_MINOR >= 36);
        assert_eq!(HAS_BOXED_MONAD_OPTIONS, LEAN_MINOR >= 36);
        assert_eq!(HAS_CADICAL, LEAN_MINOR >= 36);
        assert_eq!(HAS_OWNED_STRING_TO_UTF8, LEAN_MINOR >= 36);
        assert_eq!(HAS_CORE_COLD_SPLIT, LEAN_MINOR >= 35);
        assert_eq!(HAS_DECIDABLE_CLASS, LEAN_MINOR >= 35);
        assert_eq!(HAS_KERNEL_REDUCE_NATIVE, LEAN_MINOR <= 34);
    }

    /// spec 036 FR1: compile-time conditional macros agree with version constants.
    #[test]
    fn conditional_macros_agree_with_consts() {
        let ge_36 = if_else_ge_4_36!({ true } else { false });
        assert_eq!(ge_36, LEAN_MINOR >= 36);
        let ge_37 = if_else_ge_4_37!({ true } else { false });
        assert_eq!(ge_37, LEAN_MINOR >= 37);
        let ge_35 = if_else_ge_4_35!({ true } else { false });
        assert_eq!(ge_35, LEAN_MINOR >= 35);
        let ge_34 = if_else_ge_4_34!({ true } else { false });
        assert_eq!(ge_34, LEAN_MINOR >= 34);
        let mut seen = (false, false);
        if_ge_4_34! { seen.0 = true; }
        if_lt_4_34! { seen.1 = true; }
        assert_eq!(seen, (LEAN_MINOR >= 34, LEAN_MINOR < 34));
    }

    /// spec 036 FR7: every supported Lean minor pins its official GitHub source tarball URL and a
    /// distinct 64-character lowercase hex SHA-256 digest matching its release string.
    #[test]
    fn source_tarballs_are_pinned_for_every_minor() {
        let mut seen = std::collections::BTreeSet::new();
        for minor in LeanMinor::ALL {
            let pin = minor.source_tarball();
            assert_eq!(pin.version, minor.release_str());
            assert_eq!(
                pin.url,
                format!(
                    "https://github.com/leanprover/lean4/archive/refs/tags/v{}.tar.gz",
                    minor.release_str()
                )
            );
            assert_eq!(pin.url, minor.source_tarball_url());
            assert_eq!(pin.sha256, minor.source_tarball_sha256());
            assert_eq!(pin.sha256.len(), 64, "{minor:?}");
            assert!(
                pin.sha256
                    .bytes()
                    .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
                "{minor:?}: non-hex sha256 {}",
                pin.sha256
            );
            assert!(seen.insert(pin.sha256), "duplicate sha256 for {minor:?}");
        }
    }
}
