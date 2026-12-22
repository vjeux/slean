//! Port of Lake's `Lake.Build.Key` (`src/lake/Lake/Build/Key.lean`): build keys' ordering, hash,
//! constructors, printing (`toString`, `toSimpleString`, `PartialBuildKey.toString`) and parser
//! (`PartialBuildKey.parse`). The derived `Repr` and `DecidableEq`, the eliminators and the
//! instances are the original's (export!'s forwarders and aliases).
//!
//! `BuildKey` constructors: 0 `module m`, 1 `package p`, 2 `packageModule p m`,
//! 3 `packageTarget p t`, 4 `facet target f`. Lake code is not under a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::init::data::ord::basic::Ordering as LeanOrdering;
use lean_types::init::prelude::{Except, ExceptApi, Name, NameApi, NameView};
use std::cmp::Ordering;

/// A key's constructor object.
fn key<const N: usize>(tag: u8, fields: [Obj; N]) -> Obj {
    Obj::new_ctor(tag, fields, 0).finish()
}

/// A key's constructor index and fields.
fn parts(k: &Obj) -> (u8, &Obj, Option<&Obj>) {
    let c = k.ctor().expect("a BuildKey is a constructor");
    let second = (c.num_objs() > 1).then(|| c.field(1));
    (c.tag(), c.field(0), second)
}

fn name(o: &Obj) -> &Name {
    Name::cast_ref(o)
}

/// `Name.quickCmp` (`quickCmpImpl`): the same object, else the hashes, else `quickCmpAux`.
pub(crate) fn name_quick_cmp(a: &Name, b: &Name) -> Ordering {
    if a.ptr_eq(b) {
        return Ordering::Equal;
    }
    match a.hash().cmp(&b.hash()) {
        Ordering::Equal => name_quick_cmp_aux(a, b),
        o => o,
    }
}

/// `Name.quickCmpAux`: the last components (numbers before strings, numbers by value, strings by
/// their bytes), then the prefixes.
fn name_quick_cmp_aux(a: &Name, b: &Name) -> Ordering {
    let (o, pa, pb) = match (a.view(), b.view()) {
        (NameView::Anonymous, NameView::Anonymous) => return Ordering::Equal,
        (NameView::Anonymous, _) => return Ordering::Less,
        (_, NameView::Anonymous) => return Ordering::Greater,
        (NameView::Num { pre: pa, i: x }, NameView::Num { pre: pb, i: y }) => (x.cmp(y), pa, pb),
        (NameView::Num { .. }, NameView::Str { .. }) => return Ordering::Less,
        (NameView::Str { .. }, NameView::Num { .. }) => return Ordering::Greater,
        (NameView::Str { pre: pa, str: x }, NameView::Str { pre: pb, str: y }) => {
            (x.as_bytes().cmp(y.as_bytes()), pa, pb)
        }
    };
    match o {
        Ordering::Equal => name_quick_cmp_aux(pa, pb),
        o => o,
    }
}

/// The second field of a two-field constructor, as a name.
fn second(x: Option<&Obj>) -> &Name {
    name(x.expect("a two-field constructor"))
}

/// `BuildKey.quickCmp`, as in Lake's source: constructors in order, then their fields
/// (`packageModule` compares its module before its package).
pub(crate) fn quick_cmp_ord(k: &Obj, k2: &Obj) -> Ordering {
    quick_cmp(k, k2)
}

fn quick_cmp(k: &Obj, k2: &Obj) -> Ordering {
    let ((t, a, b), (t2, a2, b2)) = (parts(k), parts(k2));
    match (t, t2) {
        (0, 0) | (1, 1) => name_quick_cmp(name(a), name(a2)),
        (2, 2) => {
            name_quick_cmp(second(b), second(b2)).then_with(|| name_quick_cmp(name(a), name(a2)))
        }
        (3, 3) => {
            name_quick_cmp(name(a), name(a2)).then_with(|| name_quick_cmp(second(b), second(b2)))
        }
        (4, 4) => quick_cmp(a, a2).then_with(|| name_quick_cmp(second(b), second(b2))),
        _ => t.cmp(&t2),
    }
}

/// `Lake.BuildKey.quickCmp`.
#[lean_obj::lean_export("Lake.BuildKey.quickCmp", boxed, ret_repr = u8)]
pub fn quick_cmp_port(k: &Obj, k2: &Obj) -> LeanOrdering {
    match quick_cmp(k, k2) {
        Ordering::Less => LeanOrdering::Lt,
        Ordering::Equal => LeanOrdering::Eq,
        Ordering::Greater => LeanOrdering::Gt,
    }
}

/// The derived `Hashable`: `mixHash` of the constructor index and each field's hash, in order.
fn hash(k: &Obj) -> u64 {
    let mix = slean_rt::hash::hash;
    let (t, a, b) = parts(k);
    let h = u64::from(t);
    match (t, b) {
        (4, Some(f)) => mix(mix(h, hash(a)), name(f).hash()),
        (_, Some(b)) => mix(mix(h, name(a).hash()), name(b).hash()),
        (_, None) => mix(h, name(a).hash()),
    }
}

/// `Lake.instHashableBuildKey.hash`.
pub fn hash_port(k: &Obj) -> u64 {
    hash(k)
}

/// `Lake.BuildKey.customTarget p t := .packageTarget p t`.
#[lean_obj::lean_export("Lake.BuildKey.customTarget")]
pub fn custom_target(p: Name, t: Name) -> Obj {
    key(3, [p.into_obj(), t.into_obj()])
}

/// `Lake.BuildKey.moduleFacet m f := .facet (.module m) f`.
#[lean_obj::lean_export("Lake.BuildKey.moduleFacet")]
pub fn module_facet(m: Name, f: Name) -> Obj {
    key(4, [key(0, [m.into_obj()]), f.into_obj()])
}

/// `Lake.BuildKey.packageFacet p f := .facet (.package p) f`.
#[lean_obj::lean_export("Lake.BuildKey.packageFacet")]
pub fn package_facet(p: Name, f: Name) -> Obj {
    key(4, [key(1, [p.into_obj()]), f.into_obj()])
}

/// `Lake.BuildKey.packageModuleFacet p m f := .facet (.packageModule p m) f`.
#[lean_obj::lean_export("Lake.BuildKey.packageModuleFacet")]
pub fn package_module_facet(p: Name, m: Name, f: Name) -> Obj {
    key(4, [key(2, [p.into_obj(), m.into_obj()]), f.into_obj()])
}

/// `Lake.BuildKey.targetFacet p t f := .facet (.packageTarget p t) f`.
#[lean_obj::lean_export("Lake.BuildKey.targetFacet")]
pub fn target_facet(p: Name, t: Name, f: Name) -> Obj {
    key(4, [key(3, [p.into_obj(), t.into_obj()]), f.into_obj()])
}

/// `Lake.PartialBuildKey.mk key := key`.
#[lean_obj::lean_export("Lake.PartialBuildKey.mk", boxed)]
pub fn partial_mk(k: &Obj) -> Obj {
    k.clone()
}

// ---- Printing and parsing -------------------------------------------------------------------------

/// `toString n` for a name: `Name.toString n` (escaped).
pub(crate) fn name_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_string()
}

/// `Name.getPrefix`: the name without its last component (`anonymous` stays).
fn prefix(n: &Name) -> Name {
    match n.view() {
        NameView::Anonymous => Name::anonymous(),
        NameView::Str { pre, .. } | NameView::Num { pre, .. } => pre.clone(),
    }
}

/// `BuildKey.toString` (`simple := false`) or `toSimpleString` (`simple := true`).
fn key_string(k: &Obj, simple: bool) -> String {
    let (t, a, b) = parts(k);
    match t {
        0 if simple => name_string(name(a)),
        0 => format!("+{}", name_string(name(a))),
        1 if simple => name_string(&prefix(name(a))),
        1 => format!("@{}", name_string(&prefix(name(a)))),
        2 if simple => format!(
            "{}/{}",
            name_string(&prefix(name(a))),
            name_string(second(b))
        ),
        2 => format!(
            "{}/+{}",
            name_string(&prefix(name(a))),
            name_string(second(b))
        ),
        3 => format!(
            "{}/{}",
            name_string(&prefix(name(a))),
            name_string(second(b))
        ),
        _ => {
            let f = crate::util::name::erase_head(second(b).clone());
            format!("{}:{}", key_string(a, simple), name_string(&f))
        }
    }
}

/// `Lake.BuildKey.toString`: `+m`, `@p`, `p/+m`, `p/t`, `target:facet` (package names without
/// their last component, facets without their first).
#[lean_obj::lean_export("Lake.BuildKey.toString")]
pub fn to_string_port(k: Obj) -> LString {
    LString::new(&key_string(&k, false))
}

/// `Lake.BuildKey.toSimpleString`: as `toString`, without the `+` and `@` markers.
#[lean_obj::lean_export("Lake.BuildKey.toSimpleString")]
pub fn to_simple_string(k: Obj) -> LString {
    LString::new(&key_string(&k, true))
}

/// `PartialBuildKey.toString`'s `getPkgName`: `anonymous` for `anonymous` and `.num anonymous _`,
/// `p` for `.num p _`, else the name.
fn pkg_name(p: &Name) -> Name {
    match p.view() {
        NameView::Num { pre, .. } => pre.clone(),
        _ => p.clone(),
    }
}

fn is_anonymous(n: &Name) -> bool {
    matches!(n.view(), NameView::Anonymous)
}

/// `PartialBuildKey.toString`.
fn partial_string(k: &Obj) -> String {
    let (t, a, b) = parts(k);
    match t {
        0 => format!("+{}", name_string(name(a))),
        1 => {
            let p = pkg_name(name(a));
            if is_anonymous(&p) {
                String::new()
            } else {
                format!("@{}", name_string(&p))
            }
        }
        2 => {
            let p = pkg_name(name(a));
            if is_anonymous(&p) {
                format!("+{}", name_string(second(b)))
            } else {
                format!("{}/+{}", name_string(&p), name_string(second(b)))
            }
        }
        3 => {
            let p = pkg_name(name(a));
            if is_anonymous(&p) {
                name_string(second(b))
            } else {
                format!("{}/{}", name_string(&p), name_string(second(b)))
            }
        }
        _ => {
            let f = second(b);
            if is_anonymous(f) {
                partial_string(a)
            } else {
                format!("{}:{}", partial_string(a), name_string(f))
            }
        }
    }
}

/// `Lake.PartialBuildKey.toString`.
#[lean_obj::lean_export("Lake.PartialBuildKey.toString")]
pub fn partial_to_string(k: Obj) -> LString {
    LString::new(&partial_string(&k))
}

/// `stringToLegalOrSimpleName` of a slice.
fn legal(s: &str) -> Name {
    crate::util::name::string_to_legal_or_simple_name(LString::new(s))
}

/// `PartialBuildKey.parse`'s `parsePackageTarget pkg target`.
fn parse_package_target(pkg: Name, target: &str) -> Result<Obj, String> {
    if target.is_empty() {
        Err(
            "ill-formed target: default package targets are not supported in partial build keys"
                .into(),
        )
    } else if let Some(m) = target.strip_prefix('+') {
        Ok(key(2, [pkg.into_obj(), legal(m).into_obj()]))
    } else {
        Ok(key(3, [pkg.into_obj(), legal(target).into_obj()]))
    }
}

/// `PartialBuildKey.parse`'s `parseTarget`.
fn parse_target(s: &str) -> Result<Obj, String> {
    let parts: Vec<&str> = s.split('/').collect();
    match parts.as_slice() {
        [target] => {
            if target.is_empty() {
                return Ok(key(1, [Name::anonymous().into_obj()]));
            }
            if let Some(pkg) = target.strip_prefix('@') {
                let p = if pkg.is_empty() {
                    Name::anonymous()
                } else {
                    legal(pkg)
                };
                return Ok(key(1, [p.into_obj()]));
            }
            if let Some(m) = target.strip_prefix('+') {
                if m.is_empty() {
                    return Err("ill-formed target: expected module name after '+'".into());
                }
                return Ok(key(0, [legal(m).into_obj()]));
            }
            parse_package_target(Name::anonymous(), target)
        }
        [pkg, target] => {
            let pkg = pkg.strip_prefix('@').unwrap_or(pkg);
            let p = if pkg.is_empty() {
                Name::anonymous()
            } else {
                legal(pkg)
            };
            parse_package_target(p, target)
        }
        _ => Err("ill-formed target: too many '/'".into()),
    }
}

/// `Lake.PartialBuildKey.parse s`: a target, then `:`-separated facets.
#[lean_obj::lean_export("Lake.PartialBuildKey.parse")]
pub fn parse(s: LString) -> Except<LString, Obj> {
    let s = s.as_str();
    let r = (|| {
        if s.is_empty() {
            return Err("ill-formed target: empty string".to_string());
        }
        let mut parts = s.split(':');
        let mut target = parse_target(parts.next().unwrap_or(""))?;
        for facet in parts {
            if facet.is_empty() {
                return Err("ill-formed target: empty facet".to_string());
            }
            target = key(4, [target, legal(facet).into_obj()]);
        }
        Ok(target)
    })();
    match r {
        Ok(k) => Except::ok(k),
        Err(e) => Except::error(LString::new(&e)),
    }
}

/// `_private.Lake.Build.Key.0.Lake.PartialBuildKey.parse.parseTarget s`.
#[lean_obj::lean_export("_private.Lake.Build.Key.0.Lake.PartialBuildKey.parse.parseTarget")]
pub fn parse_target_port(s: LString) -> Except<LString, Obj> {
    match parse_target(s.as_str()) {
        Ok(k) => Except::ok(k),
        Err(e) => Except::error(LString::new(&e)),
    }
}

/// `_private.Lake.Build.Key.0.Lake.PartialBuildKey.toString.getPkgName p`: a package's base
/// name from its key name.
#[lean_obj::lean_export(
    "_private.Lake.Build.Key.0.Lake.PartialBuildKey.toString.getPkgName",
    boxed
)]
pub fn get_pkg_name_port(p: &Name) -> Name {
    pkg_name(p)
}

/// The text of a string slice.
fn slice_text(s: &lean_types::init::data::string::defs::Slice) -> String {
    use lean_types::init::data::string::defs::{SliceView, StringPosApi};
    let SliceView {
        str,
        start_inclusive,
        end_exclusive,
        ..
    } = s.view();
    let byte = |p: &lean_types::init::prelude::PosRaw| {
        lean_obj::Nat::cast_ref(p.as_obj()).to_u64().unwrap_or(0) as usize
    };
    let (b, e) = (byte(start_inclusive.offset()), byte(end_exclusive.offset()));
    str.as_str().get(b..e).unwrap_or("").to_owned()
}

/// `_private.Lake.Build.Key.0.Lake.PartialBuildKey.parse.parsePackageTarget pkg target`.
#[lean_obj::lean_export(
    "_private.Lake.Build.Key.0.Lake.PartialBuildKey.parse.parsePackageTarget",
    boxed
)]
pub fn parse_package_target_port(
    pkg: Name,
    target: &lean_types::init::data::string::defs::Slice,
) -> Except<LString, Obj> {
    match parse_package_target(pkg, &slice_text(target)) {
        Ok(k) => Except::ok(k),
        Err(e) => Except::error(LString::new(&e)),
    }
}
