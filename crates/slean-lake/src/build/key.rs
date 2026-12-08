//! Port of Lake's `Lake.Build.Key` (`src/lake/Lake/Build/Key.lean`): build keys, partial build
//! keys and their parser, printing, ordering and derived instances.
//!
//! `BuildKey` constructors: 0 `module m`, 1 `package p`, 2 `packageModule p m`,
//! 3 `packageTarget p t`, 4 `facet target f`. Lake code is not under a heartbeat budget.

use super::trace::{Obj, append, ctor1, mk_str, nest_group, text};
use slean_leanobj::crosscheck::Shape;
use slean_leanobj::port;
use slean_leanobj::statics::SyncPtr;
use slean_rt::lean::*;
use std::cmp::Ordering;

const MODULE: &str = "Lake.Build.Key";

unsafe extern "C" {
    fn l_Lean_Name_toString(n: Obj, escape: u8) -> Obj;
    fn l_Lean_Name_getPrefix(n: Obj) -> Obj;
    fn l_Lean_Name_reprPrec(n: Obj, prec: Obj) -> Obj;
    fn l_Repr_addAppParen(f: Obj, prec: Obj) -> Obj;
    fn l_Lake_Name_eraseHead(n: Obj) -> Obj;
    fn l_Lake_stringToLegalOrSimpleName(s: Obj) -> Obj;
    fn lean_name_eq(a: Obj, b: Obj) -> u8;
}

unsafe fn key(tag: u32, a: Obj, b: Option<Obj>) -> Obj {
    unsafe {
        let n = if b.is_some() { 2 } else { 1 };
        let k = lean_alloc_ctor(tag, n, 0);
        lean_ctor_set(k, 0, a);
        if let Some(b) = b {
            lean_ctor_set(k, 1, b);
        }
        k
    }
}

// ---- Names -------------------------------------------------------------------------------------

/// `Name.hash`: the cached hash (1723 for `anonymous`).
unsafe fn name_hash(n: Obj) -> u64 {
    unsafe {
        if lean_is_scalar(n) {
            1723
        } else {
            lean_ctor_get_uint64(n, 2 * std::mem::size_of::<*const u8>() as u32)
        }
    }
}

/// `Name.quickCmp` (its implementation `quickCmpImpl`: pointer equality, then hashes, then
/// `quickCmpAux`).
unsafe fn name_quick_cmp(a: Obj, b: Obj) -> Ordering {
    unsafe {
        if a == b {
            return Ordering::Equal;
        }
        match name_hash(a).cmp(&name_hash(b)) {
            Ordering::Equal => name_quick_cmp_aux(a, b),
            o => o,
        }
    }
}

unsafe fn name_quick_cmp_aux(a: Obj, b: Obj) -> Ordering {
    unsafe {
        match (lean_is_scalar(a), lean_is_scalar(b)) {
            (true, true) => return Ordering::Equal,
            (true, false) => return Ordering::Less,
            (false, true) => return Ordering::Greater,
            _ => {}
        }
        let (fa, fb) = (lean_ctor_get(a, 1), lean_ctor_get(b, 1));
        let o = match (lean_obj_tag(a), lean_obj_tag(b)) {
            (2, 2) => {
                if lean_nat_dec_eq(fa, fb) != 0 {
                    Ordering::Equal
                } else if lean_nat_dec_lt(fa, fb) != 0 {
                    Ordering::Less
                } else {
                    Ordering::Greater
                }
            }
            (2, _) => return Ordering::Less,
            (_, 2) => return Ordering::Greater,
            _ => super::trace::bytes(fa).cmp(super::trace::bytes(fb)),
        };
        match o {
            Ordering::Equal => name_quick_cmp_aux(lean_ctor_get(a, 0), lean_ctor_get(b, 0)),
            o => o,
        }
    }
}

/// `toString n` (`Name.toString n`, escaped) of a borrowed name, as bytes.
unsafe fn name_str(n: Obj) -> Vec<u8> {
    unsafe {
        lean_inc(n);
        let s = l_Lean_Name_toString(n, 1);
        let v = super::trace::bytes(s).to_vec();
        lean_dec(s);
        v
    }
}

/// `toString n.getPrefix` of a borrowed name.
unsafe fn prefix_str(n: Obj) -> Vec<u8> {
    unsafe {
        let p = l_Lean_Name_getPrefix(n);
        let v = name_str(p);
        lean_dec(p);
        v
    }
}

// ---- BuildKey ----------------------------------------------------------------------------------

/// `BuildKey.toString` (`simple := false`) or `toSimpleString` (`simple := true`) of a borrowed key.
unsafe fn key_string(k: Obj, simple: bool) -> Vec<u8> {
    unsafe {
        let (a, b) = (lean_ctor_get(k, 0), || lean_ctor_get(k, 1));
        let cat = |parts: &[&[u8]]| parts.concat();
        match lean_obj_tag(k) {
            0 => cat(&[if simple { b"" } else { b"+" }, &name_str(a)]),
            1 => cat(&[if simple { b"" } else { b"@" }, &prefix_str(a)]),
            2 => cat(&[
                &prefix_str(a),
                if simple { b"/" } else { b"/+" },
                &name_str(b()),
            ]),
            3 => cat(&[&prefix_str(a), b"/", &name_str(b())]),
            _ => {
                let f = b();
                lean_inc(f);
                let e = l_Lake_Name_eraseHead(f);
                let s = cat(&[&key_string(a, simple), b":", &name_str(e)]);
                lean_dec(e);
                s
            }
        }
    }
}

macro_rules! string_fn {
    ($sym:ident, $name:literal, $simple:expr) => {
        /// # Safety
        /// Called by Lean with an owned key.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $sym(k: Obj) -> Obj {
            type F = unsafe extern "C" fn(Obj) -> Obj;
            if !port::enabled(MODULE) {
                return unsafe { port::original::<F>(stringify!($sym))(k) };
            }
            port::object(
                MODULE,
                $name,
                Shape::Full,
                &[k],
                || unsafe {
                    let s = mk_str(&key_string(k, $simple));
                    lean_dec(k);
                    s
                },
                || unsafe { port::original::<F>(stringify!($sym))(k) },
            )
        }
    };
}

string_fn!(l_Lake_BuildKey_toString, "Lake.BuildKey.toString", false);
string_fn!(
    l_Lake_BuildKey_toSimpleString,
    "Lake.BuildKey.toSimpleString",
    true
);

/// `BuildKey.quickCmp` on borrowed keys, as in Lake's source.
unsafe fn quick_cmp(k: Obj, k2: Obj) -> Ordering {
    unsafe {
        let (t, t2) = (lean_obj_tag(k), lean_obj_tag(k2));
        let f = |o: Obj, i| lean_ctor_get(o, i);
        match t {
            0 => match t2 {
                0 => name_quick_cmp(f(k, 0), f(k2, 0)),
                _ => Ordering::Less,
            },
            1 => match t2 {
                0 => Ordering::Greater,
                1 => name_quick_cmp(f(k, 0), f(k2, 0)),
                _ => Ordering::Less,
            },
            2 => match t2 {
                4 | 3 => Ordering::Less,
                2 => match name_quick_cmp(f(k, 1), f(k2, 1)) {
                    Ordering::Equal => name_quick_cmp(f(k, 0), f(k2, 0)),
                    o => o,
                },
                _ => Ordering::Greater,
            },
            3 => match t2 {
                4 => Ordering::Less,
                3 => match name_quick_cmp(f(k, 0), f(k2, 0)) {
                    Ordering::Equal => name_quick_cmp(f(k, 1), f(k2, 1)),
                    o => o,
                },
                _ => Ordering::Greater,
            },
            _ => match t2 {
                4 => match quick_cmp(f(k, 0), f(k2, 0)) {
                    Ordering::Equal => name_quick_cmp(f(k, 1), f(k2, 1)),
                    o => o,
                },
                _ => Ordering::Greater,
            },
        }
    }
}

fn ordering_u8(o: Ordering) -> u8 {
    match o {
        Ordering::Less => 0,
        Ordering::Equal => 1,
        Ordering::Greater => 2,
    }
}

/// # Safety
/// Called by Lean with borrowed keys.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_quickCmp(k: Obj, k2: Obj) -> u8 {
    type F = unsafe extern "C" fn(Obj, Obj) -> u8;
    const SYM: &str = "l_Lake_BuildKey_quickCmp";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F>(SYM)(k, k2) };
    }
    port::scalar(
        MODULE,
        "Lake.BuildKey.quickCmp",
        &[],
        || ordering_u8(unsafe { quick_cmp(k, k2) }),
        || unsafe { port::original::<F>(SYM)(k, k2) },
    )
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_quickCmp___boxed(k: Obj, k2: Obj) -> Obj {
    unsafe {
        let r = l_Lake_BuildKey_quickCmp(k, k2);
        lean_dec(k);
        lean_dec(k2);
        lean_box(r as usize)
    }
}

/// The derived `DecidableEq`: same constructor, equal fields.
unsafe fn dec_eq(a: Obj, b: Obj) -> bool {
    unsafe {
        let t = lean_obj_tag(a);
        if t != lean_obj_tag(b) {
            return false;
        }
        let f = |o: Obj, i| lean_ctor_get(o, i);
        match t {
            0 | 1 => lean_name_eq(f(a, 0), f(b, 0)) != 0,
            2 | 3 => lean_name_eq(f(a, 0), f(b, 0)) != 0 && lean_name_eq(f(a, 1), f(b, 1)) != 0,
            _ => dec_eq(f(a, 0), f(b, 0)) && lean_name_eq(f(a, 1), f(b, 1)) != 0,
        }
    }
}

macro_rules! eq_fn {
    ($sym:ident, $boxed:ident, $name:literal) => {
        /// # Safety
        /// Called by Lean with borrowed keys.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $sym(a: Obj, b: Obj) -> u8 {
            type F = unsafe extern "C" fn(Obj, Obj) -> u8;
            if !port::enabled(MODULE) {
                return unsafe { port::original::<F>(stringify!($sym))(a, b) };
            }
            port::scalar(
                MODULE,
                $name,
                &[],
                || unsafe { dec_eq(a, b) as u8 },
                || unsafe { port::original::<F>(stringify!($sym))(a, b) },
            )
        }

        /// # Safety
        /// The boxed calling convention.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $boxed(a: Obj, b: Obj) -> Obj {
            unsafe {
                let r = $sym(a, b);
                lean_dec(a);
                lean_dec(b);
                lean_box(r as usize)
            }
        }
    };
}

eq_fn!(
    l_Lake_instDecidableEqBuildKey_decEq,
    l_Lake_instDecidableEqBuildKey_decEq___boxed,
    "Lake.instDecidableEqBuildKey.decEq"
);
eq_fn!(
    l_Lake_instDecidableEqBuildKey,
    l_Lake_instDecidableEqBuildKey___boxed,
    "Lake.instDecidableEqBuildKey"
);

/// The derived `Hashable`: `mixHash` of the constructor index and each field's hash, in order.
unsafe fn hash(k: Obj) -> u64 {
    unsafe {
        let mix = super::trace::mix;
        let t = lean_obj_tag(k);
        let h = t as u64;
        let f = |i| lean_ctor_get(k, i);
        match t {
            0 | 1 => mix(h, name_hash(f(0))),
            2 | 3 => mix(mix(h, name_hash(f(0))), name_hash(f(1))),
            _ => mix(mix(h, hash(f(0))), name_hash(f(1))),
        }
    }
}

/// # Safety
/// Called by Lean with a borrowed key.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instHashableBuildKey_hash(k: Obj) -> u64 {
    type F = unsafe extern "C" fn(Obj) -> u64;
    const SYM: &str = "l_Lake_instHashableBuildKey_hash";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F>(SYM)(k) };
    }
    port::scalar(
        MODULE,
        "Lake.instHashableBuildKey.hash",
        &[],
        || unsafe { hash(k) },
        || unsafe { port::original::<F>(SYM)(k) },
    )
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instHashableBuildKey_hash___boxed(k: Obj) -> Obj {
    unsafe {
        let r = l_Lake_instHashableBuildKey_hash(k);
        lean_dec(k);
        lean_box_uint64(r)
    }
}

/// The derived `Repr` of an owned key at precedence `prec` (borrowed):
/// `Repr.addAppParen (group (nest 2 ("Lake.BuildKey.<ctor>" ++ line ++ arg ++ …))) prec`, each
/// argument at `max_prec`.
unsafe fn repr(k: Obj, prec: Obj) -> Obj {
    unsafe {
        const NAMES: [&str; 5] = [
            "Lake.BuildKey.module",
            "Lake.BuildKey.package",
            "Lake.BuildKey.packageModule",
            "Lake.BuildKey.packageTarget",
            "Lake.BuildKey.facet",
        ];
        let t = lean_obj_tag(k) as usize;
        let max_prec = lean_box(1024);
        let arg = |i: u32| -> Obj {
            let v = lean_ctor_get(k, i);
            lean_inc(v);
            if t == 4 && i == 0 {
                repr(v, max_prec)
            } else {
                l_Lean_Name_reprPrec(v, max_prec)
            }
        };
        let mut body = text(NAMES[t]);
        for i in 0..if t <= 1 { 1 } else { 2 } {
            body = append(append(body, lean_box(1)), arg(i));
        }
        lean_dec(k);
        // `Format.group (Format.nest 2 body)`.
        l_Repr_addAppParen(nest_group(2, body), prec)
    }
}

/// # Safety
/// Called by Lean with an owned key and a borrowed precedence.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instReprBuildKey_repr(k: Obj, prec: Obj) -> Obj {
    unsafe { repr(k, prec) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_instReprBuildKey_repr___boxed(k: Obj, prec: Obj) -> Obj {
    unsafe {
        let r = repr(k, prec);
        lean_dec(prec);
        r
    }
}

// ---- Constructors, eliminators -----------------------------------------------------------------

/// `customTarget p t := .packageTarget p t`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_customTarget(p: Obj, t: Obj) -> Obj {
    unsafe { key(3, p, Some(t)) }
}

/// `moduleFacet m f := .facet (.module m) f`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_moduleFacet(m: Obj, f: Obj) -> Obj {
    unsafe { key(4, key(0, m, None), Some(f)) }
}

/// `packageFacet p f := .facet (.package p) f`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_packageFacet(p: Obj, f: Obj) -> Obj {
    unsafe { key(4, key(1, p, None), Some(f)) }
}

/// `packageModuleFacet p m f := .facet (.packageModule p m) f`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_packageModuleFacet(p: Obj, m: Obj, f: Obj) -> Obj {
    unsafe { key(4, key(2, p, Some(m)), Some(f)) }
}

/// `targetFacet p t f := .facet (.packageTarget p t) f`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_targetFacet(p: Obj, t: Obj, f: Obj) -> Obj {
    unsafe { key(4, key(3, p, Some(t)), Some(f)) }
}

/// `ctorIdx`: the constructor's index (borrowed key).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_ctorIdx___impl(k: Obj) -> Obj {
    unsafe { lean_box(lean_obj_tag(k) as usize) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_ctorIdx___impl___boxed(k: Obj) -> Obj {
    unsafe {
        let r = l_Lake_BuildKey_ctorIdx___impl(k);
        lean_dec(k);
        r
    }
}

/// The eliminators (`ctorElim`, `<ctor>.elim`): the minor premise applied to the key's fields;
/// consumes the key and the premise.
unsafe fn elim(k: Obj, minor: Obj) -> Obj {
    unsafe {
        let a = lean_ctor_get(k, 0);
        lean_inc(a);
        let r = if lean_obj_tag(k) <= 1 {
            lean_dec(k);
            lean_apply_1(minor, a)
        } else {
            let b = lean_ctor_get(k, 1);
            lean_inc(b);
            lean_dec(k);
            lean_apply_2(minor, a, b)
        };
        r
    }
}

macro_rules! elims {
    ($(($red:ident, $full:ident)),* $(,)?) => {
        $(
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $red(k: Obj, minor: Obj) -> Obj {
                unsafe { elim(k, minor) }
            }
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $full(_motive: Obj, k: Obj, _h: Obj, minor: Obj) -> Obj {
                unsafe { elim(k, minor) }
            }
        )*
        fn elim_entry_points() -> Vec<*const ()> {
            vec![$($red as *const (), $full as *const ()),*]
        }
    };
}

elims!(
    (
        l_Lake_BuildKey_module_elim___redArg,
        l_Lake_BuildKey_module_elim
    ),
    (
        l_Lake_BuildKey_package_elim___redArg,
        l_Lake_BuildKey_package_elim
    ),
    (
        l_Lake_BuildKey_packageModule_elim___redArg,
        l_Lake_BuildKey_packageModule_elim
    ),
    (
        l_Lake_BuildKey_packageTarget_elim___redArg,
        l_Lake_BuildKey_packageTarget_elim
    ),
    (
        l_Lake_BuildKey_facet_elim___redArg,
        l_Lake_BuildKey_facet_elim
    ),
);

#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_ctorElim___redArg(k: Obj, minor: Obj) -> Obj {
    unsafe { elim(k, minor) }
}

/// `ctorElim (ctorIdx : @& Nat) (t) (h) (k)`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_ctorElim(
    _motive: Obj,
    _idx: Obj,
    k: Obj,
    _h: Obj,
    minor: Obj,
) -> Obj {
    unsafe { elim(k, minor) }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_BuildKey_ctorElim___boxed(
    m: Obj,
    idx: Obj,
    k: Obj,
    h: Obj,
    minor: Obj,
) -> Obj {
    unsafe {
        let r = l_Lake_BuildKey_ctorElim(m, idx, k, h, minor);
        lean_dec(idx);
        r
    }
}

// ---- PartialBuildKey ---------------------------------------------------------------------------

/// `PartialBuildKey.mk (key : @& BuildKey) := key`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_PartialBuildKey_mk(k: Obj) -> Obj {
    unsafe {
        lean_inc(k);
        k
    }
}

/// # Safety
/// The boxed calling convention.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_PartialBuildKey_mk___boxed(k: Obj) -> Obj {
    k
}

/// `stringToLegalOrSimpleName` of bytes.
unsafe fn legal_name(s: &[u8]) -> Obj {
    unsafe { l_Lake_stringToLegalOrSimpleName(mk_str(s)) }
}

/// `PartialBuildKey.parse`'s `parsePackageTarget pkg target` (`pkg` owned).
unsafe fn parse_package_target(pkg: Obj, target: &[u8]) -> Result<Obj, &'static str> {
    unsafe {
        if target.is_empty() {
            lean_dec(pkg);
            return Err(
                "ill-formed target: default package targets are not supported in partial build keys",
            );
        }
        Ok(match target.strip_prefix(b"+") {
            Some(m) => key(2, pkg, Some(legal_name(m))),
            None => key(3, pkg, Some(legal_name(target))),
        })
    }
}

/// `PartialBuildKey.parse`'s `parseTarget`.
unsafe fn parse_target(s: &[u8]) -> Result<Obj, &'static str> {
    unsafe {
        let parts: Vec<&[u8]> = s.split(|&c| c == b'/').collect();
        match parts.as_slice() {
            [target] => {
                if target.is_empty() {
                    return Ok(key(1, lean_box(0), None));
                }
                if let Some(pkg) = target.strip_prefix(b"@") {
                    return Ok(if pkg.is_empty() {
                        key(1, lean_box(0), None)
                    } else {
                        key(1, legal_name(pkg), None)
                    });
                }
                if let Some(m) = target.strip_prefix(b"+") {
                    return if m.is_empty() {
                        Err("ill-formed target: expected module name after '+'")
                    } else {
                        Ok(key(0, legal_name(m), None))
                    };
                }
                parse_package_target(lean_box(0), target)
            }
            [pkg, target] => {
                let pkg = pkg.strip_prefix(b"@").unwrap_or(pkg);
                if pkg.is_empty() {
                    parse_package_target(lean_box(0), target)
                } else {
                    parse_package_target(legal_name(pkg), target)
                }
            }
            _ => Err("ill-formed target: too many '/'"),
        }
    }
}

/// `PartialBuildKey.parse (s : String) : Except String PartialBuildKey`.
unsafe fn parse(s: &[u8]) -> Obj {
    unsafe {
        let err = |m: &str| ctor1(0, mk_str(m.as_bytes()));
        if s.is_empty() {
            return err("ill-formed target: empty string");
        }
        let mut parts = s.split(|&c| c == b':');
        let mut k = match parse_target(parts.next().unwrap_or_default()) {
            Ok(k) => k,
            Err(e) => return err(e),
        };
        for facet in parts {
            if facet.is_empty() {
                lean_dec(k);
                return err("ill-formed target: empty facet");
            }
            k = key(4, k, Some(legal_name(facet)));
        }
        ctor1(1, k)
    }
}

/// # Safety
/// Called by Lean with an owned string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_PartialBuildKey_parse(s: Obj) -> Obj {
    type F = unsafe extern "C" fn(Obj) -> Obj;
    const SYM: &str = "l_Lake_PartialBuildKey_parse";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F>(SYM)(s) };
    }
    port::object(
        MODULE,
        "Lake.PartialBuildKey.parse",
        Shape::Full,
        &[s],
        || unsafe {
            let r = parse(super::trace::bytes(s));
            lean_dec(s);
            r
        },
        || unsafe { port::original::<F>(SYM)(s) },
    )
}

/// `PartialBuildKey.toString`'s `getPkgName`: a package's base name (`anonymous` for
/// `anonymous` or `.num anonymous _`; `p` for `.num p _`; else the name).
unsafe fn pkg_name(p: Obj) -> Obj {
    unsafe {
        if !lean_is_scalar(p) && lean_obj_tag(p) == 2 {
            lean_ctor_get(p, 0)
        } else {
            p
        }
    }
}

/// `PartialBuildKey.toString` of a borrowed key.
unsafe fn partial_string(k: Obj) -> Vec<u8> {
    unsafe {
        let a = lean_ctor_get(k, 0);
        match lean_obj_tag(k) {
            0 => [b"+".as_slice(), &name_str(a)].concat(),
            1 => {
                let p = pkg_name(a);
                if lean_is_scalar(p) {
                    Vec::new()
                } else {
                    [b"@".as_slice(), &name_str(p)].concat()
                }
            }
            2 | 3 => {
                let p = pkg_name(a);
                let t = name_str(lean_ctor_get(k, 1));
                let sep: &[u8] = if lean_obj_tag(k) == 2 { b"/+" } else { b"/" };
                if lean_is_scalar(p) {
                    if lean_obj_tag(k) == 2 {
                        [b"+".as_slice(), &t].concat()
                    } else {
                        t
                    }
                } else {
                    [name_str(p).as_slice(), sep, &t].concat()
                }
            }
            _ => {
                let f = lean_ctor_get(k, 1);
                if lean_is_scalar(f) {
                    partial_string(a)
                } else {
                    [partial_string(a).as_slice(), b":", &name_str(f)].concat()
                }
            }
        }
    }
}

/// # Safety
/// Called by Lean with an owned key.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn l_Lake_PartialBuildKey_toString(k: Obj) -> Obj {
    type F = unsafe extern "C" fn(Obj) -> Obj;
    const SYM: &str = "l_Lake_PartialBuildKey_toString";
    if !port::enabled(MODULE) {
        return unsafe { port::original::<F>(SYM)(k) };
    }
    port::object(
        MODULE,
        "Lake.PartialBuildKey.toString",
        Shape::Full,
        &[k],
        || unsafe {
            let s = mk_str(&partial_string(k));
            lean_dec(k);
            s
        },
        || unsafe { port::original::<F>(SYM)(k) },
    )
}

// ---- Instances (static objects of the compiled module) and initializers -------------------------

macro_rules! aliases {
    ($($name:ident),* $(,)?) => {
        $(
            #[unsafe(no_mangle)]
            pub static mut $name: SyncPtr = SyncPtr::boxed(0);
        )*
        fn alias_addresses() -> Vec<*const ()> {
            vec![$(&raw const $name as *const ()),*]
        }
    };
}

aliases!(
    l_Lake_instInhabitedBuildKey_default,
    l_Lake_instInhabitedBuildKey,
    l_Lake_instReprBuildKey,
    l_Lake_instHashableBuildKey,
    l_Lake_PartialBuildKey_instCoeBuildKey,
    l_Lake_PartialBuildKey_instRepr___private__1,
    l_Lake_PartialBuildKey_instRepr,
    l_Lake_PartialBuildKey_instInhabited,
    l_Lake_PartialBuildKey_instToString,
    l_Lake_BuildKey_instToString,
);

slean_leanobj::module_init! {
    module: MODULE,
    names: runtime_initialize_Lake_Build_Key, meta_initialize_Lake_Build_Key, initialize_Lake_Build_Key;
    imports: [
        Init_Data_Order: runtime_initialize_Init_Data_Order, initialize_Init_Data_Order,
        Lake_Util_Name: runtime_initialize_Lake_Util_Name, initialize_Lake_Util_Name,
        Init_Data_String_Search: runtime_initialize_Init_Data_String_Search, initialize_Init_Data_String_Search,
        Init_Data_Iterators_Consumers: runtime_initialize_Init_Data_Iterators_Consumers, initialize_Init_Data_Iterators_Consumers,
    ];
    globals: [];
    aliases: [
        l_Lake_instInhabitedBuildKey_default,
        l_Lake_instInhabitedBuildKey,
        l_Lake_instReprBuildKey,
        l_Lake_instHashableBuildKey,
        l_Lake_PartialBuildKey_instCoeBuildKey,
        l_Lake_PartialBuildKey_instRepr___private__1,
        l_Lake_PartialBuildKey_instRepr,
        l_Lake_PartialBuildKey_instInhabited,
        l_Lake_PartialBuildKey_instToString,
        l_Lake_BuildKey_instToString,
    ];
    runtime: |_| {
        port::without_heartbeat_budget(MODULE);
        None
    };
    meta: |_| None;
}

/// Every entry point of the port, referenced from the binary so the linker keeps them.
pub fn entry_points() -> Vec<*const ()> {
    let mut v = alias_addresses();
    v.extend(elim_entry_points());
    v.extend([
        runtime_initialize_Lake_Build_Key as *const (),
        meta_initialize_Lake_Build_Key as *const (),
        initialize_Lake_Build_Key as *const (),
        l_Lake_BuildKey_toString as *const (),
        l_Lake_BuildKey_toSimpleString as *const (),
        l_Lake_BuildKey_quickCmp as *const (),
        l_Lake_BuildKey_quickCmp___boxed as *const (),
        l_Lake_instDecidableEqBuildKey_decEq as *const (),
        l_Lake_instDecidableEqBuildKey_decEq___boxed as *const (),
        l_Lake_instDecidableEqBuildKey as *const (),
        l_Lake_instDecidableEqBuildKey___boxed as *const (),
        l_Lake_instHashableBuildKey_hash as *const (),
        l_Lake_instHashableBuildKey_hash___boxed as *const (),
        l_Lake_instReprBuildKey_repr as *const (),
        l_Lake_instReprBuildKey_repr___boxed as *const (),
        l_Lake_BuildKey_customTarget as *const (),
        l_Lake_BuildKey_moduleFacet as *const (),
        l_Lake_BuildKey_packageFacet as *const (),
        l_Lake_BuildKey_packageModuleFacet as *const (),
        l_Lake_BuildKey_targetFacet as *const (),
        l_Lake_BuildKey_ctorIdx___impl as *const (),
        l_Lake_BuildKey_ctorIdx___impl___boxed as *const (),
        l_Lake_BuildKey_ctorElim___redArg as *const (),
        l_Lake_BuildKey_ctorElim as *const (),
        l_Lake_BuildKey_ctorElim___boxed as *const (),
        l_Lake_PartialBuildKey_mk as *const (),
        l_Lake_PartialBuildKey_mk___boxed as *const (),
        l_Lake_PartialBuildKey_parse as *const (),
        l_Lake_PartialBuildKey_toString as *const (),
    ]);
    v
}
