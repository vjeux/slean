//! Port of Lake's `Lake.Config.Glob` (`src/lake/Lake/Config/Glob.lean`): module globs.
//! `forEachModuleIn` (monadic, over a closure) and the derived instances are the original's. Lake
//! code is not under a heartbeat budget.
//!
//! `Glob`: 0 `one n`, 1 `submodules n`, 2 `andSubmodules n`.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameView};

/// A glob's constructor index and name.
fn parts(g: &Obj) -> (u8, &Name) {
    let c = g.ctor().expect("a Glob is a constructor");
    (c.tag(), Name::cast_ref(c.field(0)))
}

/// `Lake.Glob.toString`: the name (escaped), then `.+` or `.*`.
pub fn to_string_port(g: Obj) -> LString {
    let (t, n) = parts(&g);
    let s = lean_calls::init::data::to_string::name::to_string(n.clone(), true);
    LString::new(&format!(
        "{}{}",
        s.as_str(),
        match t {
            0 => "",
            1 => ".+",
            _ => ".*",
        }
    ))
}

/// `Name`'s `==`: the same components.
pub fn name_eq(a: &Name, b: &Name) -> bool {
    if a.ptr_eq(b) {
        return true;
    }
    match (a.view(), b.view()) {
        (NameView::Anonymous, NameView::Anonymous) => true,
        (NameView::Str { pre: pa, str: x }, NameView::Str { pre: pb, str: y }) => {
            x.as_bytes() == y.as_bytes() && name_eq(pa, pb)
        }
        (NameView::Num { pre: pa, i: x }, NameView::Num { pre: pb, i: y }) => {
            x == y && name_eq(pa, pb)
        }
        _ => false,
    }
}

/// `Name.isPrefixOf p n`: `p` is `n` or one of its prefixes.
pub fn is_prefix_of(p: &Name, n: &Name) -> bool {
    match n.view() {
        NameView::Anonymous => matches!(p.view(), NameView::Anonymous),
        NameView::Str { pre, .. } | NameView::Num { pre, .. } => {
            name_eq(p, n) || is_prefix_of(p, pre)
        }
    }
}

/// `Lake.Glob.matches m self`.
pub fn matches(m: &Name, g: &Obj) -> bool {
    let (t, n) = parts(g);
    match t {
        0 => name_eq(n, m),
        1 => is_prefix_of(n, m) && !name_eq(n, m),
        _ => is_prefix_of(n, m),
    }
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn to_string_pap() -> lean_obj::closure::Closure = "l_Lake_Glob_toString" / 1;
    pap fn singleton_pap(alpha: Obj) -> lean_obj::closure::Closure = "l_Array_singleton" / 2;
    pap fn coe_name_pap() -> lean_obj::closure::Closure = "l_Lake_instCoeNameGlob___lam__0" / 1;
    pap fn repr_glob_pap() -> lean_obj::closure::Closure = "l_Lake_instReprGlob_repr___boxed" / 2;
}

/// `Lake.Glob.instToString`: `⟨Glob.toString⟩`.
pub fn glob_inst_to_string() -> Obj {
    to_string_pap().into_obj()
}

/// `Lake.instCoeGlobArray`: `⟨Array.singleton⟩`.
pub fn inst_coe_glob_array() -> Obj {
    // The erased type argument.
    singleton_pap(Obj::boxed(0)).into_obj()
}

/// `Lake.instCoeNameGlob`: `⟨Glob.one⟩`.
pub fn inst_coe_name_glob() -> Obj {
    coe_name_pap().into_obj()
}

/// `Lake.instReprGlob` (derived).
pub fn inst_repr_glob() -> Obj {
    repr_glob_pap().into_obj()
}

/// `Lake.instInhabitedGlob.default` and `Lake.instInhabitedGlob`: the derived
/// `.one .anonymous`.
pub fn inst_inhabited_glob() -> Obj {
    Obj::new_ctor(0, [Obj::boxed(0)], 0).finish()
}

/// `Lake.instCoeNameGlob._lam_0`: `Glob.one`.
pub fn inst_coe_name_glob_lam_0(n: Obj) -> Obj {
    Obj::new_ctor(0, [n], 0).finish()
}
