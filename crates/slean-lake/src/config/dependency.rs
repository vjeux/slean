//! Port of Lake's `Lake.Config.Dependency` (`src/lake/Lake/Config/Dependency.lean`): a dependency's
//! version and names. The sources and instances are the original's. Lake code is not under a
//! heartbeat budget.
//!
//! `InputVer`: 0 `none`, 1 `git rev`, 2 `ver range` (a `VerRange` holds its string first); a
//! `Dependency` holds `name`, `scope`, `version`, `src?` and `opts` in that order.

#![forbid(unsafe_code)]

use lean_obj::{LString, Obj, Value};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::prelude::{Except, ExceptApi, ExceptView, Name};

fn field(o: &Obj, i: usize) -> &Obj {
    o.ctor().expect("a structure").field(i)
}

/// `Lake.InputVer.parse ver`: `git#<rev>`, or a version range.
#[lean_obj::lean_export("Lake.InputVer.parse")]
pub fn input_ver_parse(ver: LString) -> Except<LString, Obj> {
    if let Some(rev) = ver.as_str().strip_prefix("git#") {
        return Except::ok(Obj::new_ctor(1, [LString::new(rev).into_obj()], 0).finish());
    }
    match crate::util::version::ver_range_parse(ver).view() {
        ExceptView::Ok { a0 } => Except::ok(Obj::new_ctor(2, [a0.clone()], 0).finish()),
        ExceptView::Error { a0 } => Except::error(a0.clone()),
    }
}

/// `Lake.InputVer.toString?`: nothing, `git#rev`, or the range's string.
#[lean_obj::lean_export("Lake.InputVer.toString?")]
pub fn input_ver_to_string_q(v: Obj) -> LOption<LString> {
    match v.ctor().map(|c| c.tag()) {
        Some(1) => LOption::some(LString::new(&format!(
            "git#{}",
            LString::cast_ref(field(&v, 0)).as_str()
        ))),
        Some(_) => LOption::some(LString::cast_ref(field(field(&v, 0), 0)).clone()),
        None => LOption::none(),
    }
}

fn unescaped_name(dep: &Obj) -> LString {
    let name = Name::cast_ref(field(dep, 0)).clone();
    slean_init::core_data::init::data::to_string::name::name_to_string(name, false)
}

/// `Lake.Dependency.dirName`: the name, unescaped.
#[lean_obj::lean_export("Lake.Dependency.dirName")]
pub fn dir_name(dep: Obj) -> LString {
    unescaped_name(&dep)
}

/// `Lake.Dependency.prettyName`: the name, unescaped.
#[lean_obj::lean_export("Lake.Dependency.prettyName")]
pub fn pretty_name(dep: Obj) -> LString {
    unescaped_name(&dep)
}

/// `Lake.Dependency.reservoirName`: the name, unescaped.
#[lean_obj::lean_export("Lake.Dependency.reservoirName")]
pub fn reservoir_name(dep: Obj) -> LString {
    unescaped_name(&dep)
}

/// `Lake.Dependency.fullName`: `scope/prettyName`.
#[lean_obj::lean_export("Lake.Dependency.fullName")]
pub fn full_name(dep: Obj) -> LString {
    LString::new(&format!(
        "{}/{}",
        LString::cast_ref(field(&dep, 1)).as_str(),
        unescaped_name(&dep).as_str()
    ))
}

/// `Lake.Dependency.resolverDescr dep`: `scope/name@version`, without the parts it lacks; how the
/// resolver names the dependency.
#[lean_obj::lean_export("Lake.Dependency.resolverDescr")]
pub fn resolver_descr(dep: Obj) -> LString {
    let name = unescaped_name(&dep);
    let name = match input_ver_to_string_q(field(&dep, 2).clone()).get() {
        Some(v) => format!("{}@{}", name.as_str(), v.as_str()),
        None => name.as_str().to_string(),
    };
    let scope = LString::cast_ref(field(&dep, 1)).as_str();
    if scope.is_empty() {
        LString::new(&name)
    } else {
        LString::new(&format!("{scope}/{name}"))
    }
}

// ----- The module's closed terms, built in Rust (spec 002 FR16).

lean_obj::import! {
    pap fn repr_input_ver_pap() -> lean_obj::closure::Closure = "l_Lake_instReprInputVer_repr___boxed" / 2;
    pap fn repr_dependency_src_pap() -> lean_obj::closure::Closure = "l_Lake_instReprDependencySrc_repr___boxed" / 2;
}

/// `Lake.instReprInputVer` (derived).
pub fn inst_repr_input_ver() -> Obj {
    repr_input_ver_pap().into_obj()
}

/// `Lake.instReprDependencySrc` (derived).
pub fn inst_repr_dependency_src() -> Obj {
    repr_dependency_src_pap().into_obj()
}

/// `Lake.instInhabitedInputVer.default` and `Lake.instInhabitedInputVer`: `.none`.
pub fn inst_inhabited_input_ver() -> Obj {
    Obj::boxed(0)
}

/// `Lake.instInhabitedDependencySrc.default` and `Lake.instInhabitedDependencySrc`: the derived
/// `.path "" false`.
pub fn inst_inhabited_dependency_src() -> Obj {
    Obj::new_ctor(0, [LString::new("").into_obj()], 1)
        .u8(0, 0)
        .finish()
}

/// `Lake.instInhabitedDependency.default` and `Lake.instInhabitedDependency`: the derived
/// `⟨.anonymous, "", .none, none, {}⟩` (name, scope, version, source, options).
pub fn inst_inhabited_dependency() -> Obj {
    // An empty `NameMap` is the tree's `leaf` (constructor 1).
    Obj::new_ctor(
        0,
        [
            Obj::boxed(0),
            LString::new("").into_obj(),
            Obj::boxed(0),
            Obj::boxed(0),
            Obj::boxed(1),
        ],
        0,
    )
    .finish()
}

/// `Lake.instTypeNameDependency` (`deriving TypeName`, and its hygienic `instImpl`).
#[lean_obj::lean_export(
    "Lake.instImpl._@.Lake.Config.Dependency.35947708._hygCtx._hyg.24",
    module = "Lake.Config.Dependency"
)]
#[lean_obj::lean_export("Lake.instTypeNameDependency", module = "Lake.Config.Dependency")]
pub fn inst_type_name_dependency() -> Obj {
    use lean_types::init::prelude::NameApi;
    Name::str(
        Name::str(Name::anonymous(), LString::new("Lake")),
        LString::new("Dependency"),
    )
    .into_obj()
}
