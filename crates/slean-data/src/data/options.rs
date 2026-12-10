//! Lean/Data/Options.lean: options are a `NameMap DataValue` (a `Std.TreeMap` by
//! `Name.quickCmp`, lean-containers' tree map) and whether a `trace` option was ever set.

use super::name::is_prefix_of;
use lean_containers::TreeMapExt;
use lean_containers::name::quick_cmp;
use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView, ValueApi};
use lean_types::lean::data::options::{
    Option as LeanOption, OptionApi, OptionDecl, OptionDeclApi, Options, OptionsApi,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;

type LOption<T> = lean_types::Option<T>;
type Map = TreeMap<Name, DataValue>;
type Value_ = lean_types::lean::data::kv_map::Value<Obj>;

fn map(o: &Options) -> &Map {
    Map::cast_ref(o.map())
}

pub fn name(s: &str) -> Name {
    s.split('.')
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}

/// `Options.empty`.
pub fn empty() -> Options {
    Options::mk(Map::empty().into_obj(), false)
}
/// `Options.find? o k`.
pub fn find_q(o: &Options, k: &Name) -> LOption<DataValue> {
    LOption::from_option(map(o).get(quick_cmp, k).cloned())
}
/// `Options.contains o k`.
pub fn contains(o: &Options, k: &Name) -> bool {
    map(o).contains(quick_cmp, k)
}
/// `Options.getBool o k defVal`: a set Boolean option, else `defVal`.
pub fn get_bool(o: &Options, k: &Name, def_val: bool) -> bool {
    match map(o).get(quick_cmp, k).map(|v| v.view()) {
        Some(DataValueView::OfBool { v }) => v,
        _ => def_val,
    }
}
/// `Options.insert o k v`: `hasTrace` once a `trace` option is set.
pub fn insert(o: Options, k: Name, v: DataValue) -> Options {
    let has_trace = o.has_trace() || is_prefix_of(&name("trace"), &k);
    let mut obj = o.into_obj();
    let m = {
        let mut c = obj.make_mut().expect("Options");
        Map::from_obj(c.take(0))
    };
    let m = m.insert(quick_cmp, k, v);
    Options::from_obj(obj)
        .with_map(m.into_obj())
        .with_has_trace(has_trace)
}
/// `Options.setBool o k v`.
pub fn set_bool(o: Options, k: Name, v: bool) -> Options {
    insert(o, k, DataValue::of_bool(v))
}
/// `Options.erase o k`: `hasTrace` recomputed from the remaining keys.
pub fn erase(o: Options, k: &Name) -> Options {
    let mut obj = o.into_obj();
    let m = {
        let mut c = obj.make_mut().expect("Options");
        Map::from_obj(c.take(0))
    };
    let m = m.erase(quick_cmp, k);
    let trace = name("trace");
    let has_trace = m.foldl(false, |acc, key, _| acc || is_prefix_of(&trace, key));
    Options::from_obj(obj)
        .with_map(m.into_obj())
        .with_has_trace(has_trace)
}
/// `Options.getInPattern o`: the `_inPattern` option, `false` by default.
pub fn get_in_pattern(o: &Options) -> bool {
    get_bool(o, &name("_inPattern"), false)
}
/// `Options.get? o k`, through the `KVMap.Value` instance's `ofDataValue?`.
pub fn options_get_q(inst: Value_, o: &Options, k: &Name) -> LOption<Obj> {
    match map(o).get(quick_cmp, k) {
        Some(v) => LOption::from_obj(
            Closure::cast_ref(inst.of_data_value_q()).apply1(v.clone().into_obj()),
        ),
        None => LOption::from_option(None),
    }
}
/// `Options.get o k defVal`.
pub fn options_get(inst: Value_, o: &Options, k: &Name, def_val: &Obj) -> Obj {
    options_get_q(inst, o, k)
        .get()
        .cloned()
        .unwrap_or_else(|| def_val.clone())
}
/// `Options.set o k v`, through the instance's `toDataValue`.
pub fn options_set(inst: Value_, o: Options, k: Name, v: Obj) -> Options {
    let dv = DataValue::from_obj(Closure::cast_ref(inst.to_data_value()).apply1(v));
    insert(o, k, dv)
}
/// `Option.get? opts opt`.
pub fn option_get_q(inst: Value_, opts: &Options, opt: &LeanOption<Obj>) -> LOption<Obj> {
    options_get_q(inst, opts, opt.name())
}
/// `Option.get opts opt`: the option's value, else its default.
pub fn option_get(inst: Value_, opts: &Options, opt: &LeanOption<Obj>) -> Obj {
    options_get(inst, opts, opt.name(), opt.def_value())
}
/// `Option.set opts opt val`.
pub fn option_set(inst: Value_, opts: Options, opt: LeanOption<Obj>, val: Obj) -> Options {
    options_set(inst, opts, opt.name().clone(), val)
}
/// `Option.setIfNotSet opts opt val`.
pub fn option_set_if_not_set(
    inst: Value_,
    opts: Options,
    opt: LeanOption<Obj>,
    val: Obj,
) -> Options {
    if contains(&opts, opt.name()) {
        opts
    } else {
        options_set(inst, opts, opt.name().clone(), val)
    }
}
/// `OptionDecl.fullDescr self`: the description, with the backward-compatibility note for
/// `backward.*` options.
pub fn full_descr(d: OptionDecl) -> LString {
    let mut descr = d.descr().as_str().to_string();
    if is_prefix_of(&name("backward"), d.name()) {
        if !descr.is_empty() {
            descr.push_str("\n\n");
        }
        descr.push_str(
            "This is a backwards compatibility option, intended to help migrating to new Lean releases. It may be removed without further notice 6 months after their introduction. Please report an issue if you rely on this option.",
        );
    }
    LString::new(&descr)
}

/// A natural-number option, else `def` (`Options.get` at `Nat`'s `KVMap.Value`).
pub fn get_nat(o: &Options, k: &Name, def: u64) -> lean_obj::Nat {
    match map(o).get(quick_cmp, k).map(|v| v.view()) {
        Some(DataValueView::OfNat { v }) => v.clone(),
        _ => lean_obj::Nat::from_u64(def),
    }
}
/// `Std.Format.getWidth o` (Lean/Data/Format.lean): `format.width`, `defWidth` (120) by default.
pub fn format_get_width(o: &Options) -> lean_obj::Nat {
    get_nat(o, &name("format.width"), 120)
}
/// `Std.Format.getIndent o`: `format.indent`, `defIndent` (2) by default.
pub fn format_get_indent(o: &Options) -> lean_obj::Nat {
    get_nat(o, &name("format.indent"), 2)
}
/// `Std.Format.getUnicode o`: `format.unicode`, `defUnicode` (`true`) by default.
pub fn format_get_unicode(o: &Options) -> bool {
    get_bool(o, &name("format.unicode"), true)
}

// ----- The option declarations (`optionDeclsRef`) -----

type IoError = lean_types::init::system::io_error::Error;

fn option_decls_ref() -> lean_obj::monad::LeanRef<Obj> {
    lean_obj::monad::LeanRef::new(
        lean_calls::lean::data::options::OPTION_DECLS_REF
            .get()
            .clone(),
    )
    .expect("optionDeclsRef: an IO.Ref")
}
fn io_user_error(msg: String) -> IoError {
    use lean_types::init::system::io_error::ErrorApi;
    IoError::user_error(LString::new(&msg))
}
fn name_string(n: &Name) -> String {
    lean_calls::init::data::to_string::name::to_string(n.clone(), true)
        .as_str()
        .to_owned()
}
/// `registerOption name decl`: only during initialization, once per name.
pub fn register_option(name: Name, decl: OptionDecl) -> Result<Obj, IoError> {
    // `Lean.initializing`: `IO.initializing` or importing (the `initialize`s of imported modules).
    if !lean_calls::lean::importing_flag::initializing() {
        return Err(io_user_error(
            "Failed to register option: Options can only be registered during initialization"
                .to_owned(),
        ));
    }
    let r = option_decls_ref();
    let decls = r.get();
    if crate::data::name_map::basic::name_map_contains(&decls, &name) {
        return Err(io_user_error(format!(
            "Invalid option declaration `{}`: Option already exists",
            name_string(&name)
        )));
    }
    let decls = crate::data::name_map::basic::name_map_insert(decls, name, decl.into_obj());
    r.set(decls.into_obj());
    Ok(Obj::boxed(0))
}
/// `getOptionDecls`.
pub fn get_option_decls() -> Result<Obj, IoError> {
    Ok(option_decls_ref().get())
}
/// `getOptionDecl name`.
pub fn get_option_decl(name: Name) -> Result<OptionDecl, IoError> {
    let decls = option_decls_ref().get();
    match crate::data::name_map::basic::name_map_find_q(&decls, &name).get() {
        Some(d) => Ok(OptionDecl::cast_ref(d).clone()),
        None => Err(io_user_error(format!(
            "Unknown option `{}`",
            name_string(&name)
        ))),
    }
}
/// `getOptionDefaultValue name`.
pub fn get_option_default_value(name: Name) -> Result<DataValue, IoError> {
    Ok(get_option_decl(name)?.def_value().clone())
}
/// `getOptionDescr name`.
pub fn get_option_descr(name: Name) -> Result<LString, IoError> {
    Ok(get_option_decl(name)?.descr().clone())
}
/// `Option.register name decl ref`: the declaration registered with its default as a
/// `DataValue`, and the typed option.
pub fn option_register(
    inst: Value_,
    name: Name,
    decl: lean_types::lean::data::options::Decl<Obj>,
    r#ref: Name,
) -> Result<LeanOption<Obj>, IoError> {
    use lean_types::lean::data::options::DeclApi;
    let dv = DataValue::from_obj(
        Closure::cast_ref(inst.to_data_value()).apply1(decl.def_value().clone()),
    );
    register_option(
        name.clone(),
        OptionDecl::mk(
            name.clone(),
            r#ref,
            dv,
            decl.descr().clone(),
            decl.deprecation_q().clone(),
        ),
    )?;
    Ok(LeanOption::mk(name, decl.def_value().clone()))
}
/// `Option.getBool opts name defValue` (exported to C).
pub fn option_get_bool(opts: Options, name: Name, def_value: bool) -> bool {
    get_bool(&opts, &name, def_value)
}
/// `Option.updateBool opts name val` (exported to C).
pub fn option_update_bool(opts: Options, name: Name, val: bool) -> Options {
    set_bool(opts, name, val)
}

/// `getEmpty ()` (private): `Options.empty`.
pub fn get_empty(_u: Obj) -> Options {
    empty()
}

/// `Options.mergeBy f o1 o2`: `o2`'s entries merged into `o1`'s, `f k v1 v2` for a key in both.
pub fn merge_by(f: Obj, o1: Options, o2: Options) -> Options {
    use lean_containers::TreeMapExt;
    let f = lean_obj::closure::Closure::cast_ref(&f);
    let has_trace = o1.has_trace() || o2.has_trace();
    let merged = map(&o2).foldl(map(&o1).clone(), |acc, k, v2| {
        let v = match acc.get(lean_containers::name::quick_cmp, k) {
            Some(v1) => DataValue::from_obj(f.apply3(
                k.clone().into_obj(),
                v1.clone().into_obj(),
                v2.clone().into_obj(),
            )),
            None => v2.clone(),
        };
        acc.insert(lean_containers::name::quick_cmp, k.clone(), v)
    });
    Options::mk(merged.into_obj(), has_trace)
}

/// `instMonadOptionsOfMonadLift`: `getOptions` and `getOptionsUnrestricted` lifted from the inner
/// monad.
pub fn inst_monad_options_of_monad_lift(
    lift: lean_types::init::prelude::MonadLift<lean_obj::Obj>,
    opts: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
) -> lean_types::lean::data::options::MonadOptions<lean_obj::Obj> {
    use lean_types::init::prelude::MonadLiftApi;
    use lean_types::lean::data::options::{MonadOptions, MonadOptionsApi};
    let l = lean_obj::closure::Closure::cast_ref(lift.monad_lift());
    MonadOptions::mk(
        l.apply2(lean_obj::Obj::boxed(0), opts.get_options().clone()),
        l.apply2(
            lean_obj::Obj::boxed(0),
            opts.get_options_unrestricted().clone(),
        ),
    )
}

/// `instance : ToFormat Name`'s `format n := n.toString` (src/Lean/Data/Format.lean): the name
/// escaped where needed, as text.
pub fn inst_to_format_name_lam_0(n: Obj) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    Format::text(lean_calls::init::data::to_string::name::to_string(
        Name::from_obj(n),
        true,
    ))
}
