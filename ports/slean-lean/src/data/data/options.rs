//! Lean/Data/Options.lean: options are a `NameMap DataValue` (a `Std.TreeMap` by
//! `Name.quickCmp`, lean-containers' tree map) and whether a `trace` option was ever set.

use super::name::is_prefix_of;
use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView, ValueApi};
use lean_types::lean::data::options::{
    Option as LeanOption, OptionApi, OptionDecl, OptionDeclApi, Options, OptionsApi,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use slean_base::names::NameLit;
use slean_rt::containers::TreeMapExt;
use slean_rt::containers::name::quick_cmp;

type LOption<T> = lean_types::Option<T>;
type Map = TreeMap<Name, DataValue>;
type Value_ = lean_types::lean::data::kv_map::Value<Obj>;

fn map(o: &Options) -> &Map {
    Map::cast_ref(o.map())
}

/// The option names these entries test, built once (spec 002 FR16: the compiled code's closed
/// terms), not on every call.
static N_TRACE: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| lean_name!("trace"));
static N_BACKWARD: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| lean_name!("backward"));
/// `mkPrivateName` in module `module`: `_private.<module>.0.<decl>`, the name of a declaration a
/// `module` file declares outside a `public section` (src/Lean/Modifiers.lean, `privateHeader`).
pub fn private_name(module: NameLit, decl: NameLit) -> Name {
    use lean_types::names::append;
    let header = append(lean_name!("_private"), module);
    append(Name::num(header, lean_obj::Nat::from_u64(0)), decl)
}

/// `Options.empty`.
pub fn empty() -> Options {
    Options::mk(Map::empty().into_obj(), false)
}
/// `Options.find? o k`.
#[lean_obj::lean_export("Lean.Options.find?", boxed)]
pub fn find_q(o: &Options, k: &Name) -> LOption<DataValue> {
    LOption::from_option(map(o).get(quick_cmp, k).cloned())
}
/// Whether the value of an option is a syntax, which has its places in the file with it: only a program sets one so.
pub(crate) fn holds_a_syntax(o: &Options) -> bool {
    map(o).foldl(false, |any, _, v| any || super::kv_map::is_syntax(v))
}
/// `Options.contains o k`.
#[lean_obj::lean_export("Lean.Options.contains", boxed)]
pub fn contains(o: &Options, k: &Name) -> bool {
    map(o).contains(quick_cmp, k)
}
/// `Options.get? o k` at `Bool`: the Boolean set at `k`, if any (with no `Option` cell built). Only for a name that
/// is known when it runs, or that C++ registers; an option of Lean's is read with [`get`] (`cargo xtask one-answer`
/// has the callers).
pub fn get_bool_q(o: &Options, k: &Name) -> Option<bool> {
    match map(o).get(quick_cmp, k).map(|v| v.view()) {
        Some(DataValueView::OfBool { v }) => Some(v),
        _ => None,
    }
}
/// `Options.getBool o k defVal`: a set Boolean option, else `defVal`. For compiled code, which calls it by name: a port
/// reads an option with [`get`].
#[lean_obj::lean_export("Lean.Options.getBool", boxed)]
fn get_bool(o: &Options, k: &Name, def_val: bool) -> bool {
    match map(o).get(quick_cmp, k).map(|v| v.view()) {
        Some(DataValueView::OfBool { v }) => v,
        _ => def_val,
    }
}
/// `Options.insert o k v`: `hasTrace` once a `trace` option is set.
#[lean_obj::lean_export("Lean.Options.insert")]
pub fn insert(o: Options, k: Name, v: DataValue) -> Options {
    let has_trace = o.has_trace() || is_prefix_of(N_TRACE.get(), &k);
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
#[lean_obj::lean_export("Lean.Options.setBool", boxed)]
pub fn set_bool(o: Options, k: Name, v: bool) -> Options {
    insert(o, k, DataValue::of_bool(v))
}
/// `Options.erase o k`: `hasTrace` recomputed from the remaining keys.
#[lean_obj::lean_export("Lean.Options.erase", boxed)]
pub fn erase(o: Options, k: &Name) -> Options {
    let mut obj = o.into_obj();
    let m = {
        let mut c = obj.make_mut().expect("Options");
        Map::from_obj(c.take(0))
    };
    let m = m.erase(quick_cmp, k);
    let trace = N_TRACE.get();
    let has_trace = m.foldl(false, |acc, key, _| acc || is_prefix_of(trace, key));
    Options::from_obj(obj)
        .with_map(m.into_obj())
        .with_has_trace(has_trace)
}

/// `Options.getInPattern o`: the `_inPattern` option, `false` by default.
#[lean_obj::lean_export("Lean.Options.getInPattern", boxed)]
pub fn get_in_pattern(o: &Options) -> bool {
    is_on(o, &marks::IN_PATTERN)
}
/// `Options.get? o k`, through the `KVMap.Value` instance's `ofDataValue?`.
#[lean_obj::lean_export("Lean.Options.get?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn options_get_q(inst: Value_, o: &Options, k: &Name) -> LOption<Obj> {
    match map(o).get(quick_cmp, k) {
        Some(v) => LOption::from_obj(
            Closure::cast_ref(inst.of_data_value_q()).apply1(v.clone().into_obj()),
        ),
        None => LOption::from_option(None),
    }
}
/// `Options.get o k defVal`.
#[lean_obj::lean_export("Lean.Options.get", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4 borrowed), red_arg_boxed)]
pub fn options_get(inst: Value_, o: &Options, k: &Name, def_val: &Obj) -> Obj {
    options_get_q(inst, o, k)
        .get()
        .cloned()
        .unwrap_or_else(|| def_val.clone())
}
/// `Options.set o k v`, through the instance's `toDataValue`.
#[lean_obj::lean_export("Lean.Options.set", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn options_set(inst: Value_, o: Options, k: Name, v: Obj) -> Options {
    let dv = DataValue::from_obj(Closure::cast_ref(inst.to_data_value()).apply1(v));
    insert(o, k, dv)
}
/// `Option.get? opts opt`.
#[lean_obj::lean_export("Lean.Option.get?", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn option_get_q(inst: Value_, opts: &Options, opt: &LeanOption<Obj>) -> LOption<Obj> {
    options_get_q(inst, opts, opt.name())
}
/// `Option.get opts opt`: the option's value, else its default.
pub fn option_get_obj(inst: Value_, opts: &Options, opt: &LeanOption<Obj>) -> Obj {
    options_get(inst, opts, opt.name(), opt.def_value())
}
/// `Option.get opts opt`, over any view of the value (spec 016: callers hold typed views,
/// the export glue instantiates `Obj`; the same objects).
#[lean_obj::lean_export("Lean.Option.get", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed), red_arg_boxed, types(x1 = "lean_types::lean::data::kv_map::Value<lean_obj::Obj>", x3 = "&lean_types::lean::data::options::Option<lean_obj::Obj>"))]
fn option_get<T: Value>(
    inst: lean_types::lean::data::kv_map::Value<T>,
    opts: &Options,
    opt: &LeanOption<T>,
) -> T {
    lean_obj::retype(option_get_obj(
        lean_obj::retype(inst),
        opts,
        lean_obj::retype_ref(opt),
    ))
}
/// `Option.set opts opt val`.
/// Over any view of the value (spec 016: callers hold typed views, the export glue
/// instantiates `Obj`; the same objects).
#[lean_obj::lean_export("Lean.Option.set", erased = [0], red_arg(x1, x2, x3, x4), types(x1 = "lean_types::lean::data::kv_map::Value<lean_obj::Obj>", x3 = "lean_types::lean::data::options::Option<lean_obj::Obj>", x4 = "lean_obj::Obj"))]
pub fn option_set<T: Value>(
    inst: lean_types::lean::data::kv_map::Value<T>,
    opts: Options,
    opt: LeanOption<T>,
    val: T,
) -> Options {
    options_set(
        lean_obj::retype(inst),
        opts,
        opt.name().clone(),
        val.into_obj(),
    )
}
/// `Option.setIfNotSet opts opt val`.
/// Over any view of the value (spec 016).
#[lean_obj::lean_export("Lean.Option.setIfNotSet", erased = [0], red_arg(x1, x2, x3, x4), types(x1 = "lean_types::lean::data::kv_map::Value<lean_obj::Obj>", x3 = "lean_types::lean::data::options::Option<lean_obj::Obj>", x4 = "lean_obj::Obj"))]
pub fn option_set_if_not_set<T: Value>(
    inst: lean_types::lean::data::kv_map::Value<T>,
    opts: Options,
    opt: LeanOption<T>,
    val: T,
) -> Options {
    let (inst, opt, val): (Value_, LeanOption<Obj>, Obj) = (
        lean_obj::retype(inst),
        lean_obj::retype(opt),
        val.into_obj(),
    );
    if contains(&opts, opt.name()) {
        opts
    } else {
        options_set(inst, opts, opt.name().clone(), val)
    }
}
/// `OptionDecl.fullDescr self`: the description, with the backward-compatibility note for
/// `backward.*` options.
#[lean_obj::lean_export("Lean.OptionDecl.fullDescr")]
pub fn full_descr(d: OptionDecl) -> LString {
    let mut descr = d.descr().as_str().to_string();
    if is_prefix_of(N_BACKWARD.get(), d.name()) {
        if !descr.is_empty() {
            descr.push_str("\n\n");
        }
        descr.push_str(
            "This is a backwards compatibility option, intended to help migrating to new Lean releases. It may be removed without further notice 6 months after their introduction. Please report an issue if you rely on this option.",
        );
    }
    LString::new(&descr)
}

/// The type of an option's value, as [`get`] reads it.
pub trait OptionValue: Value {
    /// What [`get`] gives: the value itself, a `Bool` unboxed.
    type Read;
    /// The value `v` holds, if it is one of this type (`KVMap.Value.ofDataValue?`).
    fn set(v: &DataValue) -> Option<Self::Read>;
    /// The default that `opt` was registered with.
    fn registered(opt: &LeanOption<Self>) -> Self::Read
    where
        Self: Sized;
}
impl OptionValue for lean_types::Boxed<bool> {
    type Read = bool;
    fn set(v: &DataValue) -> Option<bool> {
        match v.view() {
            DataValueView::OfBool { v } => Some(v),
            _ => None,
        }
    }
    fn registered(opt: &LeanOption<Self>) -> bool {
        use lean_types::BoxedApi as _;
        opt.def_value().get()
    }
}
impl OptionValue for LString {
    type Read = LString;
    fn set(v: &DataValue) -> Option<LString> {
        match v.view() {
            DataValueView::OfString { v } => Some(v.clone()),
            _ => None,
        }
    }
    fn registered(opt: &LeanOption<Self>) -> LString {
        opt.def_value().clone()
    }
}
impl OptionValue for lean_obj::Nat {
    type Read = lean_obj::Nat;
    fn set(v: &DataValue) -> Option<lean_obj::Nat> {
        match v.view() {
            DataValueView::OfNat { v } => Some(v.clone()),
            _ => None,
        }
    }
    fn registered(opt: &LeanOption<Self>) -> lean_obj::Nat {
        opt.def_value().clone()
    }
}

/// `Lean.Option.get opts opt`: what `opts` gives the option, else the default it was registered with. slean
/// reads its options here, so that a default is written where Lean's `register_builtin_option` has it, and nowhere
/// else (spec 002 FR42).
pub fn get<T: OptionValue>(opts: &Options, opt: &LeanOption<T>) -> T::Read {
    get_q(opts, opt).unwrap_or_else(|| T::registered(opt))
}

/// `Lean.Option.get? opts opt`: what `opts` gives the option, if anything. For the options whose default Lean
/// takes from another one (`pp.all`, `linter.all`).
pub fn get_q<T: OptionValue>(opts: &Options, opt: &LeanOption<T>) -> Option<T::Read> {
    map(opts).get(quick_cmp, opt.name()).and_then(T::set)
}

/// A name that Lean looks up among the options and that no option object stands for: a trace class, or what one
/// part of Lean leaves for another. It's off where nothing sets it.
pub struct Mark(lean_obj::LeanLazy<Name>);

impl Mark {
    pub fn name(&'static self) -> &'static Name {
        self.0.get()
    }
}

/// The marks that slean's ports read.
pub mod marks {
    use super::Mark;
    use lean_obj::LeanLazy;

    macro_rules! marks {
        ($($(#[$doc:meta])* $mark:ident = $name:literal;)*) => {
            $($(#[$doc])* pub static $mark: Mark = Mark(LeanLazy::new(|| lean_name!($name)));)*
        };
    }

    marks! {
        IN_PATTERN = "_inPattern";
        ELABORATING_COMPUTED_FIELDS = "elaboratingComputedFields";
        PP_PI_PRESERVE_NAMES = "pp.piPreserveNames";
        PP_ANALYSIS_SKIP = "pp.analysis.skip";
        PP_ANALYSIS_HOLE = "pp.analysis.hole";
        PP_ANALYSIS_NAMED_ARG = "pp.analysis.namedArg";
        PP_ANALYSIS_LET_VAR_TYPE = "pp.analysis.letVarType";
        PP_ANALYSIS_NEEDS_TYPE = "pp.analysis.needsType";
        PP_ANALYSIS_BLOCK_IMPLICIT = "pp.analysis.blockImplicit";
        PP_ANALYSIS_NO_DOT = "pp.analysis.noDot";
        TRACE_ELAB_REUSE = "trace.Elab.reuse";
        TRACE_DO_SPEC = "trace.Elab.Tactic.Do.spec";
        TRACE_EMATCH_INSTANCE = "trace.grind.ematch.instance";
        TRACE_SPLIT_FAILURE = "trace.split.failure";
        /// slean's own: a proof isn't taken from the proof cache where a REPL command asks for its info trees, nor
        /// where a deferred body is elaborated again for the editor.
        NO_PROOF_CACHE_HITS = "slean.noProofCacheHits";
    }
}

/// Whether `o` sets the mark: `Options.getBool o k`, whose default is `false`.
pub fn is_on(o: &Options, mark: &'static Mark) -> bool {
    get_bool_q(o, mark.name()) == Some(true)
}
/// `Std.Format.getWidth o` (Lean/Data/Format.lean): `format.width`, `defWidth` (120) by default.
#[lean_obj::lean_export("Lean.Std.Format.getWidth", boxed)]
pub fn format_get_width(o: &Options) -> lean_obj::Nat {
    crate::data::data::options::get(
        o,
        crate::lean_globals::lean::data::format::FORMAT_WIDTH.get(),
    )
}
/// `Std.Format.getIndent o`: `format.indent`, `defIndent` (2) by default.
#[lean_obj::lean_export("Lean.Std.Format.getIndent", boxed)]
pub fn format_get_indent(o: &Options) -> lean_obj::Nat {
    crate::data::data::options::get(
        o,
        crate::lean_globals::lean::data::format::FORMAT_INDENT.get(),
    )
}
/// `Std.Format.getUnicode o`: `format.unicode`, `defUnicode` (`true`) by default.
#[lean_obj::lean_export("Lean.Std.Format.getUnicode", boxed)]
pub fn format_get_unicode(o: &Options) -> bool {
    crate::data::data::options::get(
        o,
        crate::lean_globals::lean::data::format::FORMAT_UNICODE.get(),
    )
}

// ----- The option declarations (`optionDeclsRef`) -----

type IoError = lean_types::init::system::io_error::Error;

fn option_decls_ref() -> lean_obj::monad::LeanRef<Obj> {
    lean_obj::monad::LeanRef::new(
        crate::lean_globals::lean::data::options::OPTION_DECLS_REF
            .get()
            .clone(),
    )
    .expect("optionDeclsRef: an IO.Ref")
}
fn io_user_error(msg: String) -> IoError {
    use lean_types::init::system::io_error::ErrorApi;
    IoError::user_error(LString::new(&msg))
}
// spec 011 FR32: the module whose initializers registered each option (`registerOption`), so that
// an environment knows only its imports' options, as a fresh process importing them does.
static OPTION_TAGS: crate::env::environment::KeyedTags = crate::env::environment::KeyedTags::new();

/// `registerOption name decl`: only during initialization, once per name; tagged with the module
/// whose initializers register it (spec 011 FR32).
#[lean_obj::lean_export(
    "Lean.registerOption",
    symbol = "lean_register_option",
    io,
    boxed,
    types(ret = "()")
)]
pub fn register_option(name: Name, decl: OptionDecl) -> Result<Obj, IoError> {
    // `Lean.initializing`: `IO.initializing` or importing (the `initialize`s of imported modules).
    if !crate::data::util::importing_flag::initializing() {
        return Err(io_user_error(
            "Failed to register option: Options can only be registered during initialization"
                .to_owned(),
        ));
    }
    let r = option_decls_ref();
    let decls = r.get();
    if crate::data::data::name_map::basic::name_map_contains(&decls, &name)
        && !OPTION_TAGS.registers_again(&name)
    {
        return Err(io_user_error(format!(
            "Invalid option declaration `{}`: Option already exists",
            name
        )));
    }
    OPTION_TAGS.note(&name);
    let decls = crate::data::data::name_map::basic::name_map_insert(decls, name, decl.into_obj());
    r.set(decls.into_obj());
    Ok(Obj::boxed(0))
}
/// `getOptionDecls`: every registered option (an `IO` caller has no environment to see them by).
#[lean_obj::lean_export("Lean.getOptionDecls", io, boxed)]
pub fn get_option_decls() -> Result<Obj, IoError> {
    option_decls(None)
}
/// `getOptionDecls` as `env` sees them, when there is one: the builtin options and its imports'
/// (spec 011 FR32).
pub fn option_decls(env: Option<&LeanEnvironment>) -> Result<Obj, IoError> {
    let decls = option_decls_ref().get();
    let Some(env) = env else {
        return Ok(decls);
    };
    let mut hidden = Vec::new();
    slean_rt::containers::tree_map::raw::foldl(&decls, (), |(), k, _| {
        let n = Name::cast_ref(k);
        if !OPTION_TAGS.visible(env, n) {
            hidden.push(n.clone());
        }
    });
    let cmp = |a: &Obj, b: &Obj| quick_cmp(Name::cast_ref(a), Name::cast_ref(b));
    Ok(hidden.into_iter().fold(decls, |m, n| {
        slean_rt::containers::tree_map::raw::erase(&cmp, m, n.as_obj())
    }))
}
/// `getOptionDeclsArray` (`lean_get_option_decls_array`): [`get_option_decls`] in the map's order, each with its name.
#[lean_obj::lean_export(
    "Lean.getOptionDeclsArray",
    symbol = "lean_get_option_decls_array",
    io,
    boxed
)]
pub fn get_option_decls_array()
-> Result<lean_obj::LArray<lean_types::Prod<Name, OptionDecl>>, IoError> {
    let decls = get_option_decls()?;
    let mut all = Vec::new();
    slean_rt::containers::tree_map::raw::foldl(&decls, (), |(), name, decl| {
        let decl = OptionDecl::cast_ref(decl).clone();
        all.push(lean_types::Prod::new(Name::cast_ref(name).clone(), decl));
    });
    Ok(lean_obj::LArray::from_vec(all))
}
/// `getOptionDecl name`: among every registered option (an `IO` caller has no environment).
#[lean_obj::lean_export("Lean.getOptionDecl", io, boxed)]
pub fn get_option_decl(name: Name) -> Result<OptionDecl, IoError> {
    option_decl(None, name)
}
/// `getOptionDecl name` as `env` sees the options, when there is one (spec 011 FR32): another
/// closure's option is unknown, as in a fresh process importing `env`'s modules.
pub fn option_decl(env: Option<&LeanEnvironment>, name: Name) -> Result<OptionDecl, IoError> {
    let decls = option_decls_ref().get();
    match crate::data::data::name_map::basic::name_map_find_q(&decls, &name).get() {
        Some(d) if env.is_none_or(|env| OPTION_TAGS.visible(env, &name)) => {
            Ok(OptionDecl::cast_ref(d).clone())
        }
        _ => Err(io_user_error(format!("Unknown option `{}`", name))),
    }
}
/// `getOptionDefaultValue name`.
#[lean_obj::lean_export("Lean.getOptionDefaultValue", io, boxed)]
pub fn get_option_default_value(name: Name) -> Result<DataValue, IoError> {
    Ok(get_option_decl(name)?.def_value().clone())
}
/// `getOptionDescr name`.
#[lean_obj::lean_export("Lean.getOptionDescr", io, boxed)]
pub fn get_option_descr(name: Name) -> Result<LString, IoError> {
    Ok(get_option_decl(name)?.descr().clone())
}
/// `Option.register name decl ref`: the declaration registered with its default as a
/// `DataValue`, and the typed option.
#[lean_obj::lean_export("Lean.Option.register", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, void), red_arg_boxed)]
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
#[lean_obj::lean_export(
    "_private.Lean.Data.Options.0.Lean.Option.getBool",
    symbol = "lean_options_get_bool",
    boxed
)]
fn option_get_bool(opts: Options, name: Name, def_value: bool) -> bool {
    get_bool(&opts, &name, def_value)
}
/// `Option.updateBool opts name val` (exported to C).
#[lean_obj::lean_export(
    "_private.Lean.Data.Options.0.Lean.Option.updateBool",
    symbol = "lean_options_update_bool",
    boxed
)]
pub fn option_update_bool(opts: Options, name: Name, val: bool) -> Options {
    set_bool(opts, name, val)
}

/// `getEmpty ()` (private): `Options.empty`.
#[lean_obj::lean_export(
    "_private.Lean.Data.Options.0.Lean.Options.getEmpty",
    symbol = "lean_options_get_empty",
    red_arg(void),
    red_arg_boxed
)]
pub fn get_empty(_u: Obj) -> Options {
    empty()
}

/// `Options.mergeBy f o1 o2`: `o2`'s entries merged into `o1`'s, `f k v1 v2` for a key in both.
#[lean_obj::lean_export("Lean.Options.mergeBy")]
pub fn merge_by(f: Obj, o1: Options, o2: Options) -> Options {
    use slean_rt::containers::TreeMapExt;
    let f = lean_obj::closure::Closure::cast_ref(&f);
    let has_trace = o1.has_trace() || o2.has_trace();
    let merged = map(&o2).foldl(map(&o1).clone(), |acc, k, v2| {
        let v = match acc.get(slean_rt::containers::name::quick_cmp, k) {
            Some(v1) => DataValue::from_obj(f.apply3(
                k.clone().into_obj(),
                v1.clone().into_obj(),
                v2.clone().into_obj(),
            )),
            None => v2.clone(),
        };
        acc.insert(slean_rt::containers::name::quick_cmp, k.clone(), v)
    });
    Options::mk(merged.into_obj(), has_trace)
}

/// `instMonadOptionsOfMonadLift`: `getOptions` lifted from the inner monad.
#[lean_obj::lean_export("Lean.instMonadOptionsOfMonadLift", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_monad_options_of_monad_lift(
    lift: lean_types::init::prelude::MonadLift<lean_obj::Obj>,
    opts: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
) -> lean_types::lean::data::options::MonadOptions<lean_obj::Obj> {
    use lean_types::init::prelude::MonadLiftApi;
    use lean_types::lean::data::options::MonadOptionsApi;
    let l = lean_obj::closure::Closure::cast_ref(lift.monad_lift());
    lean_types::lean::data::options::MonadOptions::mk(
        l.apply2(lean_obj::Obj::boxed(0), opts.get_options().clone()),
    )
}

lean_obj::import! {
    pap fn inst_to_format_name_lam_0_pap() -> lean_obj::closure::Closure =
        "l_Lean_instToFormatName__lean___lam__0" / 1;
}

/// `instance : ToFormat Name` (`instToFormatName_lean`; spec 016: the one-field class is the
/// native closure of the exported `format`).
#[lean_obj::lean_export("Lean.instToFormatName_lean", module = "Lean.Data.Format")]
pub fn inst_to_format_name() -> lean_obj::Obj {
    lean_obj::Value::into_obj(inst_to_format_name_lam_0_pap())
}

/// `instance : ToFormat Name`'s `format n := n.toString` (src/Lean/Data/Format.lean): the name
/// escaped where needed, as text.
#[lean_obj::lean_export("Lean.instToFormatName_lean._lam_0")]
pub fn inst_to_format_name_lam_0(n: Obj) -> lean_types::init::data::format::basic::Format {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    Format::text(
        slean_init::core_data::init::data::to_string::name::name_to_string(Name::from_obj(n), true),
    )
}

/// `Options.empty` and `Options.instEmptyCollection`: one closed term, no options, no trace.
pub mod consts {
    use super::*;
    use lean_obj::LeanLazy;
    use lean_types::lean::data::options::OptionsApi;

    static EMPTY: LeanLazy<Options> = LeanLazy::new(|| {
        Options::mk(
            lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::empty().into_obj(),
            false,
        )
    });

    /// `Options.empty`.
    #[lean_obj::lean_export("Lean.Options.empty", module = "Lean.Data.Options")]
    pub fn options_empty() -> Options {
        EMPTY.get().clone()
    }
    /// `Options.instEmptyCollection := ⟨Options.empty⟩`.
    #[lean_obj::lean_export("Lean.Options.instEmptyCollection", module = "Lean.Data.Options")]
    pub fn options_inst_empty_collection() -> Options {
        EMPTY.get().clone()
    }
}

/// `Options.instForInProdNameDataValueOfMonad` (Lean/Data/Options.lean): `forIn` over the
/// options' tree, as the compiled code builds it.
pub mod for_in {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::data::options::OptionsApi;

    lean_obj::import! {
        pap fn lam_2_pap(inst: Obj) -> Closure = "l_Lean_Options_instForInProdNameDataValueOfMonad___redArg___lam__2" / 5;
        pap fn lam_0_pap(f: Obj) -> Closure = "l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__0" / 4;
        pap fn lam_1_pap(pure: Obj) -> Closure = "l_Lean_Options_instForInProdNameDataValueOfMonad___private__1___redArg___lam__1" / 2;
        fn for_in_step(inst: Obj, f: Obj, init: Obj, t: Obj) -> Obj = "l_Std_DTreeMap_Internal_Impl_forInStep___redArg";
    }

    /// The instance's `forIn` (the private `_private_1`).
    #[lean_obj::lean_export("Lean.Options.instForInProdNameDataValueOfMonad._private_1", erased = [0, 2], lends = [3], red_arg(x1, x3, x4, x5))]
    pub fn for_in(inst_monad: Monad<Obj>, opts: &Options, init: Obj, f: Obj) -> Obj {
        let p = inst_monad.to_applicative().to_pure().pure().clone();
        let b = inst_monad.to_bind().bind().clone();
        let r = for_in_step(
            inst_monad.into_obj(),
            lam_0_pap(f).into_obj(),
            init,
            opts.map().clone(),
        );
        Closure::from_obj(b).into_apply4(Obj::boxed(0), Obj::boxed(0), r, lam_1_pap(p).into_obj())
    }

    /// `Options.instForInProdNameDataValueOfMonad`.
    #[lean_obj::lean_export("Lean.Options.instForInProdNameDataValueOfMonad", erased = [0], red_arg(x1))]
    pub fn inst_for_in(inst_monad: Monad<Obj>) -> lean_types::init::core::ForIn<Obj, Options> {
        Value::from_obj(lam_2_pap(inst_monad.into_obj()).into_obj())
    }
    /// The lambdas.
    pub mod lambdas {
        use super::*;

        /// The instance's `forIn`.
        #[lean_obj::lean_export("Lean.Options.instForInProdNameDataValueOfMonad._redArg._lam_2", erased = [1])]
        pub fn opts_for_in_lam_2(inst: Obj, opts: Obj, init: Obj, f: Obj) -> Obj {
            for_in(Value::from_obj(inst), Options::cast_ref(&opts), init, f)
        }
        /// `fun k v b => f (k, v) b`.
        #[lean_obj::lean_export(
            "Lean.Options.instForInProdNameDataValueOfMonad._private_1._redArg._lam_0"
        )]
        pub fn opts_for_in_lam_0(f: Obj, k: Obj, v: Obj, b: Obj) -> Obj {
            use lean_types::ProdApi;
            let p = lean_types::Prod::<Obj, Obj>::new(k, v);
            Closure::from_obj(f).into_apply2(p.into_obj(), b)
        }
        /// `fun s => pure s.value`.
        #[lean_obj::lean_export(
            "Lean.Options.instForInProdNameDataValueOfMonad._private_1._redArg._lam_1"
        )]
        pub fn opts_for_in_lam_1(p: Obj, step: Obj) -> Obj {
            let v = step.ctor().expect("ForInStep").field(0).clone();
            Closure::from_obj(p).into_apply2(Obj::boxed(0), v)
        }
    }
}

/// `Options.instToString` (Lean/Data/Options.lean): `toString` of the options as a list of
/// `(name, value)` pairs, as the compiled code builds it (spec 002 FR16).
pub mod to_string_inst {
    use super::*;
    use lean_obj::LeanLazy;
    use lean_types::{List, ListApi};
    use slean_rt::containers::TreeMapExt;

    lean_obj::import! {
        pap fn lam_1_pap(f: Obj) -> Closure = "l_Lean_Options_instToString___lam__1" / 2;
        pap fn private_lam_0_pap() -> Closure = "l_Lean_Options_instToString___private__1___lam__0" / 3;
        pap fn name_to_string_pap() -> Closure = "l_Lean_Name_instToString___lam__0" / 1;
        pap fn to_string_prod_pap(a: Obj, b: Obj) -> Closure = "l_instToStringProd___redArg___lam__0" / 3;
        fn list_to_string(inst: Obj, xs: Obj) -> Obj = "l_List_toString___redArg";
    }

    fn data_value_str_pap() -> Closure {
        Closure::from_fn(1, |args| {
            crate::data::data::kv_map::data_value_str(
                lean_types::lean::data::kv_map::DataValue::from_obj(args[0].clone()),
            )
            .into_obj()
        })
    }

    static INST: LeanLazy<Obj> =
        LeanLazy::new(|| lam_1_pap(private_lam_0_pap().into_obj()).into_obj());
    /// `_private_1._closed_3`: `ToString (Name × DataValue)`.
    static PAIR_TO_STRING: LeanLazy<Obj> = LeanLazy::new(|| {
        to_string_prod_pap(
            name_to_string_pap().into_obj(),
            data_value_str_pap().into_obj(),
        )
        .into_obj()
    });

    fn to_string(opts: &Options) -> Obj {
        let pairs = map(opts).foldl(Vec::new(), |mut acc, k, v| {
            acc.push(
                lean_types::Prod::<Obj, Obj>::new(k.clone().into_obj(), v.clone().into_obj())
                    .into_obj(),
            );
            acc
        });
        list_to_string(
            PAIR_TO_STRING.get().clone(),
            List::from_vec(pairs).into_obj(),
        )
    }

    /// `Options.instToString`.
    #[lean_obj::lean_export("Lean.Options.instToString", module = "Lean.Data.Options")]
    pub fn inst_to_string() -> Obj {
        INST.get().clone()
    }
    /// `Options.instToString._private_1 opts`.
    #[lean_obj::lean_export("Lean.Options.instToString._private_1")]
    pub fn private_1(opts: Options) -> LString {
        LString::from_obj(to_string(&opts))
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `fun opts => toString (opts.foldr (fun k v acc => (k, v) :: acc) [])`.
        #[lean_obj::lean_export("Lean.Options.instToString._lam_1")]
        pub fn opts_to_string_lam_1(_f: Obj, opts: Obj) -> Obj {
            to_string(Options::cast_ref(&opts))
        }
        /// `fun k v acc => (k, v) :: acc`.
        #[lean_obj::lean_export("Lean.Options.instToString._private_1._lam_0")]
        pub fn opts_to_string_private_lam_0(k: Obj, v: Obj, acc: Obj) -> Obj {
            let p = lean_types::Prod::<Obj, Obj>::new(k, v).into_obj();
            List::<Obj>::cons(p, List::from_obj(acc)).into_obj()
        }
    }
}

/// The monad-generic definitions of Lean/Data/Options.lean, as the compiled code builds them:
/// their continuations closures of their own lambdas (exported from here) over the arguments.
pub mod generic {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::data::options::{MonadOptions, MonadOptionsApi};

    lean_obj::import! {
        /// `getBoolOption`'s `fun opts => pure (opts.get k defValue)`, over `k`, `pure` and the default.
        pap fn get_bool_lam_0_pap(k: Obj, pure: Obj, def_value: Obj) -> Closure = "l_Lean_getBoolOption___redArg___lam__0___boxed" / 4;
        /// `getNatOption`'s `fun opts => pure (opts.get k defValue)`.
        pap fn get_nat_lam_0_pap(k: Obj, pure: Obj, def_value: Obj) -> Closure = "l_Lean_getNatOption___redArg___lam__0___boxed" / 4;
        /// `Option.getM`'s `fun opts => pure (opt.get opts)`, over the `KVMap.Value` instance, the
        /// option and `pure`.
        pap fn get_m_lam_0_pap(inst: Obj, opt: Obj, pure: Obj) -> Closure = "l_Lean_Option_getM___redArg___lam__0___boxed" / 4;
        /// `withInPattern`'s `fun o => o.set `_inPattern true`, over `KVMap.instValueBool`.
        pap fn in_pattern_lam_0_pap(inst: Obj) -> Closure = "l_Lean_withInPattern___redArg___lam__0" / 2;
        /// `instMonadWithOptionsOfMonadFunctor`'s `withOptions`, over the instances.
        pap fn with_options_lam_1_pap(with_options: Obj, monad_map: Obj) -> Closure = "l_Lean_instMonadWithOptionsOfMonadFunctor___redArg___lam__1" / 5;
        /// Its `withOptions f`, over the inner `withOptions` and `f`.
        pap fn with_options_lam_0_pap(with_options: Obj, f: Obj) -> Closure = "l_Lean_instMonadWithOptionsOfMonadFunctor___redArg___lam__0" / 4;
    }

    fn bind_of(inst: &Monad<Obj>) -> &Closure {
        Closure::cast_ref(inst.to_bind().bind())
    }
    fn pure_of(inst: &Monad<Obj>) -> Obj {
        inst.to_applicative().to_pure().pure().clone()
    }

    /// `getBoolOption k defValue`: `return (← getOptions).get k defValue`.
    #[lean_obj::lean_export("Lean.getBoolOption", erased = [0], boxed, red_arg(x1, x2, x3, x4), red_arg_boxed)]
    pub fn get_bool_option(
        inst_monad: Monad<Obj>,
        inst_opts: MonadOptions<Obj>,
        k: Name,
        def_value: bool,
    ) -> Obj {
        let f = get_bool_lam_0_pap(
            k.into_obj(),
            pure_of(&inst_monad),
            Obj::boxed(def_value as usize),
        );
        bind_of(&inst_monad).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_opts.get_options().clone(),
            f.into_obj(),
        )
    }

    /// `getNatOption k defValue`.
    #[lean_obj::lean_export("Lean.getNatOption", erased = [0], red_arg(x1, x2, x3, x4))]
    pub fn get_nat_option(
        inst_monad: Monad<Obj>,
        inst_opts: MonadOptions<Obj>,
        k: Name,
        def_value: lean_obj::Nat,
    ) -> Obj {
        let f = get_nat_lam_0_pap(k.into_obj(), pure_of(&inst_monad), def_value.into_obj());
        bind_of(&inst_monad).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_opts.get_options().clone(),
            f.into_obj(),
        )
    }

    /// `opt.getM`: `return opt.get (← getOptions)`.
    #[lean_obj::lean_export("Lean.Option.getM", erased = [0, 1], red_arg(x2, x3, x4, x5))]
    pub fn option_get_m(
        inst_monad: Monad<Obj>,
        inst_opts: MonadOptions<Obj>,
        inst: Value_,
        opt: LeanOption<Obj>,
    ) -> Obj {
        let f = get_m_lam_0_pap(inst.into_obj(), opt.into_obj(), pure_of(&inst_monad));
        bind_of(&inst_monad).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_opts.get_options().clone(),
            f.into_obj(),
        )
    }

    /// `withInPattern x`: `withOptions (fun o => o.set `_inPattern true) x`.
    #[lean_obj::lean_export("Lean.withInPattern", erased = [0, 1], red_arg(x2, x3))]
    pub fn with_in_pattern(
        with_options: lean_types::lean::data::options::MonadWithOptions<Obj>,
        x: Obj,
    ) -> Obj {
        let with_options = with_options.into_obj();
        static SET_IN_PATTERN: lean_obj::LeanLazy<Obj> = lean_obj::LeanLazy::new(|| {
            in_pattern_lam_0_pap(
                crate::lean_globals::lean::data::kv_map::INST_VALUE_BOOL
                    .get()
                    .clone()
                    .into_obj(),
            )
            .into_obj()
        });
        Closure::from_obj(with_options).into_apply3(Obj::boxed(0), SET_IN_PATTERN.get().clone(), x)
    }

    /// `instMonadWithOptionsOfMonadFunctor`: `withOptions f x := monadMap (withOptions f) x`.
    #[lean_obj::lean_export("Lean.instMonadWithOptionsOfMonadFunctor", erased = [0, 1], red_arg(x2, x3))]
    pub fn inst_monad_with_options_of_monad_functor(
        monad_map: lean_types::init::prelude::MonadFunctor<Obj>,
        with_options: lean_types::lean::data::options::MonadWithOptions<Obj>,
    ) -> lean_types::lean::data::options::MonadWithOptions<Obj> {
        Value::from_obj(
            with_options_lam_1_pap(with_options.into_obj(), monad_map.into_obj()).into_obj(),
        )
    }

    /// `Options.find o k` (`find?`).
    #[lean_obj::lean_export("Lean.Options.find", boxed)]
    pub fn options_find(o: &Options, k: &Name) -> LOption<DataValue> {
        find_q(o, k)
    }

    /// The exported lambdas.
    pub mod lambdas {
        use super::*;

        /// `getBoolOption`'s `_lam_0`.
        #[lean_obj::lean_export("Lean.getBoolOption._redArg._lam_0", boxed)]
        pub fn get_bool_lam_0(k: &Obj, pure: Obj, def_value: u8, opts: &Obj) -> Obj {
            let v = get_bool(Options::cast_ref(opts), Name::cast_ref(k), def_value != 0);
            Closure::from_obj(pure).into_apply2(Obj::boxed(0), Obj::boxed(v as usize))
        }

        /// `getNatOption`'s `_lam_0`.
        #[lean_obj::lean_export("Lean.getNatOption._redArg._lam_0", boxed)]
        pub fn get_nat_lam_0(k: &Obj, pure: Obj, def_value: Obj, opts: &Obj) -> Obj {
            let v = match map(Options::cast_ref(opts))
                .get(quick_cmp, Name::cast_ref(k))
                .map(|v| v.view())
            {
                Some(DataValueView::OfNat { v }) => v.clone().into_obj(),
                _ => def_value,
            };
            Closure::from_obj(pure).into_apply2(Obj::boxed(0), v)
        }

        /// `Option.getM`'s `_lam_0`.
        #[lean_obj::lean_export("Lean.Option.getM._redArg._lam_0", boxed)]
        pub fn get_m_lam_0(inst: Obj, opt: &Obj, pure: Obj, opts: &Obj) -> Obj {
            let v = option_get(
                Value_::from_obj(inst),
                Options::cast_ref(opts),
                LeanOption::cast_ref(opt),
            );
            Closure::from_obj(pure).into_apply2(Obj::boxed(0), v)
        }

        /// `withInPattern`'s `_lam_0`: `o.set `_inPattern true`.
        #[lean_obj::lean_export("Lean.withInPattern._redArg._lam_0")]
        pub fn in_pattern_lam_0(inst: Obj, o: Obj) -> Obj {
            options_set(
                Value_::from_obj(inst),
                Options::from_obj(o),
                marks::IN_PATTERN.name().clone(),
                Obj::boxed(1),
            )
            .into_obj()
        }

        /// `instMonadWithOptionsOfMonadFunctor`'s `_lam_1`: `monadMap (withOptions f) x`.
        #[lean_obj::lean_export("Lean.instMonadWithOptionsOfMonadFunctor._redArg._lam_1", erased = [2])]
        pub fn with_options_lam_1(with_options: Obj, monad_map: Obj, f: Obj, x: Obj) -> Obj {
            let g = with_options_lam_0_pap(with_options, f);
            Closure::from_obj(monad_map).into_apply3(Obj::boxed(0), g.into_obj(), x)
        }

        /// Its `_lam_0`: `withOptions f y`.
        #[lean_obj::lean_export("Lean.instMonadWithOptionsOfMonadFunctor._redArg._lam_0", erased = [2])]
        pub fn with_options_lam_0(with_options: Obj, f: Obj, y: Obj) -> Obj {
            Closure::from_obj(with_options).into_apply3(Obj::boxed(0), f, y)
        }
    }
}

/// `Format.pretty' f o` (src/Lean/Data/Format.lean): `pretty f (format.width.get o)`.
#[lean_obj::lean_export("Lean.Std.Format.pretty'", boxed)]
pub fn format_pretty_prime(
    f: lean_types::init::data::format::basic::Format,
    o: &Options,
) -> LString {
    slean_init::core_data::init::data::format::basic::pretty(
        f,
        &format_get_width(o),
        lean_obj::Nat::small(0),
        lean_obj::Nat::small(0),
    )
}

/// `register_builtin_option <name> : <type> := { defValue, descr }`: its `initFn`,
/// `Option.register name { defValue, descr } (ref := decl_name%)` at the type's `KVMap.Value`
/// (`dv`, the default as a `DataValue`; `value`, the default as the option holds it). The
/// registered declaration is multi-threaded: it lives in the global option table every thread
/// reads, where the original registers closed terms (persistent objects).
fn register_builtin_option(
    name: Name,
    value: Obj,
    dv: DataValue,
    descr: &str,
    r#ref: Name,
) -> Result<LeanOption<Obj>, IoError> {
    let decl = OptionDecl::mk(
        name.clone(),
        r#ref,
        dv,
        LString::new(descr),
        LOption::none(),
    );
    register_option(name.clone(), lean_obj::Shared::new(decl).into_inner())?;
    Ok(LeanOption::mk(name, value))
}

/// [`register_builtin_option`] for a `Bool` option.
pub fn register_builtin_bool_option(
    name: Name,
    def_value: bool,
    descr: &str,
    r#ref: Name,
) -> Result<LeanOption<Obj>, IoError> {
    register_builtin_option(
        name,
        Obj::boxed(def_value as usize),
        DataValue::of_bool(def_value),
        descr,
        r#ref,
    )
}

/// [`register_builtin_option`] for a `Nat` option.
pub fn register_builtin_nat_option(
    name: Name,
    def_value: lean_obj::Nat,
    descr: &str,
    r#ref: Name,
) -> Result<LeanOption<Obj>, IoError> {
    register_builtin_option(
        name,
        def_value.clone().into_obj(),
        DataValue::of_nat(def_value),
        descr,
        r#ref,
    )
}

/// [`register_builtin_option`] for an `Int` option.
pub fn register_builtin_int_option(
    name: Name,
    def_value: lean_obj::Int,
    descr: &str,
    r#ref: Name,
) -> Result<LeanOption<Obj>, IoError> {
    register_builtin_option(
        name,
        def_value.clone().into_obj(),
        DataValue::of_int(def_value),
        descr,
        r#ref,
    )
}

/// [`register_builtin_option`] for a `String` option.
pub fn register_builtin_string_option(
    name: Name,
    def_value: &str,
    descr: &str,
    r#ref: Name,
) -> Result<LeanOption<Obj>, IoError> {
    register_builtin_option(
        name,
        LString::new(def_value).into_obj(),
        DataValue::of_string(LString::new(def_value)),
        descr,
        r#ref,
    )
}

/// `register_builtin_option` blocks' `initFn`s, one line per option, for a module's ported
/// startup code: `builtin_options! { namespace "Lean.Elab"; init_fn_auto_implicit = "autoImplicit":
/// Bool = true, "…"; }` defines `pub fn init_fn_auto_implicit()`, which registers the option
/// (`ref := decl_name%`, the option's constant in the namespace) and returns it. Types: `Bool`,
/// `Nat` (a `u64` literal), `Int` (an `i64` literal), `String` (a `&str`).
#[macro_export]
macro_rules! builtin_options {
    // `private "<M>";`: options declared outside a `public section` of module `M`, whose
    // declarations (the `ref`) are private: `_private.<M>.0.<ns>.<name>` (spec 002 FR24).
    (namespace $ns:tt; private $module:literal; $($(#[$doc:meta])* $init:ident = $name:literal : $ty:ident = $def:expr, $descr:expr;)*) => {$(
        $(#[$doc])*
        #[doc = concat!("`register_builtin_option ", $name, " : ", stringify!($ty), "` (`namespace ", $ns, "`, private to `", $module, "`): its `initFn`.")]
        pub fn $init() -> Result<
            ::lean_types::lean::data::options::Option<::lean_obj::Obj>,
            ::lean_types::init::system::io_error::Error,
        > {
            let n = $crate::lean_name!($name);
            let r = $crate::data::data::options::private_name(
                ::slean_base::name!($module),
                $crate::builtin_options!(@decl $ns, $name),
            );
            $crate::builtin_options!(@register $ty, n, $def, $descr, r)
        }
    )*};
    (namespace $ns:tt; $($(#[$doc:meta])* $init:ident = $name:literal : $ty:ident = $def:expr, $descr:expr;)*) => {$(
        $(#[$doc])*
        #[doc = concat!("`register_builtin_option ", $name, " : ", stringify!($ty), "` (`namespace ", $ns, "`): its `initFn`.")]
        pub fn $init() -> Result<
            ::lean_types::lean::data::options::Option<::lean_obj::Obj>,
            ::lean_types::init::system::io_error::Error,
        > {
            let n = $crate::lean_name!($name);
            let r = $crate::data::names::of($crate::builtin_options!(@decl $ns, $name));
            $crate::builtin_options!(@register $ty, n, $def, $descr, r)
        }
    )*};
    // an option's constant in its namespace, or in none
    (@decl "", $name:literal) => {
        ::slean_base::name!($name)
    };
    (@decl $ns:tt, $name:literal) => {
        ::slean_base::name!(concat!($ns, ".", $name))
    };
    (@register Bool, $n:expr, $def:expr, $descr:expr, $r:expr) => {
        $crate::data::data::options::register_builtin_bool_option($n, $def, $descr, $r)
    };
    (@register Nat, $n:expr, $def:expr, $descr:expr, $r:expr) => {
        $crate::data::data::options::register_builtin_nat_option($n, ::lean_obj::Nat::from_u64($def), $descr, $r)
    };
    (@register String, $n:expr, $def:expr, $descr:expr, $r:expr) => {
        $crate::data::data::options::register_builtin_string_option($n, $def, $descr, $r)
    };
    (@register Int, $n:expr, $def:expr, $descr:expr, $r:expr) => {
        $crate::data::data::options::register_builtin_int_option($n, ::lean_obj::Int::from_i64($def), $descr, $r)
    };
}

/// A deprecated `register_builtin_option <name> : Bool := { defValue, descr, deprecation? := some
/// { since, text? } }`: its `initFn` ([`register_builtin_bool_option`] with the deprecation).
pub fn register_builtin_bool_option_deprecated(
    name: Name,
    def_value: bool,
    descr: &str,
    r#ref: Name,
    since: &str,
    text: Option<&str>,
) -> Result<LeanOption<Obj>, IoError> {
    use lean_types::lean::data::options::{OptionDeprecation, OptionDeprecationApi as _};
    // `OptionDeprecation.newName?` arrived in v4.34 (Lean/Data/Options.lean).
    let deprecation = OptionDeprecation::mk(
        LString::new(since),
        match text {
            Some(t) => LOption::some(LString::new(t)),
            None => LOption::none(),
        },
        LOption::none(),
    );
    let decl = OptionDecl::mk(
        name.clone(),
        r#ref,
        DataValue::of_bool(def_value),
        LString::new(descr),
        LOption::some(deprecation),
    );
    register_option(name.clone(), lean_obj::Shared::new(decl).into_inner())?;
    Ok(LeanOption::mk(name, Obj::boxed(def_value as usize)))
}

/// `instBEq._lam_0 o₁ o₂` (Options.lean:41): `o₁.map.beq o₂.map`, Std's `Const.beq` at
/// `quickCmp` and `BEq DataValue`: equal sizes, and every entry of one found in the other with an
/// equal value. Both maps are ordered by `quickCmp`, so that is their in-order entries equal pairwise.
/// The instance object is FR46's generated constant (a pap of this lambda; spec 016).
#[lean_obj::lean_export("Lean.Options.instBEq._lam_0", boxed)]
pub fn options_beq(o1: Obj, o2: Obj) -> u8 {
    options_beq_bool(o1, o2) as u8
}

fn options_beq_bool(o1: Obj, o2: Obj) -> bool {
    use slean_rt::containers::tree_map::raw;
    let m1 = o1.ctor().expect("an Options").field(0).clone();
    let m2 = o2.ctor().expect("an Options").field(0).clone();
    if raw::size(&m1) != raw::size(&m2) {
        return false;
    }
    let entries = |m: &Obj| {
        raw::foldl(m, Vec::new(), |mut acc: Vec<(Obj, Obj)>, k, v| {
            acc.push((k.clone(), v.clone()));
            acc
        })
    };
    entries(&m1)
        .iter()
        .zip(entries(&m2).iter())
        .all(|((k1, v1), (k2, v2))| {
            Name::cast_ref(k1) == Name::cast_ref(k2)
                && ::lean_types::lean::data::kv_map::lean_inst_beq_data_value_beq::<
                    crate::data::derive_rt::Rt,
                >(DataValue::cast_ref(v1), DataValue::cast_ref(v2))
        })
}

/// `private builtin_initialize optionDeclsRef : IO.Ref OptionDecls ← IO.mkRef (mkNameMap
/// OptionDecl)` (Options.lean:115): its `initFn`, a new reference to the empty map (a tree map's
/// leaf, `box(1)`). It is the first init step the all-Rust binary runs, and an unported one stops
/// every run there ("… is not linked").
#[lean_obj::lean_export(
    "_private.Lean.Data.Options.0.Lean.initFn._@.Lean.Data.Options.2861175937._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_option_decls_ref() -> Result<Obj, lean_types::init::system::io_error::Error> {
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(Obj::boxed(1))
        .as_obj()
        .clone())
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_mkatom(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_mkAtom";
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        fn f_l_lean_name_mkstr4(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr4";
        pap fn p_l_lean_formatkvmap_0() -> lean_obj::closure::Closure = "l_Lean_formatKVMap" / 1;
        pap fn p_l_lean_insttoformatdatavalue_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instToFormatDataValue___lam__0" / 1;
        pap fn p_l_lean_insttoformatprodnamedatavalue_lam_0_0() -> lean_obj::closure::Closure = "l_Lean_instToFormatProdNameDataValue___lam__0" / 1;
        pap fn p_l_lean_options_instbeq_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Options_instBEq___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instInhabitedOptionDecls", module = "Lean.Data.Options")] pub c_l_lean_instinhabitedoptiondecls "Lean.instInhabitedOptionDecls" = { boxed(1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToFormatDataValue", module = "Lean.Data.Format")] pub c_l_lean_insttoformatdatavalue "Lean.instToFormatDataValue" = { obj(p_l_lean_insttoformatdatavalue_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToFormatKVMap", module = "Lean.Data.Format")] pub c_l_lean_insttoformatkvmap "Lean.instToFormatKVMap" = { obj(p_l_lean_formatkvmap_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.instToFormatProdNameDataValue", module = "Lean.Data.Format")] pub c_l_lean_insttoformatprodnamedatavalue "Lean.instToFormatProdNameDataValue" = { obj(p_l_lean_insttoformatprodnamedatavalue_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Option.register._auto_1", module = "Lean.Data.Options")] pub c_l_lean_option_register_auto_1 "Lean.Option.register._auto_1" = { c_l_lean_optiondecl_declname_autoparam_closed_28() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Option.registerBuiltinOption", module = "Lean.Data.Options")] pub c_l_lean_option_registerbuiltinoption "Lean.Option.registerBuiltinOption" = {
        let v1257_x_1 = c_l_lean_option_registerbuiltinoption_closed_28();
        let v1256_x_1 = c_l_lean_option_registerbuiltinoption_closed_31();
        let v1253_x_1 = c_l_lean_option_registerbuiltinoption_closed_28();
        let v1250_x_1 = c_l_lean_option_registerbuiltinoption_closed_24();
        let v1248_x_1 = c_l_lean_option_registerbuiltinoption_closed_21();
        let v1243_x_1 = s("register_builtin_option");
        let v1244_x_1 = ctor(5, [v1243_x_1.clone()], 0).finish();
        let v1238_x_1 = s("visibility");
        let v1239_x_1 = f_l_lean_name_mkstr1(v1238_x_1.clone());
        let v1240_x_1 = ctor(0, [v1239_x_1.clone()], 0).finish();
        let v1240_x_2 = c_l_lean_option_registerbuiltinoption_closed_6();
        let v1241_x_1 = ctor(1, [v1240_x_2.clone(), v1240_x_1.clone()], 0).finish();
        let v1261_x_1 = s("docComment");
        let v1262_x_1 = f_l_lean_name_mkstr1(v1261_x_1.clone());
        let v1236_x_1 = ctor(0, [v1262_x_1.clone()], 0).finish();
        let v1236_x_2 = c_l_lean_option_registerbuiltinoption_closed_6();
        let v1241_x_2 = ctor(1, [v1236_x_2.clone(), v1236_x_1.clone()], 0).finish();
        let v1241_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1244_x_2 = ctor(2, [v1241_x_3.clone(), v1241_x_2.clone(), v1241_x_1.clone()], 0).finish();
        let v1244_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1248_x_2 = ctor(2, [v1244_x_3.clone(), v1244_x_2.clone(), v1244_x_1.clone()], 0).finish();
        let v1248_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1250_x_2 = ctor(2, [v1248_x_3.clone(), v1248_x_2.clone(), v1248_x_1.clone()], 0).finish();
        let v1250_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1253_x_2 = ctor(2, [v1250_x_3.clone(), v1250_x_2.clone(), v1250_x_1.clone()], 0).finish();
        let v1253_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1256_x_2 = ctor(2, [v1253_x_3.clone(), v1253_x_2.clone(), v1253_x_1.clone()], 0).finish();
        let v1256_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1257_x_2 = ctor(2, [v1256_x_3.clone(), v1256_x_2.clone(), v1256_x_1.clone()], 0).finish();
        let v1257_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1258_x_1 = ctor(2, [v1257_x_3.clone(), v1257_x_2.clone(), v1257_x_1.clone()], 0).finish();
        let v1258_x_2 = nat(1022);
        let v1246_x_1 = s("registerBuiltinOption");
        let v1246_x_2 = c_l_lean_option_registerbuiltinoption_closed_0();
        let v1246_x_3 = c_l_lean_optiondecl_declname_autoparam_closed_0();
        let v1258_x_3 = f_l_lean_name_mkstr3(v1246_x_3.clone(), v1246_x_2.clone(), v1246_x_1.clone());
        ctor(3, [v1258_x_3.clone(), v1258_x_2.clone(), v1258_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_option_registerbuiltinoption_closed_0 "Lean.Option.registerBuiltinOption._closed_0" = { s("Option") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_option_registerbuiltinoption_closed_21 "Lean.Option.registerBuiltinOption._closed_21" = {
        let v1247_x_1 = s("ident");
        let x_1 = f_l_lean_name_mkstr1(v1247_x_1.clone());
        ctor(0, [x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_option_registerbuiltinoption_closed_24 "Lean.Option.registerBuiltinOption._closed_24" = { let x_1 = s(" : "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_option_registerbuiltinoption_closed_28 "Lean.Option.registerBuiltinOption._closed_28" = {
        let x_1 = nat(0);
        let v1252_x_1 = s("term");
        let x_2 = f_l_lean_name_mkstr1(v1252_x_1.clone());
        ctor(7, [x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_option_registerbuiltinoption_closed_31 "Lean.Option.registerBuiltinOption._closed_31" = { let x_1 = s(" := "); ctor(5, [x_1.clone()], 0).finish() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_option_registerbuiltinoption_closed_4 "Lean.Option.registerBuiltinOption._closed_4" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_option_registerbuiltinoption_closed_6 "Lean.Option.registerBuiltinOption._closed_6" = { let x_1 = s("optional"); f_l_lean_name_mkstr1(x_1.clone()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Option.registerOption", module = "Lean.Data.Options")] pub c_l_lean_option_registeroption "Lean.Option.registerOption" = {
        let v1266_x_1 = c_l_lean_option_registerbuiltinoption_closed_28();
        let v1265_x_1 = c_l_lean_option_registerbuiltinoption_closed_31();
        let v1275_x_1 = c_l_lean_option_registerbuiltinoption_closed_28();
        let v1274_x_1 = c_l_lean_option_registerbuiltinoption_closed_24();
        let v1273_x_1 = c_l_lean_option_registerbuiltinoption_closed_21();
        let v1271_x_1 = s("register_option");
        let v1272_x_1 = ctor(5, [v1271_x_1.clone()], 0).finish();
        let v1268_x_1 = s("declModifiers");
        let v1269_x_1 = f_l_lean_name_mkstr1(v1268_x_1.clone());
        let v1272_x_2 = ctor(0, [v1269_x_1.clone()], 0).finish();
        let v1272_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1273_x_2 = ctor(2, [v1272_x_3.clone(), v1272_x_2.clone(), v1272_x_1.clone()], 0).finish();
        let v1273_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1274_x_2 = ctor(2, [v1273_x_3.clone(), v1273_x_2.clone(), v1273_x_1.clone()], 0).finish();
        let v1274_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1275_x_2 = ctor(2, [v1274_x_3.clone(), v1274_x_2.clone(), v1274_x_1.clone()], 0).finish();
        let v1275_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1265_x_2 = ctor(2, [v1275_x_3.clone(), v1275_x_2.clone(), v1275_x_1.clone()], 0).finish();
        let v1265_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1266_x_2 = ctor(2, [v1265_x_3.clone(), v1265_x_2.clone(), v1265_x_1.clone()], 0).finish();
        let v1266_x_3 = c_l_lean_option_registerbuiltinoption_closed_4();
        let v1267_x_1 = ctor(2, [v1266_x_3.clone(), v1266_x_2.clone(), v1266_x_1.clone()], 0).finish();
        let v1267_x_2 = nat(1022);
        let v1264_x_1 = s("registerOption");
        let v1264_x_2 = c_l_lean_option_registerbuiltinoption_closed_0();
        let v1264_x_3 = c_l_lean_optiondecl_declname_autoparam_closed_0();
        let v1267_x_3 = f_l_lean_name_mkstr3(v1264_x_3.clone(), v1264_x_2.clone(), v1264_x_1.clone());
        ctor(3, [v1267_x_3.clone(), v1267_x_2.clone(), v1267_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.OptionDecl.declName._autoParam", module = "Lean.Data.Options")] pub c_l_lean_optiondecl_declname_autoparam "Lean.OptionDecl.declName._autoParam" = { c_l_lean_optiondecl_declname_autoparam_closed_28() } }
    lean_obj::lean_const! { pub(crate) c_l_lean_optiondecl_declname_autoparam_closed_0 "Lean.OptionDecl.declName._autoParam._closed_0" = { s("Lean") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_optiondecl_declname_autoparam_closed_1 "Lean.OptionDecl.declName._autoParam._closed_1" = { s("Parser") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_optiondecl_declname_autoparam_closed_10 "Lean.OptionDecl.declName._autoParam._closed_10" = { s("exact") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_optiondecl_declname_autoparam_closed_2 "Lean.OptionDecl.declName._autoParam._closed_2" = { s("Tactic") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_optiondecl_declname_autoparam_closed_28 "Lean.OptionDecl.declName._autoParam._closed_28" = {
        let v1283_x_1 = s("decl_name%");
        let v1284_x_1 = f_l_lean_mkatom(v1283_x_1.clone());
        let v1284_x_2 = c_l_lean_optiondecl_declname_autoparam_closed_5();
        let v1285_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1284_x_2.clone()).push(v1284_x_1.clone()));
        let v1281_x_1 = s("declName");
        let v1281_x_2 = s("Term");
        let v1281_x_3 = c_l_lean_optiondecl_declname_autoparam_closed_1();
        let v1281_x_4 = c_l_lean_optiondecl_declname_autoparam_closed_0();
        let v1285_x_2 = f_l_lean_name_mkstr4(v1281_x_4.clone(), v1281_x_3.clone(), v1281_x_2.clone(), v1281_x_1.clone());
        let v1285_x_3 = boxed(2);
        let v1286_x_1 = ctor(1, [v1285_x_3.clone(), v1285_x_2.clone(), v1285_x_1.clone()], 0).finish();
        let v1277_x_1 = c_l_lean_optiondecl_declname_autoparam_closed_10();
        let v1278_x_1 = f_l_lean_mkatom(v1277_x_1.clone());
        let v1278_x_2 = c_l_lean_optiondecl_declname_autoparam_closed_5();
        let v1286_x_2 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1278_x_2.clone()).push(v1278_x_1.clone()));
        let v1287_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1286_x_2.clone()).push(v1286_x_1.clone()));
        let v1276_x_1 = c_l_lean_optiondecl_declname_autoparam_closed_10();
        let v1276_x_2 = c_l_lean_optiondecl_declname_autoparam_closed_2();
        let v1276_x_3 = c_l_lean_optiondecl_declname_autoparam_closed_1();
        let v1276_x_4 = c_l_lean_optiondecl_declname_autoparam_closed_0();
        let v1287_x_2 = f_l_lean_name_mkstr4(v1276_x_4.clone(), v1276_x_3.clone(), v1276_x_2.clone(), v1276_x_1.clone());
        let v1287_x_3 = boxed(2);
        let v1288_x_1 = ctor(1, [v1287_x_3.clone(), v1287_x_2.clone(), v1287_x_1.clone()], 0).finish();
        let v1288_x_2 = c_l_lean_optiondecl_declname_autoparam_closed_5();
        let v1289_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1288_x_2.clone()).push(v1288_x_1.clone()));
        let v1298_x_1 = s("null");
        let v1289_x_2 = f_l_lean_name_mkstr1(v1298_x_1.clone());
        let v1289_x_3 = boxed(2);
        let v1290_x_1 = ctor(1, [v1289_x_3.clone(), v1289_x_2.clone(), v1289_x_1.clone()], 0).finish();
        let v1290_x_2 = c_l_lean_optiondecl_declname_autoparam_closed_5();
        let v1291_x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1290_x_2.clone()).push(v1290_x_1.clone()));
        let v1296_x_1 = s("tacticSeq1Indented");
        let v1296_x_2 = c_l_lean_optiondecl_declname_autoparam_closed_2();
        let v1296_x_3 = c_l_lean_optiondecl_declname_autoparam_closed_1();
        let v1296_x_4 = c_l_lean_optiondecl_declname_autoparam_closed_0();
        let v1291_x_2 = f_l_lean_name_mkstr4(v1296_x_4.clone(), v1296_x_3.clone(), v1296_x_2.clone(), v1296_x_1.clone());
        let v1291_x_3 = boxed(2);
        let v1292_x_1 = ctor(1, [v1291_x_3.clone(), v1291_x_2.clone(), v1291_x_1.clone()], 0).finish();
        let v1292_x_2 = c_l_lean_optiondecl_declname_autoparam_closed_5();
        let x_1 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v1292_x_2.clone()).push(v1292_x_1.clone()));
        let v1294_x_1 = s("tacticSeq");
        let v1294_x_2 = c_l_lean_optiondecl_declname_autoparam_closed_2();
        let v1294_x_3 = c_l_lean_optiondecl_declname_autoparam_closed_1();
        let v1294_x_4 = c_l_lean_optiondecl_declname_autoparam_closed_0();
        let x_2 = f_l_lean_name_mkstr4(v1294_x_4.clone(), v1294_x_3.clone(), v1294_x_2.clone(), v1294_x_1.clone());
        let x_3 = boxed(2);
        ctor(1, [x_3.clone(), x_2.clone(), x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_optiondecl_declname_autoparam_closed_5 "Lean.OptionDecl.declName._autoParam._closed_5" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Options.instBEq", module = "Lean.Data.Options")] pub c_l_lean_options_instbeq "Lean.Options.instBEq" = { obj(p_l_lean_options_instbeq_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Options.instInhabited", module = "Lean.Data.Options")] pub c_l_lean_options_instinhabited "Lean.Options.instInhabited" = { let v1300_x_1 = 0u8; let v1300_x_2 = boxed(1); ctor(0, [v1300_x_2.clone()], 1).u8(0, v1300_x_1).finish() } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "options/derived.rs"]
pub mod derived;
