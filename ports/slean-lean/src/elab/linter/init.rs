//! Port of Lean v4.36.0's `src/Lean/Linter/Init.lean` (Copyright Lars König, Apache 2.0) on
//! lean-obj's safe API: reading linter options (`getLinterAll`, `getLinterValue`,
//! `isLinterEnabledByOptions`, `LinterOptions.getSet`), which every linter runs on every command.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::Options;
use lean_types::lean::linter::init::{LinterOptions, LinterOptionsApi};
use lean_types::prelude::*;

use crate::core::rt::names::name;

/// `o.get? n` at `Bool`: the option's value when it is set to a Boolean.
pub fn get_bool_q(o: &Options, n: &Name) -> Option<bool> {
    match crate::data::data::options::find_q(o, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => Some(v),
            _ => None,
        },
        None => None,
    }
}

/// `o.get n defValue` at `Bool`.
pub fn get_bool(o: &Options, n: &Name, def: bool) -> bool {
    match crate::data::data::options::find_q(o, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => v,
            _ => def,
        },
        None => def,
    }
}

/// `LinterOptions.getSet o opt` by the option's name: the linter sets the option belongs to.
pub fn get_set(o: &LinterOptions, opt_name: &Name) -> Vec<Name> {
    use lean_obj::Value as _;
    use slean_rt::containers::TreeMapExt as _;
    // `NameMap.find?` (a `Std.TreeMap Name _ Name.quickCmp`), looked up in place: no `Option`
    // object built for the answer.
    type Sets = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, LArray<Name>>;
    match Sets::cast_ref(o.linter_sets()).get(slean_rt::containers::name::quick_cmp, opt_name) {
        Some(a) => a.iter().cloned().collect(),
        None => Vec::new(),
    }
}

/// `getLinterAll o defValue`.
pub fn get_linter_all(o: &LinterOptions, def: bool) -> bool {
    get_bool(o.to_options(), &name(&["linter", "all"]), def)
}

fn any_set_on(o: &LinterOptions, sets: &[Name]) -> bool {
    sets.iter()
        .any(|n| get_bool_q(o.to_options(), n) == Some(true))
}

/// `getLinterValue opt o`: the option, else `linter.all`, else whether a set enabling it is on,
/// else its default.
pub fn get_linter_value(opt_name: &Name, def_value: bool, o: &LinterOptions) -> bool {
    let all_default = any_set_on(o, &get_set(o, opt_name)) || def_value;
    get_bool(o.to_options(), opt_name, get_linter_all(o, all_default))
}

/// `isLinterEnabledByOptions name o`.
pub fn is_linter_enabled_by_options(n: &Name, o: &LinterOptions) -> bool {
    let all_default = any_set_on(o, &get_set(o, n));
    get_bool(o.to_options(), n, get_linter_all(o, all_default))
}

// ---------------------------------------------------------------------------------------------
// Linter sets (Init.lean: insertLinterSetEntry, addBuiltinLinterSet, LinterOptions.getSet)

type LinterSets = lean_types::lean_std::data::tree_map::basic::TreeMap<Name, LArray<Name>>;
type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;

lean_obj::global! {
    /// `builtinLinterSetsRef : IO.Ref (Array (Name × NameSet))`.
    pub static BUILTIN_LINTER_SETS_REF: lean_obj::Obj = "l_Lean_Linter_builtinLinterSetsRef";
}

/// `insertLinterSetEntry map setName options`: `setName` added to the sets of every linter of
/// `options`, in order.
pub fn insert_linter_set_entry(map: LinterSets, set_name: &Name, options: &NameSet) -> LinterSets {
    use slean_rt::containers::tree_map::TreeMapExt;
    use slean_rt::containers::tree_set::TreeSetExt;
    let cmp = slean_rt::containers::name::quick_cmp;
    options.foldl(map, |map, linter| {
        let sets = map
            .get(cmp, linter)
            .cloned()
            .unwrap_or_default()
            .push(set_name.clone());
        map.insert(cmp, linter.clone(), sets)
    })
}

/// `addBuiltinLinterSet setName linterNames`.
pub fn add_builtin_linter_set(
    set_name: Name,
    linter_names: NameSet,
) -> Result<(), lean_types::init::system::io_error::Error> {
    type Entries = LArray<lean_types::Prod<Name, NameSet>>;
    let r = lean_obj::monad::LeanRef::<Entries>::new(BUILTIN_LINTER_SETS_REF.get().clone())
        .ok_or_else(|| {
            slean_init::system::init::system::io_error::user_error(LString::new("not an IO.Ref"))
        })?;
    r.modify(|a| a.push(lean_types::Prod::new(set_name, linter_names)));
    Ok(())
}

/// Port entries of the linter sets.
pub mod set_entries {
    use super::*;

    /// `insertLinterSetEntry`.
    #[lean_obj::lean_export("Lean.Linter.insertLinterSetEntry")]
    pub fn insert_linter_set_entry(
        map: lean_obj::Obj,
        set_name: Name,
        options: NameSet,
    ) -> lean_obj::Obj {
        super::insert_linter_set_entry(LinterSets::from_obj(map), &set_name, &options).into_obj()
    }
    /// `addBuiltinLinterSet`.
    #[lean_obj::lean_export("Lean.Linter.addBuiltinLinterSet", io, boxed)]
    pub fn add_builtin_linter_set(
        set_name: Name,
        linter_names: NameSet,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        super::add_builtin_linter_set(set_name, linter_names)
    }
    /// `LinterOptions.getSet o opt`.
    #[lean_obj::lean_export("Lean.Linter.LinterOptions.getSet", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed), red_arg_boxed)]
    pub fn get_set(
        o: &LinterOptions,
        opt: &lean_types::lean::data::options::Option<lean_obj::Obj>,
    ) -> LArray<Name> {
        use lean_types::lean::data::options::OptionApi as _;
        LArray::from_vec(super::get_set(o, opt.name()))
    }
}

// ---------------------------------------------------------------------------------------------
// Environment linter options and the linter tag (Init.lean: addEnvLinterOption,
// linterMessageTag, MessageData.isLinterMessage)

lean_obj::global! {
    /// `envLinterOptionsRef : IO.Ref (Array (Lean.Option Bool))`.
    pub static ENV_LINTER_OPTIONS_REF: lean_obj::Obj = "l_Lean_Linter_envLinterOptionsRef";
}

/// `addEnvLinterOption opt`.
pub fn add_env_linter_option(
    opt: lean_obj::Obj,
) -> Result<(), lean_types::init::system::io_error::Error> {
    let r = lean_obj::monad::LeanRef::<LArray<lean_obj::Obj>>::new(
        ENV_LINTER_OPTIONS_REF.get().clone(),
    )
    .ok_or_else(|| {
        slean_init::system::init::system::io_error::user_error(LString::new("not an IO.Ref"))
    })?;
    r.modify(|a| a.push(opt));
    Ok(())
}

/// `linterMessageTag`: `Lean.Linter._linter`.
pub fn linter_message_tag() -> Name {
    ["Lean", "Linter", "_linter"]
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)))
}

/// `MessageData.isLinterMessage msg`: tagged by `logLint`.
pub fn is_linter_message(msg: &lean_types::lean::message::MessageData) -> bool {
    let tag = linter_message_tag();
    crate::elab::linter::unused_variables::message_has_tag(msg, &|n| *n == tag)
}

/// Port entries of the environment linter options and the linter tag.
pub mod tag_entries {
    use super::*;

    /// `addEnvLinterOption`.
    #[lean_obj::lean_export("Lean.Linter.addEnvLinterOption", io, boxed)]
    pub fn add_env_linter_option(
        opt: lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        super::add_env_linter_option(opt.into_obj())
    }
    /// `linterMessageTag`.
    #[lean_obj::lean_export("Lean.Linter.linterMessageTag", module = "Lean.Linter.Init")]
    pub fn linter_message_tag() -> Name {
        super::linter_message_tag()
    }
    /// `MessageData.isLinterMessage`.
    #[lean_obj::lean_export("Lean.MessageData.isLinterMessage", boxed)]
    pub fn is_linter_message(msg: lean_types::lean::message::MessageData) -> bool {
        super::is_linter_message(&msg)
    }
}

lean_obj::global! {
    /// `envLinterSnapshotExt : MapDeclarationExtension EnvLinterSnapshot` (registered at startup).
    pub static ENV_LINTER_SNAPSHOT_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_obj::Obj> =
        "l_Lean_Linter_envLinterSnapshotExt";
}

/// `getEnvLinterSnapshotEntry? env declName optName` (src/Lean/Linter/Init.lean):
/// `envLinterSnapshotExt.find? env declName >>= (·.find? optName)` (`find?`'s defaults:
/// `asyncMode := ext.toEnvExtension.asyncMode`, `level := .exported`).
#[lean_obj::lean_export("Lean.Linter.getEnvLinterSnapshotEntry?", boxed)]
pub fn get_env_linter_snapshot_entry_q(
    env: lean_types::lean::environment::LeanEnvironment,
    decl_name: Name,
    opt_name: &Name,
) -> lean_types::Option<lean_types::Boxed<bool>> {
    use lean_obj::Value as _;
    use lean_types::init::prelude::{Inhabited, InhabitedApi as _};
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    use slean_rt::containers::name::quick_cmp;
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let ext = ENV_LINTER_SNAPSHOT_EXT.get();
    let mode = PersistentEnvExtension::<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj>::cast_ref(
        ext.as_obj(),
    )
    .to_env_extension()
    .async_mode()
    .clone();
    // `Inhabited EnvLinterSnapshot` (`NameMap Bool`): `{}`
    let inst = Inhabited::mk(lean_obj::Obj::boxed(1));
    let snap = crate::env::env_extension::map_find(
        inst,
        ext,
        env,
        decl_name,
        &mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
    );
    let Some(snap) = snap.get() else {
        return lean_types::Option::none();
    };
    let map = lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, lean_types::Boxed<bool>>::from_obj(snap.clone());
    match map.get(quick_cmp, opt_name) {
        Some(b) => lean_types::Option::some(b.clone()),
        None => lean_types::Option::none(),
    }
}

// ---------------------------------------------------------------------------------------------
// The monad-generic readers and loggers (Init.lean: Options.toLinterOptions, getLinterOptions,
// logLint, logLintIf), through the caller's dictionaries.

lean_obj::global! {
    /// `Lean.Linter.linterSetsExt`.
    pub static LINTER_SETS_EXT: lean_obj::Obj = "l_Lean_Linter_linterSetsExt";
    /// `Lean.Linter.instInhabitedLinterSetsState.default`.
    pub static INST_INHABITED_LINTER_SETS_STATE_DEFAULT: lean_obj::Obj =
        "l_Lean_Linter_instInhabitedLinterSetsState_default";
}

/// A dictionary's field `i` (a class with several fields is a constructor object).
fn dict_field(d: &lean_obj::Obj, i: usize) -> lean_obj::Obj {
    match d.ctor() {
        Some(c) => c.field(i).clone(),
        None => unreachable!("a type class dictionary"),
    }
}

/// `(linterSetsExt.getState env).merged`: the environment's linter sets (the extension's own
/// async mode).
pub fn linter_sets_of(env: lean_types::lean::environment::LeanEnvironment) -> lean_obj::Obj {
    use lean_types::lean::environment::{
        EnvExtensionApi as _, PersistentEnvExtension, PersistentEnvExtensionApi as _,
    };
    let ext: PersistentEnvExtension<lean_obj::Obj, lean_obj::Obj, lean_obj::Obj> =
        PersistentEnvExtension::from_obj(LINTER_SETS_EXT.get().clone());
    let mode = ext.to_env_extension().async_mode().clone();
    let state: lean_obj::Obj = crate::env::environment::persistent_get_state(
        lean_types::init::prelude::Inhabited::from_obj(
            INST_INHABITED_LINTER_SETS_STATE_DEFAULT.get().clone(),
        ),
        &ext,
        env,
        &mode,
        Name::anonymous(),
        false,
    );
    dict_field(&state, 0)
}

/// `o.toLinterOptions` (`[Monad m] [MonadEnv m]`): `getEnv`, then `pure` the options with the
/// environment's merged linter sets.
pub fn to_linter_options_generic(
    monad: &lean_types::init::prelude::Monad<lean_obj::Obj>,
    menv: &lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    o: Options,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    let get_env = dict_field(menv.obj(), 0);
    let k = lean_obj::closure::Closure::from_fn_with(
        vec![monad.clone().into_obj(), o.into_obj()],
        1,
        |caps, args| {
            let env = args.into_iter().next().expect("the environment");
            let sets = linter_sets_of(lean_obj::Value::from_obj(env));
            let lo = LinterOptions::mk(
                Options::cast_ref(&caps[1]).clone(),
                lean_obj::Value::from_obj(sets),
            );
            crate::meta::generic::monad_pure(
                lean_types::init::prelude::Monad::cast_ref(&caps[0]),
                lo.into_obj(),
            )
        },
    );
    crate::meta::generic::monad_bind(monad, get_env, k)
}

/// `getLinterOptions` (`[Monad m] [MonadOptions m] [MonadEnv m]`): `getOptions`, then
/// `toLinterOptions`.
pub fn get_linter_options_generic(
    monad: &lean_types::init::prelude::Monad<lean_obj::Obj>,
    mopts: &lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    menv: &lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    use lean_types::lean::data::options::MonadOptionsApi as _;
    let get_options = mopts.get_options().clone();
    let k = lean_obj::closure::Closure::from_fn_with(
        vec![monad.clone().into_obj(), menv.clone().into_obj()],
        1,
        |caps, args| {
            let o = args.into_iter().next().expect("the options");
            to_linter_options_generic(
                lean_types::init::prelude::Monad::cast_ref(&caps[0]),
                lean_types::lean::environment::MonadEnv::cast_ref(&caps[1]),
                lean_obj::Value::from_obj(o),
            )
        },
    );
    crate::meta::generic::monad_bind(monad, get_options, k)
}

/// `logLint linterOption stx msg` (`[Monad m] [MonadLog m] [AddMessageContext m] [MonadOptions
/// m]`): a warning at `stx`, its message `msg` with the note on disabling the option, tagged with
/// the linter tag and the option's name, and originating at `stx`.
pub fn log_lint_generic(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    mlog: lean_types::lean::log::MonadLog<lean_obj::Obj>,
    amc: lean_types::lean::message::AddMessageContext<lean_obj::Obj>,
    mopts: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    opt: &lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    stx: lean_types::init::prelude::Syntax,
    msg: lean_types::lean::message::MessageData,
) -> lean_obj::Obj {
    use lean_types::lean::data::options::OptionApi as _;
    let msg = lint_message(opt.name().clone(), stx.clone(), msg);
    crate::env::log::log_warning_at(monad, mlog, amc, mopts, stx, msg)
}

/// `logLint`'s warning: `msg` with the note on disabling the option, tagged with the linter tag
/// and the option's name, and originating at `stx` (for the callers' own `logWarningAt stx`).
pub fn lint_message(
    opt_name: Name,
    stx: lean_types::init::prelude::Syntax,
    msg: lean_types::lean::message::MessageData,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let s =
        |t: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(t));
    let disable = MessageData::compose(
        MessageData::compose(
            s("This linter can be disabled with `set_option "),
            crate::data::vocab::message::message_of_name(opt_name.clone()),
        ),
        s(" false`"),
    );
    let body = MessageData::compose(msg, crate::data::vocab::message::message_note(disable));
    let tagged = MessageData::tagged(
        opt_name,
        MessageData::tagged(crate::elab::linter::init::linter_message_tag(), body),
    );
    MessageData::of_originating_syntax(stx, tagged)
}

/// `logLintIf linterOption stx msg` (`… [MonadEnv m]`): `getLinterOptions`, then `logLint` when
/// the option is on (`getLinterValue`), else `pure ()`.
#[allow(clippy::too_many_arguments)]
pub fn log_lint_if_generic(
    monad: lean_types::init::prelude::Monad<lean_obj::Obj>,
    mlog: lean_types::lean::log::MonadLog<lean_obj::Obj>,
    amc: lean_types::lean::message::AddMessageContext<lean_obj::Obj>,
    mopts: lean_types::lean::data::options::MonadOptions<lean_obj::Obj>,
    menv: lean_types::lean::environment::MonadEnv<lean_obj::Obj>,
    opt: lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
    stx: lean_types::init::prelude::Syntax,
    msg: lean_types::lean::message::MessageData,
) -> lean_obj::Obj {
    use lean_obj::Value as _;
    let get = get_linter_options_generic(&monad, &mopts, &menv);
    let k = lean_obj::closure::Closure::from_fn_with(
        vec![
            monad.clone().into_obj(),
            mlog.into_obj(),
            amc.into_obj(),
            mopts.into_obj(),
            opt.into_obj(),
            stx.into_obj(),
            msg.into_obj(),
        ],
        1,
        |caps, args| {
            let (mlog, amc, mopts, stx, msg) = (
                caps[1].take(),
                caps[2].take(),
                caps[3].take(),
                caps[5].take(),
                caps[6].take(),
            );
            let lo = args.into_iter().next().expect("the linter options");
            let opt = lean_types::lean::data::options::Option::<lean_types::Boxed<bool>>::cast_ref(
                &caps[4],
            );
            let monad = lean_types::init::prelude::Monad::cast_ref(&caps[0]);
            if crate::elab::linter::entries::get_linter_value(opt, LinterOptions::cast_ref(&lo)) {
                log_lint_generic(
                    monad.clone(),
                    lean_obj::Value::from_obj(mlog),
                    lean_obj::Value::from_obj(amc),
                    lean_obj::Value::from_obj(mopts),
                    opt,
                    lean_obj::Value::from_obj(stx),
                    lean_obj::Value::from_obj(msg),
                )
            } else {
                crate::meta::generic::monad_pure(monad, lean_obj::Obj::boxed(0))
            }
        },
    );
    crate::meta::generic::monad_bind(&monad, get, k)
}

/// The generic entries' exported forms.
pub mod generic_entries {
    use super::*;
    use lean_obj::Obj;

    /// `Options.toLinterOptions o`.
    #[lean_obj::lean_export("Lean.Options.toLinterOptions", erased = [0], red_arg(x1, x2, x3))]
    pub fn to_linter_options(
        monad: lean_types::init::prelude::Monad<Obj>,
        menv: lean_types::lean::environment::MonadEnv<Obj>,
        o: Options,
    ) -> Obj {
        to_linter_options_generic(&monad, &menv, o)
    }
    /// `getLinterOptions`.
    #[lean_obj::lean_export("Lean.Linter.getLinterOptions", erased = [0], red_arg(x1, x2, x3))]
    pub fn get_linter_options(
        monad: lean_types::init::prelude::Monad<Obj>,
        mopts: lean_types::lean::data::options::MonadOptions<Obj>,
        menv: lean_types::lean::environment::MonadEnv<Obj>,
    ) -> Obj {
        get_linter_options_generic(&monad, &mopts, &menv)
    }
    /// `logLint linterOption stx msg`.
    #[lean_obj::lean_export("Lean.Linter.logLint", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7))]
    pub fn log_lint(
        monad: lean_types::init::prelude::Monad<Obj>,
        mlog: lean_types::lean::log::MonadLog<Obj>,
        amc: lean_types::lean::message::AddMessageContext<Obj>,
        mopts: lean_types::lean::data::options::MonadOptions<Obj>,
        opt: lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
        stx: lean_types::init::prelude::Syntax,
        msg: lean_types::lean::message::MessageData,
    ) -> Obj {
        log_lint_generic(monad, mlog, amc, mopts, &opt, stx, msg)
    }
    /// `logLintIf linterOption stx msg`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.Linter.logLintIf", erased = [0], red_arg(x1, x2, x3, x4, x5, x6, x7, x8))]
    pub fn log_lint_if(
        monad: lean_types::init::prelude::Monad<Obj>,
        mlog: lean_types::lean::log::MonadLog<Obj>,
        amc: lean_types::lean::message::AddMessageContext<Obj>,
        mopts: lean_types::lean::data::options::MonadOptions<Obj>,
        menv: lean_types::lean::environment::MonadEnv<Obj>,
        opt: lean_types::lean::data::options::Option<lean_types::Boxed<bool>>,
        stx: lean_types::init::prelude::Syntax,
        msg: lean_types::lean::message::MessageData,
    ) -> Obj {
        log_lint_if_generic(monad, mlog, amc, mopts, menv, opt, stx, msg)
    }
}
