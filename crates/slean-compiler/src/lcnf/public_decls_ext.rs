//! Ports of `Lean.Compiler.LCNF.PublicDeclsExt` and `Lean.Compiler.LCNF.ConfigOptions`
//! (`src/Lean/Compiler/LCNF/{PublicDeclsExt,ConfigOptions}.lean`, Copyright Lean FRO, Apache
//! 2.0) on lean-obj's safe API: the module system's set of public compiled declarations, and the
//! code generator's options.

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::lcnf::config_options::ConfigOptions;
use lean_types::lean::data::options::Options;
use lean_types::lean::environment::{
    EnvExtension, EnvExtensionApi as _, EnvironmentHeaderApi as _, LeanEnvironment,
};
use lean_types::prelude::*;

lean_obj::global! {
    /// `publicDeclsExt : EnvExtension (List Name × NameSet)`.
    pub static PUBLIC_DECLS_EXT: Obj = "l___private_Lean_Compiler_LCNF_PublicDeclsExt_0__Lean_Compiler_LCNF_publicDeclsExt";
}

lean_obj::import! {
    fn name_set_insert(s: Obj, n: Name) -> Obj = "l_Lean_NameSet_insert";
    fn name_set_contains(s: &Obj, n: &Name) -> bool = "l_Lean_NameSet_contains";
    fn panic_unlogged_write(ext: EnvExtension<Obj>, env: &LeanEnvironment) -> LeanEnvironment =
        "l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite"(_, ext, env);
    fn modify_state_core(ext: EnvExtension<Obj>, env: LeanEnvironment, f: Obj, async_mode: &lean_types::lean::environment::AsyncMode, async_decl: Name, check: bool) -> LeanEnvironment =
        "l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore"(_, ext, env, f, async_mode, async_decl, check);
}

fn ext() -> EnvExtension<Obj> {
    EnvExtension::<Obj>::from_obj(PUBLIC_DECLS_EXT.get().clone())
}

slean_core::static_name! {
    MK_ORDERED_DECL_SET_EXT = "Lean.Compiler.LCNF.mkOrderedDeclSetExt";
}

/// `mkOrderedDeclSetExt`: `registerEnvExtension (mkInitial := pure ([], {})) (asyncMode := .sync)
/// (replay? := some …)`, named by `decl_name%` after this definition (as are all five extensions
/// it makes: publicDeclsExt, declOrderExt and PhaseExt's three transparency sets). Ported so that
/// their `initFn`s run without the compiled module (the all-Rust binary has no original to forward
/// to).
pub fn mk_ordered_decl_set_ext() -> Result<
    EnvExtension<
        lean_types::Prod<
            lean_types::List<Name>,
            lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
        >,
    >,
    lean_types::init::system::io_error::Error,
> {
    use lean_containers::tree_set::TreeSetExt as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    // `pure ([], {})`: the same closed term on every call.
    let initial = lean_types::Prod::<lean_types::List<Name>, TreeSet<Name>>::new(
        lean_types::List::nil(),
        TreeSet::empty(),
    )
    .into_obj();
    let mk_initial = Closure::from_fn_with(vec![initial], 1, |caps, _world| {
        lean_obj::closure::est_out(Ok(caps[0].clone()))
    });
    let replay = Closure::from_fn(4, |args| {
        let mut args = args.into_iter();
        let (old, new, _new_consts, s) = (
            args.next().expect("oldState"),
            args.next().expect("newState"),
            args.next().expect("newConsts"),
            args.next().expect("the state"),
        );
        ordered_decl_set_replay(&old, &new, s)
    });
    slean_env::environment::register_env_extension(
        mk_initial.into_obj(),
        lean_types::Option::some(replay.into_obj()),
        AsyncMode::sync(),
        MK_ORDERED_DECL_SET_EXT.get().clone(),
        false,
        false,
    )
    .map(|e| EnvExtension::from_obj(e.into_obj()))
}

/// `mkOrderedDeclSetExt`'s `replay?`: `fun oldState newState _ s => (takeNewEntriesRev newState.1
/// oldState.1).foldl (init := s) fun s n => if s.2.contains n then s else (n :: s.1, if
/// newState.2.contains n then s.2.insert n else s.2)`.
fn ordered_decl_set_replay(old: &Obj, new: &Obj, s: Obj) -> Obj {
    let field = |o: &Obj, i: usize| o.ctor().expect("a pair").field(i).clone();
    let new_entries = lean_types::List::<Obj>::from_obj(field(new, 0));
    let old_entries = lean_types::List::<Obj>::from_obj(field(old, 0));
    let new_set = field(new, 1);
    let mut s = s;
    for n in slean_env::environment::take_new_entries_rev(&new_entries, &old_entries).iter() {
        let n = Name::cast_ref(n);
        let set = field(&s, 1);
        if name_set_contains(&set, n) {
            continue;
        }
        let set = if name_set_contains(&new_set, n) {
            name_set_insert(set, n.clone())
        } else {
            set
        };
        let names = lean_types::List::<Obj>::from_obj(field(&s, 0));
        s = lean_types::Prod::<lean_types::List<Obj>, Obj>::new(
            lean_types::List::cons(n.clone().into_obj(), names),
            set,
        )
        .into_obj();
    }
    s
}
/// Whether the ordered declaration set `ext` (an `EnvExtension (List Name × NameSet)` of
/// `mkOrderedDeclSetExt`: publicDeclsExt, PhaseExt's transparency sets) holds `n` in `env`:
/// `(ext.getState env).2.contains n`, its default `([], {})`.
pub(crate) fn decl_set_contains(env: &LeanEnvironment, e: &EnvExtension<Obj>, n: &Name) -> bool {
    let inst = lean_types::init::prelude::Inhabited::<Obj>::from_obj(
        lean_types::Prod::<lean_types::List<Name>, Obj>::new(
            lean_types::List::nil(),
            Obj::boxed(1),
        )
        .into_obj(),
    );
    let st = lean_calls::lean::environment::get_state_unsafe::<Obj>(
        &inst,
        e,
        env.clone(),
        e.async_mode(),
        Name::anonymous(),
        false,
    );
    let set = st.ctor().unwrap().field(1).clone();
    name_set_contains(&set, n)
}

/// `ext.modifyState env f` for an untyped `EnvExtension` (`EnvExtension.modifyState` with its
/// defaults: the extension's `asyncMode`, no `asyncDecl`, the writes logged): an unlogged
/// write panics as Lean's does, then `modifyStateCore`.
pub(crate) fn env_ext_modify_state(
    env: LeanEnvironment,
    e: &EnvExtension<Obj>,
    f: Closure,
) -> LeanEnvironment {
    let env = if e.log_writes() {
        panic_unlogged_write(e.clone(), &env)
    } else {
        env
    };
    modify_state_core(
        e.clone(),
        env,
        f.into_obj(),
        e.async_mode(),
        Name::anonymous(),
        true,
    )
}

/// `ext.modifyState env fun s => (n :: s.1, s.2.insert n)` for an ordered declaration set.
pub(crate) fn decl_set_insert(
    env: LeanEnvironment,
    e: &EnvExtension<Obj>,
    n: Name,
) -> LeanEnvironment {
    let f = Closure::from_fn_with(vec![n.into_obj()], 1, |caps, a| {
        let n = <Name as lean_obj::Value>::cast_ref(&caps[0]);
        let s = a[0].ctor().unwrap();
        let (fst, snd) = (s.field(0).clone(), s.field(1).clone());
        let names =
            lean_types::List::<Name>::cons(n.clone(), lean_types::List::<Name>::from_obj(fst));
        lean_types::Prod::<lean_types::List<Name>, Obj>::new(names, name_set_insert(snd, n.clone()))
            .into_obj()
    });
    env_ext_modify_state(env, e, f)
}

/// `isDeclPublic env declName`.
pub fn is_decl_public(env: &LeanEnvironment, decl_name: &Name) -> bool {
    if !lean_calls::lean::environment::header(env).is_module() {
        return true;
    }
    // `.str n "_boxed" => n`.
    let infer_for = match decl_name.view() {
        NameView::Str { pre, str } if str.as_str() == "_boxed" => pre.clone(),
        _ => decl_name.clone(),
    };
    decl_set_contains(env, &ext(), &infer_for)
}

/// `setDeclPublic env declName`.
pub fn set_decl_public(env: LeanEnvironment, decl_name: Name) -> LeanEnvironment {
    if is_decl_public(&env, &decl_name) {
        return env;
    }
    decl_set_insert(env, &ext(), decl_name)
}

fn opt_nat(opts: &Options, parts: &[&str], default: usize) -> Nat {
    let n = parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
    Nat::small(slean_core::rt::options::get_nat(opts, &n, default))
}

fn opt_bool(opts: &Options, parts: &[&str], default: bool) -> bool {
    let n = parts
        .iter()
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
    slean_core::rt::options::get_bool(opts, &n, default)
}

/// `toConfigOptions opts`.
pub fn to_config_options(opts: &Options) -> ConfigOptions {
    use lean_types::lean::compiler::lcnf::config_options::ConfigOptionsApi as _;
    ConfigOptions::mk(
        opt_nat(opts, &["compiler", "small"], 1),
        opt_nat(opts, &["compiler", "maxRecInline"], 1),
        opt_nat(opts, &["compiler", "maxRecInlineIfReduce"], 16),
        opt_bool(opts, &["compiler", "checkTypes"], false),
        opt_bool(opts, &["compiler", "extract_closed"], true),
        opt_nat(opts, &["compiler", "maxRecSpecialize"], 64),
        opt_bool(opts, &["compiler", "reuse"], true),
    )
}

/// Port entries of `Lean.Compiler.LCNF.PublicDeclsExt` and `Lean.Compiler.LCNF.ConfigOptions`.
pub mod entries {
    use super::*;

    /// `isDeclPublic`.
    pub fn is_decl_public(env: LeanEnvironment, decl_name: &Name) -> bool {
        super::is_decl_public(&env, decl_name)
    }
    /// `setDeclPublic`.
    pub fn set_decl_public(env: LeanEnvironment, decl_name: Name) -> LeanEnvironment {
        super::set_decl_public(env, decl_name)
    }
    /// `toConfigOptions`.
    pub fn to_config_options(opts: &Options) -> ConfigOptions {
        super::to_config_options(opts)
    }
}
