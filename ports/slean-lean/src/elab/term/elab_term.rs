//! Port of Lean v4.36.0's `src/Lean/Elab/Term.lean` (Copyright (c) 2019 Microsoft Corporation,
//! Apache 2.0; authors Leonardo de Moura, Sebastian Ullrich): `Term.expandDeclId`, the builtin
//! incremental elaborators and `isIncrementalElab`. Its `builtin_initialize`s are startup code.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::monad::TermM;

type TermResult<T> = Result<T, Exception>;

/// `Term.expandDeclId currNamespace currLevelNames declId modifiers`: `Elab.expandDeclId`, an
/// error when the short name is a section variable's.
#[lean_obj::lean_export("Lean.Elab.Term.expandDeclId", boxed)]
pub fn expand_decl_id(
    m: &mut TermM<'_>,
    curr_namespace: Name,
    curr_level_names: lean_types::List<Name>,
    decl_id: &Syntax,
    modifiers: &lean_types::lean::elab::decl_modifiers::Modifiers,
) -> TermResult<lean_types::lean::elab::decl_modifiers::ExpandDeclIdResult> {
    use lean_types::lean::elab::decl_modifiers::ExpandDeclIdResultApi as _;
    use lean_types::lean::elab::term::term_elab_m::ContextApi as _;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use slean_rt::containers::tree_map::TreeMapExt as _;
    let r = crate::elab::decl_modifiers::expand_decl_id(
        m,
        curr_namespace,
        curr_level_names,
        decl_id,
        modifiers,
    )?;
    let short = r.short_name().clone();
    let section_vars = lean_types::lean_std::data::tree_map::basic::TreeMap::<Name, Obj>::cast_ref(
        m.ctx().section_vars(),
    );
    if section_vars.contains(slean_rt::containers::name::quick_cmp, &short) {
        let s = |t: &str| {
            crate::data::vocab::message_format::string_to_message_data_port(lean_obj::LString::new(
                t,
            ))
        };
        let msg = MessageData::compose(
            MessageData::compose(
                s("invalid declaration name `"),
                crate::data::vocab::message::message_of_name(short),
            ),
            s("`, there is a section variable with the same name"),
        );
        return crate::elab::term::term_elab_m::throw_error(m, msg);
    }
    Ok(r)
}

/// `addBuiltinIncrementalElab decl`: `decl` added to the builtin incremental elaborators.
#[lean_obj::lean_export("Lean.Elab.addBuiltinIncrementalElab", io, boxed)]
pub fn add_builtin_incremental_elab(
    decl: Name,
) -> Result<(), lean_types::init::system::io_error::Error> {
    let r = lean_obj::monad::LeanRef::<Obj>::new(
        crate::lean_globals::lean::elab::term::BUILTIN_INCREMENTAL_ELABS
            .get()
            .clone(),
    )
    .expect("builtinIncrementalElabs is a reference");
    r.modify(|s| {
        crate::data::data::name_map::basic::name_set_insert(Value::from_obj(s), decl).into_obj()
    });
    Ok(())
}

mod incremental_paps {
    lean_obj::import! {
        pub pap fn read_builtins(r: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_isIncrementalElab___redArg___lam__0___boxed" / 2;
        pub pap fn contains(decl: lean_obj::Obj, to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_isIncrementalElab___redArg___lam__1___boxed" / 3;
        pub pap fn has_tag(decl: lean_obj::Obj, to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_isIncrementalElab___redArg___lam__2" / 3;
        pub pap fn or_tagged(inst_env: lean_obj::Obj, to_bind: lean_obj::Obj, f: lean_obj::Obj, to_pure: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Elab_isIncrementalElab___redArg___lam__3___boxed" / 5;
    }
}

/// `isIncrementalElab`'s `builtinIncrementalElabs.get` (its `_lam_0`, an `IO` action).
#[lean_obj::lean_export("Lean.Elab.isIncrementalElab._redArg._lam_0", world, boxed)]
pub fn is_incremental_elab_read_builtins(r: &Obj) -> Obj {
    let s = lean_obj::monad::LeanRef::<Obj>::new(r.clone())
        .expect("builtinIncrementalElabs is a reference")
        .get();
    lean_obj::closure::est_out(Ok::<Obj, Obj>(s))
}

/// `isIncrementalElab`'s `return s.contains decl` (its `_lam_1`).
#[lean_obj::lean_export("Lean.Elab.isIncrementalElab._redArg._lam_1", boxed)]
pub fn is_incremental_elab_contains(decl: &Obj, to_pure: Obj, s: &Obj) -> Obj {
    let b = crate::data::data::name_map::basic::name_set_contains(
        Value::cast_ref(s),
        Name::cast_ref(decl),
    );
    Closure::from_obj(to_pure).into_apply(vec![Obj::boxed(0), Obj::boxed(b as usize)])
}

/// `isIncrementalElab`'s `return incrementalAttr.hasTag env decl` (its `_lam_2`).
#[lean_obj::lean_export("Lean.Elab.isIncrementalElab._redArg._lam_2")]
pub fn is_incremental_elab_has_tag(decl: Obj, to_pure: Obj, env: Obj) -> Obj {
    let b = crate::env::attributes::has_tag(
        crate::lean_globals::lean::elab::term::INCREMENTAL_ATTR.get(),
        Value::from_obj(env),
        Name::from_obj(decl),
    );
    Closure::from_obj(to_pure).into_apply(vec![Obj::boxed(0), Obj::boxed(b as usize)])
}

/// `isIncrementalElab`'s `<||>` (its `_lam_3`): `true` when builtin, else the tag check.
#[lean_obj::lean_export("Lean.Elab.isIncrementalElab._redArg._lam_3", boxed)]
pub fn is_incremental_elab_or_tagged(
    inst_env: Obj,
    to_bind: Obj,
    f: Obj,
    to_pure: Obj,
    b: u8,
) -> Obj {
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi as _};
    if b != 0 {
        return Closure::from_obj(to_pure).into_apply(vec![Obj::boxed(0), Obj::boxed(1)]);
    }
    let get_env = MonadEnv::<Obj>::cast_ref(&inst_env).get_env().clone();
    Closure::from_obj(to_bind).into_apply(vec![Obj::boxed(0), Obj::boxed(0), get_env, f])
}

/// `isIncrementalElab decl` without its erased monad (its `_redArg`): whether `decl` is a builtin
/// incremental elaborator or tagged `@[incremental]`.
#[lean_obj::lean_export("Lean.Elab.isIncrementalElab._redArg")]
pub fn is_incremental_elab_red_arg(
    inst_monad: Obj,
    inst_env: Obj,
    inst_lift_io: Obj,
    decl: Obj,
) -> Obj {
    use lean_types::init::prelude::{ApplicativeApi as _, Monad, MonadApi as _};
    let m = Monad::<Obj>::cast_ref(&inst_monad);
    let (to_bind, to_pure) = (
        m.to_bind().clone().into_obj(),
        m.to_applicative().to_pure().clone().into_obj(),
    );
    let read = incremental_paps::read_builtins(
        crate::lean_globals::lean::elab::term::BUILTIN_INCREMENTAL_ELABS
            .get()
            .clone(),
    );
    let x = Closure::from_obj(inst_lift_io).into_apply(vec![Obj::boxed(0), read.into_obj()]);
    let k1 = incremental_paps::contains(decl.clone(), to_pure.clone());
    let y = Closure::cast_ref(&to_bind).apply(vec![Obj::boxed(0), Obj::boxed(0), x, k1.into_obj()]);
    let f2 = incremental_paps::has_tag(decl, to_pure.clone());
    let k3 = incremental_paps::or_tagged(inst_env, to_bind.clone(), f2.into_obj(), to_pure);
    Closure::from_obj(to_bind).into_apply(vec![Obj::boxed(0), Obj::boxed(0), y, k3.into_obj()])
}

/// `isIncrementalElab decl` (its erased monad dropped).
#[lean_obj::lean_export("Lean.Elab.isIncrementalElab", erased = [0])]
pub fn is_incremental_elab_entry(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<Obj>,
    inst_lift_io: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    decl: Name,
) -> Obj {
    is_incremental_elab_red_arg(
        inst_monad.into_obj(),
        inst_env.into_obj(),
        inst_lift_io.into_obj(),
        decl.into_obj(),
    )
}
