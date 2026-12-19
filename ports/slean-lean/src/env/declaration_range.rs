//! Lean/DeclarationRange.lean: a declaration's ranges, from the `declRangeExt` map extension
//! (this module's entries and the imported modules') or the builtin table `builtinDeclRanges`.
//! The monad-generic forms run over the caller's `Monad`, `MonadEnv` and `MonadLiftT BaseIO`
//! instances, as compiled code does; their continuations are Lean closures whose Lean values are
//! captures (`Dict::bind_with`, spec 003 FR13).

use crate::data::monad::Dict;
use crate::env::env_extension::{map_contains, map_find, map_insert};
use lean_obj::closure::Closure;
use lean_obj::monad::LeanRef;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, Monad, MonadLiftT, MonadLiftTApi, Name};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::declaration_range::DeclarationRanges;
use lean_types::lean::env_extension::MapDeclarationExtension;
use lean_types::lean::environment::{
    AsyncMode, LeanEnvironment, MonadEnv, MonadEnvApi, OLeanLevel,
};
use lean_types::prelude::*;
use slean_rt::containers::name::quick_cmp;

fn unit() -> Obj {
    Obj::boxed(0)
}

fn name_cmp(a: &Obj, b: &Obj) -> std::cmp::Ordering {
    quick_cmp(Name::cast_ref(a), Name::cast_ref(b))
}

/// `declRangeExt`.
fn ext() -> MapDeclarationExtension<Obj> {
    MapDeclarationExtension::<Obj>::cast_ref(
        crate::lean_globals::lean::declaration_range::DECL_RANGE_EXT
            .get()
            .as_obj(),
    )
    .clone()
}

/// The `Inhabited DeclarationRanges` instance `find?` and `contains` take (and never read).
fn inhabited() -> Inhabited<Obj> {
    Inhabited::<Obj>::from_obj(unit())
}

/// `addBuiltinDeclarationRanges declName declRanges`:
/// `builtinDeclRanges.modify (·.insert declName declRanges)`.
#[lean_obj::lean_export("Lean.addBuiltinDeclarationRanges", io, boxed)]
pub fn add_builtin_declaration_ranges(
    decl_name: Name,
    decl_ranges: DeclarationRanges,
) -> Result<(), IoError> {
    LeanRef::<Obj>::new(
        crate::lean_globals::lean::declaration_range::BUILTIN_DECL_RANGES
            .get()
            .clone(),
    )
    .expect("builtinDeclRanges: an IO.Ref")
    .modify(|m| {
        slean_rt::containers::tree_map::raw::insert(
            &name_cmp,
            m,
            decl_name.into_obj(),
            decl_ranges.into_obj(),
        )
    });
    Ok(())
}

/// `addDeclarationRanges declName declRanges`: nothing for an anonymous name (partial syntax) or
/// a name with ranges already (on this branch, `asyncMode := .local`), otherwise
/// `modifyEnv (declRangeExt.insert · declName declRanges)`.
#[lean_obj::lean_export("Lean.addDeclarationRanges", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn add_declaration_ranges(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    decl_name: Name,
    decl_ranges: DeclarationRanges,
) -> Obj {
    let d = Dict::new(&monad);
    if crate::data::data::name::is_anonymous(&decl_name) {
        return d.pure(unit());
    }
    let get_env = menv.get_env().clone();
    let caps = vec![
        monad.into_obj(),
        menv.into_obj(),
        decl_name.into_obj(),
        decl_ranges.into_obj(),
    ];
    d.bind_with(get_env, caps, |c, env| {
        let d = Dict::of(&c[0]);
        // v4.36 ignores a second write; up to v4.35 the ranges are inserted again (Lean's
        // `MapDeclarationExtension.insert` overwrote then).
        {
            let decl = Name::cast_ref(&c[2]).clone();
            let env = LeanEnvironment::from_obj(env);
            if map_contains(inhabited(), &ext(), env, decl, &AsyncMode::local()) {
                return d.pure(unit());
            }
        };
        let insert = Closure::from_fn_with(vec![c[2].clone(), c[3].clone()], 1, |c, mut args| {
            let env = LeanEnvironment::from_obj(args.remove(0));
            map_insert(
                ext(),
                env,
                Name::cast_ref(&c[0]).clone(),
                c[1].clone(),
                false,
            )
            .into_obj()
        });
        Closure::cast_ref(MonadEnv::<Obj>::cast_ref(&c[1]).modify_env()).apply1(insert.into_obj())
    })
}

/// `findDeclarationRangesCore? declName` on `env`: the exported level's entry, else the server
/// level's (private definitions imported with `import all`).
fn find_core(env: LeanEnvironment, decl: Name) -> lean_types::Option<Obj> {
    let ext = ext();
    let mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let exported = map_find(
        inhabited(),
        &ext,
        env.clone(),
        decl.clone(),
        &mode,
        OLeanLevel::Exported,
    );
    if exported.get().is_some() {
        return exported;
    }
    map_find(inhabited(), &ext, env, decl, &mode, OLeanLevel::Server)
}

/// `findDeclarationRangesCore? declName`: `return find? (level := .exported) (← getEnv) declName
/// <|> find? (level := .server) (← getEnv) declName`.
#[lean_obj::lean_export("Lean.findDeclarationRangesCore?", erased = [0], red_arg(x1, x2, x3))]
pub fn find_declaration_ranges_core_q(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    decl_name: Name,
) -> Obj {
    let d = Dict::new(&monad);
    let get_env = menv.get_env().clone();
    d.bind_with(
        get_env,
        vec![monad.into_obj(), decl_name.into_obj()],
        |c, env| {
            let r = find_core(
                LeanEnvironment::from_obj(env),
                Name::cast_ref(&c[1]).clone(),
            );
            Dict::of(&c[0]).pure(r.into_obj())
        },
    )
}

/// `findDeclarationRanges? declName`: the ranges of the declaration, or of its parent for an
/// auxiliary recursor, a `noConfusion` or a recursor (`isRec` runs first, as its `←` is lifted
/// out of the condition), else the builtin table's.
#[lean_obj::lean_export("Lean.findDeclarationRanges?", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn find_declaration_ranges_q(
    monad: Monad<Obj>,
    menv: MonadEnv<Obj>,
    lift: MonadLiftT<Obj, Obj>,
    decl_name: Name,
) -> Obj {
    let d = Dict::new(&monad);
    let get_env = menv.get_env().clone();
    let caps = vec![
        monad.into_obj(),
        menv.into_obj(),
        lift.into_obj(),
        decl_name.into_obj(),
    ];
    d.bind_with(get_env, caps, |c, env| {
        let d = Dict::of(&c[0]);
        let is_rec = crate::env::monad_env::is_rec(
            Monad::<Obj>::cast_ref(&c[0]).clone(),
            MonadEnv::<Obj>::cast_ref(&c[1]).clone(),
            Name::cast_ref(&c[3]).clone(),
        );
        let mut caps = c.to_vec();
        caps.push(env);
        d.bind_with(is_rec, caps, |c, is_rec| {
            let d = Dict::of(&c[0]);
            let decl = Name::cast_ref(&c[3]).clone();
            let env = LeanEnvironment::cast_ref(&c[4]).clone();
            let parent = crate::core::aux_recursor::is_aux_recursor(env.clone(), decl.clone())
                || crate::core::aux_recursor::is_no_confusion(env.clone(), decl.clone())
                || is_rec.unbox().unwrap_or(0) != 0;
            let key = if parent {
                crate::data::data::name::get_prefix(&decl)
            } else {
                decl
            };
            let ranges = find_core(env, key);
            if ranges.get().is_some() {
                return d.pure(ranges.into_obj());
            }
            // `return (← builtinDeclRanges.get (m := BaseIO)).find? declName`
            let get = Closure::from_fn_with(
                vec![
                    crate::lean_globals::lean::declaration_range::BUILTIN_DECL_RANGES
                        .get()
                        .clone(),
                ],
                1,
                |c, _| {
                    LeanRef::<Obj>::new(c[0].clone())
                        .expect("builtinDeclRanges: an IO.Ref")
                        .get()
                },
            );
            let lifted = Closure::cast_ref(MonadLiftT::<Obj, Obj>::cast_ref(&c[2]).monad_lift())
                .apply2(unit(), get.into_obj());
            d.bind_with(lifted, vec![c[0].clone(), c[3].clone()], |c, m| {
                let found = slean_rt::containers::tree_map::raw::get_entry(&name_cmp, &m, &c[1])
                    .map(|(_, v)| v.clone());
                Dict::of(&c[0]).pure(lean_types::Option::<Obj>::from_option(found).into_obj())
            })
        })
    })
}

/// `findDeclarationRanges? declName` at the environment `env`, for direct-style `CoreM` callers
/// (`declareBuiltinDocStringAndRanges`): the steps of [`find_declaration_ranges_q`], the builtin
/// table read directly (added by kernel perf for `Lean.BuiltinDocAttr`).
pub fn find_declaration_ranges_env(env: LeanEnvironment, decl: &Name) -> Option<Obj> {
    let parent = crate::core::aux_recursor::is_aux_recursor(env.clone(), decl.clone())
        || crate::core::aux_recursor::is_no_confusion(env.clone(), decl.clone())
        || crate::env::monad_env::is_rec_core(env.clone(), decl.clone());
    let key = if parent {
        crate::data::data::name::get_prefix(decl)
    } else {
        decl.clone()
    };
    if let Some(r) = find_core(env, key).get() {
        return Some(r.clone());
    }
    let table = LeanRef::<Obj>::new(
        crate::lean_globals::lean::declaration_range::BUILTIN_DECL_RANGES
            .get()
            .clone(),
    )
    .expect("builtinDeclRanges: an IO.Ref")
    .get();
    slean_rt::containers::tree_map::raw::get_entry(&name_cmp, &table, decl.as_obj())
        .map(|(_, v)| v.clone())
}
