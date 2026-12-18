//! Startup code of `Lean.Compiler.LCNF.PhaseExt` (`src/Lean/Compiler/LCNF/PhaseExt.lean`): the
//! `builtin_initialize` blocks that create its extensions through `mkOrderedDeclSetExt`,
//! `mkDeclExt` and `mkSigDeclExt` (`name := decl_name%`). Ported by kernel for compiler-ir's
//! startup work. PublicDeclsExt's is in slean-compiler-ir, with its module.

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Obj, Shared, Value as _};
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::compiler::lcnf::basic::Purity;
use lean_types::lean::compiler::lcnf::compiler_m::Phase;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;

crate::static_name! {
    BASE_EXT = "Lean.Compiler.LCNF.baseExt";
    MONO_EXT = "Lean.Compiler.LCNF.monoExt";
    IMPURE_SIG_EXT = "Lean.Compiler.LCNF.impureSigExt";
}

/// `Phase.impure` (an enumeration passed unboxed).
const PHASE_IMPURE: u8 = 2;

/// `← mkOrderedDeclSetExt`: a replayable set of declaration names with their insertion order.
fn ordered_decl_set_ext() -> Result<Obj, IoError> {
    crate::compiler_ir::compiler::lcnf::public_decls_ext::mk_ordered_decl_set_ext()
        .map(|e| e.into_obj())
}

/// `private builtin_initialize baseTransparentDeclsExt : EnvExtension (List Name × NameSet) ←
/// mkOrderedDeclSetExt`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.PhaseExt.3496178540._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_base_transparent_decls_ext() -> Result<Obj, IoError> {
    ordered_decl_set_ext()
}

/// `private builtin_initialize monoTransparentDeclsExt : EnvExtension (List Name × NameSet) ←
/// mkOrderedDeclSetExt`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.PhaseExt.1977385844._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_mono_transparent_decls_ext() -> Result<Obj, IoError> {
    ordered_decl_set_ext()
}

/// `private builtin_initialize impureTransparentDeclsExt : EnvExtension (List Name × NameSet) ←
/// mkOrderedDeclSetExt`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.PhaseExt.975450157._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_impure_transparent_decls_ext() -> Result<Obj, IoError> {
    ordered_decl_set_ext()
}

/// `builtin_initialize declOrderExt : EnvExtension (List Name × NameSet) ← mkOrderedDeclSetExt`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.PhaseExt.2540780834._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_decl_order_ext() -> Result<Obj, IoError> {
    ordered_decl_set_ext()
}

/// `builtin_initialize baseExt : DeclExt .pure ← mkDeclExt .base`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.PhaseExt.1453085006._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_base_ext() -> Result<Obj, IoError> {
    mk_decl_ext(
        Phase::Base,
        Shared::new(BASE_EXT.get().clone()).into_inner(),
    )
}

/// `builtin_initialize monoExt : DeclExt .pure ← mkDeclExt .mono`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.PhaseExt.3223139564._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_mono_ext() -> Result<Obj, IoError> {
    mk_decl_ext(
        Phase::Mono,
        Shared::new(MONO_EXT.get().clone()).into_inner(),
    )
}

/// `builtin_initialize impureSigExt : SigExt .impure ← mkSigDeclExt .impure`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.PhaseExt.346366741._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_impure_sig_ext() -> Result<Obj, IoError> {
    mk_sig_decl_ext(
        Phase::Impure,
        Shared::new(IMPURE_SIG_EXT.get().clone()).into_inner(),
    )
}

crate::static_name! {
    IMPURE_EXT = "Lean.Compiler.LCNF.impureExt";
}

lean_obj::import! {
    /// `replayFn phase` (its type argument erased): the closure the compiled code builds.
    pap fn replay_fn_pap(t: Obj, phase: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_PhaseExt_0__Lean_Compiler_LCNF_replayFn___boxed" / 6;
    /// `statsFn` at a purity (its type argument erased): the closure the compiled code builds.
    pap fn stats_fn_pap(pu: Obj, t: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_LCNF_PhaseExt_0__Lean_Compiler_LCNF_statsFn___boxed" / 3;
}

lean_obj::global! {
    /// `instBEqName` (`Name.beq`).
    pub static NAME_BEQ: Obj = "l_Lean_Name_instBEq";
    /// `instHashableName` (`Name.hash`).
    pub static NAME_HASHABLE: Obj = "l_Lean_instHashableName";
}

/// `pure s` as an `IO` action (`mkDeclExt._lam_4`, over `s`): the `mkInitial := pure {}` closure
/// `mkDeclExt`'s extensions and `impureExt` share. Applied to the world, it returns
/// `EST.Out.ok s` (constructor 0, one field).
fn pure_initial(s: Obj) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_fn_with(vec![s], 1, |caps, _world| {
        Obj::new_ctor(0, [caps[0].clone()], 0).finish()
    })
}

/// `builtin_initialize impureExt : EnvExtension (DeclExtState .impure) ← registerEnvExtension
/// (mkInitial := pure {}) (asyncMode := .sync) (replay? := some (replayFn .impure))`: its `initFn`
/// (`name := decl_name%`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.initFn._@.Lean.Compiler.LCNF.PhaseExt.882283628._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_impure_ext() -> Result<Obj, IoError> {
    use lean_obj::Value as _;
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    type DeclExtState = lean_types::lean::data::persistent_hash_map::PersistentHashMap<
        lean_types::init::prelude::Name,
        Obj,
    >;
    let initial = pure_initial(DeclExtState::empty().into_obj());
    let replay = replay_fn_pap(Obj::boxed(0), Obj::boxed(PHASE_IMPURE as usize));
    crate::env::environment::register_env_extension(
        initial.into_obj(),
        lean_types::Option::some(replay.into_obj()),
        AsyncMode::sync(),
        IMPURE_EXT.get().clone(),
        false,
        false,
    )
    .map(|e| e.into_obj())
}

/// `mkDeclExt phase name` (PhaseExt.lean): `registerPersistentEnvExtension` of a phase's
/// declarations (`DeclExt`), ported so that `baseExt`'s and `monoExt`'s `initFn`s run without the
/// compiled module (the all-Rust binary has no original to forward to).
#[lean_obj::lean_export("Lean.Compiler.LCNF.mkDeclExt", io, boxed, repr(x0 = u8))]
pub fn mk_decl_ext(phase: Phase, name: Name) -> Result<Obj, IoError> {
    mk_ext(phase, name, true)
}

/// `mkSigDeclExt phase name` (PhaseExt.lean): `mkDeclExt`'s extension of a phase's signatures
/// (`SigExt`, `impureSigExt`), every public one exported as it is.
#[lean_obj::lean_export("Lean.Compiler.LCNF.mkSigDeclExt", io, boxed, repr(x0 = u8))]
pub fn mk_sig_decl_ext(phase: Phase, name: Name) -> Result<Obj, IoError> {
    mk_ext(phase, name, false)
}

type DeclExtState = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, Obj>;

/// The entry's name: a `Decl`'s `toSignature.name`, a `Signature`'s `name`.
fn entry_name(entry: &Obj, decl: bool) -> &Name {
    let sig: &Obj = if decl {
        entry.ctor().expect("a structure").field(0)
    } else {
        entry
    };
    Name::cast_ref(sig.ctor().expect("a structure").field(0))
}

/// The state's values in `foldl` order (`sortedEntries`' array before its sort).
fn entries(state: &Obj) -> Vec<Obj> {
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    DeclExtState::cast_ref(state).foldl(Vec::new(), |mut a, _, v| {
        a.push(v.clone());
        a
    })
}

/// `sortedEntries s lt` (PhaseExt.lean, private): the state's values, `Array.qsort`ed by `lt`
/// (Lean's quicksort, so that entries `lt` does not order end where Lean's puts them).
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.sortedEntries", erased = [1], boxed, red_arg(x2 borrowed, x3), red_arg_boxed, repr(x0 = u8))]
pub fn sorted_entries(_pu: Purity, state: &Obj, lt: Obj) -> LArray<Obj> {
    let lt = <Closure as lean_obj::Value>::cast_ref(&lt);
    let mut all = entries(state);
    crate::data::util::misc::lean_qsort(&mut all, &mut |a, b| {
        lt.apply2(a.clone(), b.clone()).unbox() == Some(1)
    });
    LArray::from_vec(all)
}

/// `sortedEntries s declLt` (`sigLt`): by `Name.quickLt` of the entries' names.
fn sorted_by_name(state: &Obj, decl: bool) -> Vec<Obj> {
    let mut all = entries(state);
    crate::data::util::misc::lean_qsort(&mut all, &mut |a, b| {
        slean_rt::containers::name::quick_cmp(entry_name(a, decl), entry_name(b, decl))
            == std::cmp::Ordering::Less
    });
    all
}

/// `statsFn s := format "number of local entries: " ++ format numEntries` (PhaseExt.lean,
/// private).
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.statsFn", erased = [1], boxed, red_arg(x2 borrowed), red_arg_boxed, repr(x0 = u8))]
pub fn stats_fn(_pu: Purity, state: &Obj) -> Format {
    use lean_types::init::data::format::basic::FormatApi as _;
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let n = DeclExtState::cast_ref(state).foldl(0usize, |c, _, _| c + 1);
    Format::append(
        Format::text(LString::new("number of local entries: ")),
        Format::text(LString::new(&n.to_string())),
    )
}

/// `replayFn phase oldState newState _ otherState := PersistentHashMap.foldlNewEntries (·.insert
/// · ·) newState oldState otherState` (PhaseExt.lean, private): the entries `newState` added
/// since `oldState`, inserted into `otherState` in `foldl`'s order.
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.PhaseExt.0.Lean.Compiler.LCNF.replayFn", erased = [0], boxed, red_arg(x2 borrowed, x3 borrowed, x5), red_arg_boxed, repr(x1 = u8))]
pub fn replay_fn(
    _phase: Phase,
    old: &Obj,
    new: &Obj,
    _names: &lean_types::List<Name>,
    other: Obj,
) -> Obj {
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let insert = Closure::from_fn(3, |args| {
        let mut args = args.into_iter();
        let (acc, k, v) = (
            args.next().expect("the state"),
            args.next().expect("the key"),
            args.next().expect("the value"),
        );
        DeclExtState::from_obj(acc)
            .insert(Name::from_obj(k), v)
            .into_obj()
    });
    crate::data::data::persistent_hash_map::foldl_new_entries_unsafe(
        lean_types::init::prelude::BEq::from_obj(NAME_BEQ.get().clone()),
        lean_types::init::prelude::Hashable::from_obj(NAME_HASHABLE.get().clone()),
        insert.into_obj(),
        crate::data::data::persistent_hash_map::PMap::from_obj(new.clone()),
        crate::data::data::persistent_hash_map::PMap::from_obj(old.clone()),
        other,
    )
}

/// `mkDeclExt` (`decl`) and `mkSigDeclExt`: `registerPersistentEnvExtension { name, mkInitial :=
/// pure {}, addImportedFn := fun _ => pure {}, addEntryFn := fun s e => s.insert e.name e,
/// exportEntriesFnEx, statsFn, asyncMode := .sync, replay? := some (replayFn phase) }`, the
/// descriptor built as the compiled `mkDeclExt` builds it (`statsFn` and `replayFn phase` as the
/// same partial applications; `exportEntriesFn := fun _ => #[]`, its default).
fn mk_ext(phase: Phase, name: Name, decl: bool) -> Result<Obj, IoError> {
    use lean_types::containers::{ListApi as _, OptionApi as _};
    use lean_types::lean::environment::{
        AsyncMode, AsyncModeApi as _, PersistentEnvExtensionDescr,
        PersistentEnvExtensionDescrApi as _,
    };
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    // The phase as passed unboxed, and its `toPurity` (`.pure` for base and mono).
    let (code, purity) = match phase {
        Phase::Base => (0u8, 0usize),
        Phase::Mono => (1, 0),
        Phase::Impure => (PHASE_IMPURE, 1),
    };
    let empty = DeclExtState::empty().into_obj();
    // `mkInitial := pure {}` (`_lam_4` over `{}`).
    let mk_initial = pure_initial(empty.clone());
    // `addImportedFn := fun _ => pure {}` (`_lam_5` over `{}`: the imported entries, the import
    // context and the world).
    let add_imported = Closure::from_fn_with(vec![empty], 3, |caps, _args| {
        Obj::new_ctor(0, [caps[0].clone()], 0).finish()
    });
    // `addEntryFn := fun s e => s.insert e.name e` (`_lam_0`).
    let add_entry = Closure::from_fn(2, move |args| {
        let mut args = args.into_iter();
        let (s, e) = (
            args.next().expect("the state"),
            args.next().expect("the entry"),
        );
        let n = entry_name(&e, decl).clone();
        DeclExtState::from_obj(s).insert(n, e).into_obj()
    });
    // `exportEntriesFnEx env s` (`_lam_3`): every entry for this module's own use, the public ones
    // exported, a declaration not transparent in `phase` with its body replaced by
    // `.extern { entries := [.opaque] }`.
    let export_ex = Closure::from_fn(2, move |args| {
        use lean_types::lean::compiler::extern_attr::{
            ExternAttrData, ExternAttrDataApi as _, ExternEntry, ExternEntryApi as _,
        };
        use lean_types::lean::compiler::lcnf::basic::{
            Decl, DeclApi as _, DeclValue, DeclValueApi as _,
        };
        let mut args = args.into_iter();
        let env = LeanEnvironment::from_obj(args.next().expect("the environment"));
        let s = args.next().expect("the state");
        let phase = match code {
            0 => Phase::Base,
            1 => Phase::Mono,
            _ => Phase::Impure,
        };
        let all = sorted_by_name(&s, decl);
        let exported: Vec<Obj> =
            all.iter()
                .filter(|e| {
                    crate::compiler_ir::compiler::lcnf::public_decls_ext::is_decl_public(
                        &env,
                        entry_name(e, decl),
                    )
                })
                .map(|e| {
                    if !decl
                        || crate::compiler::lcnf::phase_ext::is_decl_transparent(
                            env.clone(),
                            phase.clone(),
                            entry_name(e, decl),
                        )
                    {
                        e.clone()
                    } else {
                        let opaque = DeclValue::r#extern(ExternAttrData::mk(
                            lean_types::List::cons(ExternEntry::opaque(), lean_types::List::nil()),
                        ));
                        Decl::from_obj(e.clone()).with_value(opaque).into_obj()
                    }
                })
                .collect();
        let exported = LArray::from_vec(exported).into_obj();
        // `{ exported, server := exported, «private» := all }`
        Obj::new_ctor(
            0,
            [exported.clone(), exported, LArray::from_vec(all).into_obj()],
            0,
        )
        .finish()
    });
    let stats = stats_fn_pap(Obj::boxed(purity), Obj::boxed(0));
    let replay = replay_fn_pap(Obj::boxed(0), Obj::boxed(code as usize));
    let core = lean_types::lean::environment::PersistentEnvExtensionDescrCore::<Obj, Obj, Obj>::mk(
        name,
        mk_initial.into_obj(),
        add_imported.into_obj(),
        add_entry.into_obj(),
        export_ex.into_obj(),
        stats.into_obj(),
        AsyncMode::sync(),
        lean_types::Option::some(replay.into_obj()),
        false,
        false,
    );
    // `exportEntriesFn := fun _ => #[]` (`_lam_1`).
    let export = Closure::from_fn(1, |_| LArray::<Obj>::from_vec(Vec::new()).into_obj());
    let descr = PersistentEnvExtensionDescr::<Obj, Obj, Obj>::mk(core, export.into_obj());
    crate::env::environment::register_persistent_env_extension_unsafe(
        &lean_types::init::prelude::Inhabited::from_obj(Obj::boxed(0)),
        descr,
    )
    .map(|e| e.into_obj())
    .map_err(|e| IoError::from_obj(e.into_obj()))
}
