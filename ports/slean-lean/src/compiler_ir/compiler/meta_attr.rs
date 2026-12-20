//! Port of `Lean.Compiler.MetaAttr` (`src/Lean/Compiler/MetaAttr.lean`): `meta` declarations and
//! the IR phases a declaration is accessible in. `metaExt`'s registration (its `initFn`) is Rust
//! too; `declMetaExt`'s stays Lean's.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name, NameApi, NameView};
use lean_types::lean::declaration::ConstantInfoView;
use lean_types::lean::env_extension::SimplePersistentEnvExtensionDescrApi as _;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{
    EnvExtensionApi, LeanEnvironment, OLeanLevel, PersistentEnvExtension, PersistentEnvExtensionApi,
};
use lean_types::lean::setup::IRPhases;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{Option as LOption, OptionApi, ProdApi};
use slean_rt::containers::TreeSetExt;
use slean_rt::containers::name::quick_cmp;

type Ext = PersistentEnvExtension<Obj, Obj, Obj>;

fn ext_of(o: &Obj) -> &Ext {
    Ext::cast_ref(o)
}

/// The extension's own async mode (`ext.toEnvExtension.asyncMode`).
fn async_mode_of(o: &Obj) -> lean_types::lean::environment::AsyncMode {
    ext_of(o).to_env_extension().async_mode().clone()
}

/// `Lean.markMeta`: `metaExt.tag env declName`.
#[lean_obj::lean_export("Lean.markMeta")]
pub fn mark_meta(env: LeanEnvironment, decl_name: Name) -> LeanEnvironment {
    crate::env::env_extension::tag(
        crate::lean_globals::lean::compiler::meta_attr::META_EXT
            .get()
            .clone(),
        env,
        decl_name,
    )
}

/// `Lean.isMarkedMeta`: `metaExt.isTagged env declName`.
pub fn is_marked_meta(env: LeanEnvironment, decl_name: Name) -> bool {
    let ext = crate::lean_globals::lean::compiler::meta_attr::META_EXT.get();
    crate::env::env_extension::is_tagged(ext, env, decl_name, &async_mode_of(ext))
}

/// Exported `Lean.isMarkedMeta` (v4.38 adds `modIdx? : Option ModuleIdx`).
#[lean_obj::lean_export("Lean.isMarkedMeta", boxed)]
pub fn is_marked_meta_export(
    env: LeanEnvironment,
    decl_name: Name,
    _mod_idx_q: &lean_types::Option<lean_obj::Nat>,
) -> bool {
    is_marked_meta(env, decl_name)
}

/// `NameSet`'s `Inhabited` default (`{}`), the simple extension's state default.
fn name_set_inhabited() -> Inhabited<Obj> {
    Inhabited::mk(TreeSet::<Name>::empty().into_obj())
}

/// `Lean.isDeclMeta`: whether a declaration's IR is exported for interpretation (a `_boxed`
/// declaration as its base declaration).
#[lean_obj::lean_export("Lean.isDeclMeta", boxed)]
pub fn is_decl_meta(env: LeanEnvironment, decl_name: &Name) -> bool {
    if !crate::env::environment::header(&env).is_module() {
        return true;
    }
    let infer_for = match decl_name.view() {
        NameView::Str { pre, str } if str.as_str() == "_boxed" => pre,
        _ => decl_name,
    };
    let ext_obj = crate::lean_globals::lean::compiler::meta_attr::DECL_META_EXT.get();
    let ext = ext_of(ext_obj);
    let imported = match crate::env::environment::get_module_idx_for_q(&env, decl_name).get() {
        Some(idx) => {
            let es = crate::env::environment::get_module_entries(
                name_set_inhabited(),
                ext,
                &env,
                idx,
                OLeanLevel::Exported,
            );
            let found =
                crate::compiler_ir::bin_search_by(&es, infer_for, Name::cast_ref, |a, b| {
                    quick_cmp(a, b).is_lt()
                })
                .is_some();
            found
        }
        None => false,
    };
    imported || {
        let s = crate::env::env_extension::simple_get_state(
            name_set_inhabited(),
            ext_obj,
            env,
            &async_mode_of(ext_obj),
            Name::anonymous(),
        );
        TreeSet::<Name>::cast_ref(&s).contains(quick_cmp, infer_for)
    }
}

/// `Lean.setDeclMeta`: `declMetaExt.addEntry env declName` unless it is already meta.
#[lean_obj::lean_export("Lean.setDeclMeta")]
pub fn set_decl_meta(env: LeanEnvironment, decl_name: Name) -> LeanEnvironment {
    if is_decl_meta(env.clone(), &decl_name) {
        return env;
    }
    let ext_obj = crate::lean_globals::lean::compiler::meta_attr::DECL_META_EXT.get();
    crate::env::environment::add_entry(
        ext_of(ext_obj).clone(),
        env,
        decl_name.into_obj(),
        &async_mode_of(ext_obj),
        Name::anonymous(),
        lean_types::lean::environment::WriteLog::missing(),
    )
}

/// Exported `Lean.getIRPhases` (v4.38 adds `modIdx? : Option ModuleIdx`).
#[lean_obj::lean_export("Lean.getIRPhases", boxed, ret_repr = u8)]
pub fn get_ir_phases_export(
    env: LeanEnvironment,
    decl_name: Name,
    _mod_idx_q: &lean_types::Option<lean_obj::Nat>,
) -> IRPhases {
    get_ir_phases(env, decl_name)
}

/// `Lean.getIRPhases`: the IR phases of `declName` that are accessible (outside the language
/// server's additional IR).
pub fn get_ir_phases(env: LeanEnvironment, decl_name: Name) -> IRPhases {
    if !crate::env::environment::header(&env).is_module() {
        return IRPhases::All;
    }
    match crate::env::environment::get_module_idx_for_q(&env, &decl_name).get() {
        Some(idx) => {
            if is_marked_meta(env.clone(), decl_name.clone()) {
                IRPhases::Comptime
            } else {
                let header = crate::env::environment::header(&env);
                let modules = header.modules();
                match idx.to_u64().and_then(|i| modules.get(i as usize)) {
                    Some(m) => m.ir_phases(),
                    // `get!` on `none`: the panic's value is `IRPhases`' default.
                    None => crate::compiler_ir::panic_at(
                        lean_obj::Obj::boxed(IRPhases::Runtime as usize),
                        "Option.get!",
                        "Init.Data.Option.BasicAux",
                        22,
                        14,
                        "value is none",
                    )
                    .unbox()
                    .map_or(IRPhases::Runtime, |v| IRPhases::from_repr(v as u8)),
                }
            }
        }
        None => {
            let ctor_or_missing = match crate::env::environment::find_q(
                env.clone(),
                decl_name.clone(),
                false,
            )
            .get()
            {
                None => true,
                Some(ci) => matches!(ci.view(), ConstantInfoView::CtorInfo { .. }),
            };
            if ctor_or_missing {
                IRPhases::All
            } else if is_marked_meta(env, decl_name) {
                IRPhases::Comptime
            } else {
                IRPhases::Runtime
            }
        }
    }
}

#[allow(dead_code)]
fn _unused(p: lean_types::Prod<Obj, Obj>) -> Obj {
    p.fst().clone()
}

/// `metaExt`'s own name, `decl_name%` of a `private` declaration:
/// `_private.Lean.Compiler.MetaAttr.0.Lean.metaExt`.
static PRIVATE_META_EXT: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    let n = crate::core::rt::names::name(&["_private", "Lean", "Compiler", "MetaAttr"]);
    let n = Name::num(n, lean_obj::Nat::from_u64(0));
    let n = Name::str(n, lean_obj::LString::new("Lean"));
    Name::str(n, lean_obj::LString::new("metaExt"))
});

/// `private builtin_initialize metaExt : TagDeclarationExtension ←
/// mkTagDeclarationExtension (asyncMode := .async .mainEnv)`: its `initFn`, the defaults spelled
/// out (`name := decl_name%`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.MetaAttr.0.Lean.initFn._@.Lean.Compiler.MetaAttr.246726276._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_meta_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncBranch, AsyncMode, AsyncModeApi as _};
    crate::env::env_extension::mk_tag_declaration_extension(
        PRIVATE_META_EXT.get().clone(),
        AsyncMode::r#async(AsyncBranch::MainEnv),
        false,
    )
    .map(lean_obj::Value::into_obj)
}

/// `declMetaExt`'s own name: `_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt`.
static PRIVATE_DECL_META_EXT: lean_obj::LeanLazy<Name> = lean_obj::LeanLazy::new(|| {
    let n = crate::core::rt::names::name(&["_private", "Lean", "Compiler", "MetaAttr"]);
    let n = Name::num(n, lean_obj::Nat::from_u64(0));
    let n = Name::str(n, lean_obj::LString::new("Lean"));
    Name::str(n, lean_obj::LString::new("declMetaExt"))
});

/// `private builtin_initialize declMetaExt : SimplePersistentEnvExtension Name NameSet ←
/// registerSimplePersistentEnvExtension {…}`: its `initFn`, the defaults spelled out (`name :=
/// decl_name%`, `toArrayFn := fun es => es.toArray`, `logWrites := false`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.MetaAttr.0.Lean.initFn._@.Lean.Compiler.MetaAttr.358778973._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_decl_meta_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi as _};
    let replay = replay_of_filter(
        Obj::boxed(0),
        Obj::boxed(0),
        decl_meta_ext_lam_2().into_obj(),
        name_set_insert().into_obj(),
    );
    let descr = lean_types::lean::env_extension::SimplePersistentEnvExtensionDescr::<Name, Obj>::mk(
        PRIVATE_DECL_META_EXT.get().clone(),
        // `addEntryFn := fun s n => s.insert n`
        name_set_insert().into_obj(),
        decl_meta_ext_lam_0().into_obj(),
        decl_meta_ext_lam_1().into_obj(),
        LOption::some(decl_meta_ext_lam_3(Obj::boxed(0)).into_obj()),
        AsyncMode::sync(),
        LOption::some(replay.into_obj()),
        false,
    );
    crate::env::env_extension::register_simple_persistent_env_extension(
        &crate::compiler_ir::shared(name_set_inhabited()),
        crate::compiler_ir::shared(crate::compiler_ir::recast(descr)),
    )
    .map(lean_obj::Value::into_obj)
}

/// `initFn`'s `addImportedFn := fun _ => {}`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.MetaAttr.0.Lean.initFn._lam_0._@.Lean.Compiler.MetaAttr.358778973._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_0(_imported: &Obj) -> Obj {
    TreeSet::<Name>::empty().into_obj()
}

/// `initFn`'s `toArrayFn := fun es => es.toArray` (the field's default).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.MetaAttr.0.Lean.initFn._lam_1._@.Lean.Compiler.MetaAttr.358778973._hygCtx._hyg.2"
)]
pub fn init_fn_lam_1(es: Obj) -> Obj {
    let es = lean_types::List::<Name>::from_obj(es);
    lean_obj::LArray::from_iter(es.iter().map(|n| n.clone().into_obj())).into_obj()
}

/// `initFn`'s `replay?` filter `(!·.contains ·)`: whether the replayed entry is new.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.MetaAttr.0.Lean.initFn._lam_2._@.Lean.Compiler.MetaAttr.358778973._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_2(s: &Obj, n: &Obj) -> u8 {
    let s = TreeSet::<Name>::cast_ref(s);
    u8::from(!s.contains(quick_cmp, Name::cast_ref(n)))
}

/// `initFn`'s `exportEntriesFnEx? := some fun env s entries => …`: no exported or server entries;
/// the private ones sorted by `Name.quickLt`. (`_capacity` is the lifted `#[]`'s initial
/// capacity, 0.)
#[lean_obj::lean_export(
    "_private.Lean.Compiler.MetaAttr.0.Lean.initFn._lam_3._@.Lean.Compiler.MetaAttr.358778973._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_lam_3(_capacity: Obj, _env: &Obj, _s: &Obj, entries: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let entries = lean_types::List::<Name>::from_obj(entries);
    let mut decls: Vec<Name> = entries.iter().cloned().collect();
    decls.sort_by(quick_cmp);
    let empty = lean_obj::LArray::from_iter(std::iter::empty::<Obj>());
    let private = lean_obj::LArray::from_iter(decls.into_iter().map(|n| n.into_obj()));
    OLeanEntries::<lean_obj::LArray<Obj>>::mk(empty.clone(), empty, private).into_obj()
}

lean_obj::import! {
    pap fn name_set_insert() -> Closure = "l_Lean_NameSet_insert" / 2;
    pap fn replay_of_filter(alpha: Obj, sigma: Obj, p: Obj, f: Obj) -> Closure = "l_Lean_SimplePersistentEnvExtension_replayOfFilter___boxed" / 7;
    pap fn decl_meta_ext_lam_0() -> Closure = "l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__0_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed" / 1;
    pap fn decl_meta_ext_lam_1() -> Closure = "l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__1_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2_" / 1;
    pap fn decl_meta_ext_lam_2() -> Closure = "l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__2_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed" / 2;
    pap fn decl_meta_ext_lam_3(capacity: Obj) -> Closure = "l___private_Lean_Compiler_MetaAttr_0__Lean_initFn___lam__3_00___x40_Lean_Compiler_MetaAttr_358778973____hygCtx___hyg_2____boxed" / 4;
}
