//! Startup code of `Lean.Meta.Sym`'s modules (`src/Lean/Meta/Sym/{Arith/Types, Canon,
//! DSimp/Variant, Simp/Attr, Simp/Main, Simp/Theorems, Simp/Variant}.lean`): their
//! `builtin_initialize` blocks' `initFn`s and the lambdas those pass to the extensions they
//! register. Ported by kernel for compiler-ir's startup work.

use lean_obj::closure::Closure;
use lean_obj::{Obj, Shared, Value as _};
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;

crate::static_name! {
    SYM_DEBUG_CANON = "sym.debug.canon";
    SYM_SIMP_DEBUG_CACHE = "sym.simp.debug.cache";
    SYM_SIMP = "sym_simp";
    SYM_SIMP_EXTENSION = "Lean.Meta.Sym.Simp.symSimpExtension";
    SYM_DSIMP_VARIANT_EXTENSION = "symDSimpVariantExtension";
    SYM_SIMP_VARIANT_EXTENSION = "symSimpVariantExtension";
}

lean_obj::import! {
    /// `arithExt`'s `return {}` (`Arith.Types`' `initFn._lam_0`) over the initial state.
    pap fn arith_ext_mk_initial(initial: Obj) -> Closure = "l___private_Lean_Meta_Sym_Arith_Types_0__Lean_Meta_Sym_Arith_initFn___lam__0_00___x40_Lean_Meta_Sym_Arith_Types_1023037793____hygCtx___hyg_2____boxed" / 2;
}

// spec 036 FR4: held on v4.37 with the variant extensions' initFns (ports-compat.txt); v4.37 changed
// their lambdas' C signatures, so the paps are left out there.

lean_obj::import! {
    /// `symDSimpVariantExtension`'s `exportEntry?`, `addEntry` and `finalizeImport`.
    pap fn dsimp_variant_export_entry() -> Closure = "l___private_Lean_Meta_Sym_DSimp_Variant_0__Lean_Meta_Sym_DSimp_initFn___lam__0_00___x40_Lean_Meta_Sym_DSimp_Variant_3815569538____hygCtx___hyg_2____boxed" / 2;
    pap fn dsimp_variant_add_entry() -> Closure = "l___private_Lean_Meta_Sym_DSimp_Variant_0__Lean_Meta_Sym_DSimp_initFn___lam__1_00___x40_Lean_Meta_Sym_DSimp_Variant_3815569538____hygCtx___hyg_2_" / 2;
    pap fn dsimp_variant_finalize_import() -> Closure = "l___private_Lean_Meta_Sym_DSimp_Variant_0__Lean_Meta_Sym_DSimp_initFn___lam__2_00___x40_Lean_Meta_Sym_DSimp_Variant_3815569538____hygCtx___hyg_2____boxed" / 1;
    /// `symSimpVariantExtension`'s `exportEntry?`, `addEntry` and `finalizeImport`.
    pap fn simp_variant_export_entry() -> Closure = "l___private_Lean_Meta_Sym_Simp_Variant_0__Lean_Meta_Sym_Simp_initFn___lam__0_00___x40_Lean_Meta_Sym_Simp_Variant_3569157790____hygCtx___hyg_2____boxed" / 2;
    pap fn simp_variant_add_entry() -> Closure = "l___private_Lean_Meta_Sym_Simp_Variant_0__Lean_Meta_Sym_Simp_initFn___lam__1_00___x40_Lean_Meta_Sym_Simp_Variant_3569157790____hygCtx___hyg_2_" / 2;
    pap fn simp_variant_finalize_import() -> Closure = "l___private_Lean_Meta_Sym_Simp_Variant_0__Lean_Meta_Sym_Simp_initFn___lam__2_00___x40_Lean_Meta_Sym_Simp_Variant_3569157790____hygCtx___hyg_2____boxed" / 1;
}

/// The name of a `Lean.Meta.Sym` module's `initFn`
/// (`_private.<module>.0.<ns>.initFn._@.<module>.<ctx>._hygCtx._hyg.2`).
fn init_fn_name(module: &[&str], ns: &[&str], ctx: u64) -> Name {
    crate::core::rt::names::hygienic_private_name(module, ns, ctx, 2)
}

/// `({} : Sym.Arith.State)`: `exp := 2^20`, every table empty.
fn empty_arith_state() -> Obj {
    use lean_types::lean::meta::sym::arith::types::{State, StateApi as _};
    use slean_rt::containers::PersistentHashMapExt as _;
    let phm = || {
        lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, Obj>::empty()
            .into_obj()
    };

    State::mk(
        lean_obj::Nat::from_u64(1 << 20),
        lean_obj::LArray::new(),
        lean_obj::LArray::new(),
        lean_obj::LArray::new(),
        lean_obj::LArray::new(),
        phm(),
        lean_obj::LArray::new(),
        phm(),
    )
    .into_obj()
}

/// `builtin_initialize arithExt : SymExtension State ← registerSymExtension (return {})`
/// (`Arith/Types.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Types.0.Lean.Meta.Sym.Arith.initFn._@.Lean.Meta.Sym.Arith.Types.1023037793._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_arith_ext() -> Result<Obj, IoError> {
    let mk_initial = arith_ext_mk_initial(Shared::new(empty_arith_state()).into_inner());
    crate::sym::sym_m::entry_register_sym_extension(Shared::new(mk_initial.into_obj()).into_inner())
        .map(|e| e.into_obj())
}

/// `arithExt`'s `return {}` (`initFn._lam_0`): the initial state, as an `IO` action's result.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Arith.Types.0.Lean.Meta.Sym.Arith.initFn._lam_0._@.Lean.Meta.Sym.Arith.Types.1023037793._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn init_fn_arith_ext_lam_0(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

/// `builtin_initialize registerTraceClass `sym.debug.canon` (`Canon.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Canon.0.Lean.Meta.Sym.Canon.initFn._@.Lean.Meta.Sym.Canon.1925315962._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_canon() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Meta", "Sym", "Canon"],
        &["Lean", "Meta", "Sym", "Canon", "initFn"],
        1925315962,
    );
    crate::data::util::trace::register_trace_class(SYM_DEBUG_CANON.get().clone(), false, r)
}

/// `builtin_initialize registerTraceClass `sym.simp.debug.cache` (`Simp/Main.lean`): its
/// `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Main.0.Lean.Meta.Sym.Simp.initFn._@.Lean.Meta.Sym.Simp.Main.2936340881._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_simp_main() -> Result<Obj, IoError> {
    let r = init_fn_name(
        &["Lean", "Meta", "Sym", "Simp", "Main"],
        &["Lean", "Meta", "Sym", "Simp", "initFn"],
        2936340881,
    );
    crate::data::util::trace::register_trace_class(SYM_SIMP_DEBUG_CACHE.get().clone(), false, r)
}

/// `builtin_initialize symSimpExtension : SymSimpExtension ← registerSymSimpAttr `sym_simp
/// "Sym.simp theorem"` (`Simp/Attr.lean`, `ref := decl_name%`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Attr.0.Lean.Meta.Sym.Simp.initFn._@.Lean.Meta.Sym.Simp.Attr.3736676144._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sym_simp_extension() -> Result<Obj, IoError> {
    crate::sym::simp::attr::entry_register_sym_simp_attr(
        Shared::new(SYM_SIMP.get().clone()).into_inner(),
        Shared::new(lean_obj::LString::new("Sym.simp theorem")).into_inner(),
        Shared::new(SYM_SIMP_EXTENSION.get().clone()).into_inner(),
    )
}

/// `builtin_initialize symSimpExtensionMapRef : IO.Ref SymSimpExtensionMap ← IO.mkRef {}`
/// (`Simp/Theorems.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Theorems.0.Lean.Meta.Sym.Simp.initFn._@.Lean.Meta.Sym.Simp.Theorems.3071968463._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_sym_simp_extension_map_ref() -> Result<Obj, IoError> {
    let empty = Shared::new(slean_rt::containers::hash_map::raw::empty(8)).into_inner();
    Ok(lean_obj::monad::LeanRef::<Obj>::alloc(empty)
        .as_obj()
        .clone())
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

/// A variant extension's descriptor: `{ name, initial := {}, addEntry := fun map entry =>
/// map.insert entry.name entry.variant }` with the default `finalizeImport` and `exportEntry?`.
fn variant_extension_descr(name: Name, add_entry: Obj, finalize: Obj, export: Obj) -> Obj {
    use lean_types::OptionApi as _;
    #[allow(unused_imports)]
    use lean_types::lean::scoped_env_extension::{
        SimpleScopedEnvExtensionDescr, SimpleScopedEnvExtensionDescrApi as _,
    };
    lean_types::compat::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
        name,
        add_entry,
        slean_rt::containers::hash_map::raw::empty(8),
        finalize,
        export,
        false,
        false,
        lean_types::Option::none(),
    )
    .into_obj()
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

/// `builtin_initialize symDSimpVariantExtension : SimpleScopedEnvExtension SymDSimpVariantEntry
/// (Std.HashMap Name SymDSimpVariant) ← registerSimpleScopedEnvExtension { … }`
/// (`DSimp/Variant.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.DSimp.Variant.0.Lean.Meta.Sym.DSimp.initFn._@.Lean.Meta.Sym.DSimp.Variant.3815569538._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_dsimp_variant_extension() -> Result<Obj, IoError> {
    let descr = variant_extension_descr(
        SYM_DSIMP_VARIANT_EXTENSION.get().clone(),
        dsimp_variant_add_entry().into_obj(),
        dsimp_variant_finalize_import().into_obj(),
        dsimp_variant_export_entry().into_obj(),
    );
    register_simple_scoped(descr)
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

/// `builtin_initialize symSimpVariantExtension : SimpleScopedEnvExtension SymSimpVariantEntry
/// (Std.HashMap Name SymSimpVariant) ← registerSimpleScopedEnvExtension { … }`
/// (`Simp/Variant.lean`): its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Variant.0.Lean.Meta.Sym.Simp.initFn._@.Lean.Meta.Sym.Simp.Variant.3569157790._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_simp_variant_extension() -> Result<Obj, IoError> {
    let descr = variant_extension_descr(
        SYM_SIMP_VARIANT_EXTENSION.get().clone(),
        simp_variant_add_entry().into_obj(),
        simp_variant_finalize_import().into_obj(),
        simp_variant_export_entry().into_obj(),
    );
    register_simple_scoped(descr)
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

fn register_simple_scoped(descr: Obj) -> Result<Obj, IoError> {
    use lean_types::lean::scoped_env_extension::SimpleScopedEnvExtensionDescr;
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(
        SimpleScopedEnvExtensionDescr::<Obj, Obj>::from_obj(Shared::new(descr).into_inner()),
    )
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

/// The default `exportEntry?` (`fun _ a => .uniform (some a)`, the variants' `initFn._lam_0`):
/// one `some a` at every level.
fn uniform_some(a: Obj) -> Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let some = lean_types::Option::<Obj>::some(a);
    OLeanEntries::mk(some.clone(), some.clone(), some).into_obj()
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

/// `map.insert entry.name entry.variant` (the variants' `initFn._lam_1`).
fn insert_variant(map: Obj, entry: Obj) -> Obj {
    use slean_rt::containers::HashMapExt as _;
    let fields = entry.ctor().expect("a variant entry is a constructor");
    let name = Name::cast_ref(fields.field(0)).clone();
    let variant = fields.field(1).clone();
    lean_types::lean_std::data::hash_map::basic::HashMap::<Name, Obj>::from_obj(map)
        .insert(name, variant)
        .into_obj()
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

/// `symDSimpVariantExtension`'s `exportEntry?` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.DSimp.Variant.0.Lean.Meta.Sym.DSimp.initFn._lam_0._@.Lean.Meta.Sym.DSimp.Variant.3815569538._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_dsimp_variant_extension_lam_0(_env: &Obj, a: Obj) -> Obj {
    uniform_some(a)
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

/// `symDSimpVariantExtension`'s `addEntry` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.DSimp.Variant.0.Lean.Meta.Sym.DSimp.initFn._lam_1._@.Lean.Meta.Sym.DSimp.Variant.3815569538._hygCtx._hyg.2"
)]
pub fn init_fn_dsimp_variant_extension_lam_1(map: Obj, entry: Obj) -> Obj {
    insert_variant(map, entry)
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

/// `symDSimpVariantExtension`'s `finalizeImport` (`initFn._lam_2`): `id`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.DSimp.Variant.0.Lean.Meta.Sym.DSimp.initFn._lam_2._@.Lean.Meta.Sym.DSimp.Variant.3815569538._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_dsimp_variant_extension_lam_2(s: &Obj) -> Obj {
    s.clone()
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

/// `symSimpVariantExtension`'s `exportEntry?` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Variant.0.Lean.Meta.Sym.Simp.initFn._lam_0._@.Lean.Meta.Sym.Simp.Variant.3569157790._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_simp_variant_extension_lam_0(_env: &Obj, a: Obj) -> Obj {
    uniform_some(a)
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

/// `symSimpVariantExtension`'s `addEntry` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Variant.0.Lean.Meta.Sym.Simp.initFn._lam_1._@.Lean.Meta.Sym.Simp.Variant.3569157790._hygCtx._hyg.2"
)]
pub fn init_fn_simp_variant_extension_lam_1(map: Obj, entry: Obj) -> Obj {
    insert_variant(map, entry)
}

// spec 036 FR4: held on v4.37 (ports-compat.txt), where the compiled initFn builds the extension.

/// `symSimpVariantExtension`'s `finalizeImport` (`initFn._lam_2`): `id`.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Sym.Simp.Variant.0.Lean.Meta.Sym.Simp.initFn._lam_2._@.Lean.Meta.Sym.Simp.Variant.3569157790._hygCtx._hyg.2",
    boxed
)]
pub fn init_fn_simp_variant_extension_lam_2(s: &Obj) -> Obj {
    s.clone()
}
