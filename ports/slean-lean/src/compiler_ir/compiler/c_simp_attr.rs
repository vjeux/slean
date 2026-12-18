//! Port of `Lean.Compiler.CSimpAttr` (`src/Lean/Compiler/CSimpAttr.lean`): the `@[csimp]` queries,
//! the attribute (its `@[builtin_init]` `initFn` and lambdas, `add`, `isConstantReplacement?`) and
//! the replacement lookup (`replaceConstant?`).

use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::compiler::c_simp_attr::{Entry, State, StateApi};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::{EnvExtensionApi, LeanEnvironment, PersistentEnvExtensionApi};
use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};
use slean_rt::containers::SMapExt;

/// `Lean.Compiler.CSimp.State.switch`: both maps to their second stage.
#[lean_obj::lean_export("Lean.Compiler.CSimp.State.switch")]
pub fn state_switch(s: State) -> State {
    let map = s.map().clone().switch();
    let thm_names = SMap::<Name, Obj>::from_obj(s.thm_names().clone()).switch();
    State::mk(map, thm_names.into_obj())
}

/// `CSimp.ext.getState env`.
fn state(env: LeanEnvironment) -> State {
    let ext = ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(
        crate::lean_globals::lean::compiler::c_simp_attr::EXT.get(),
    );
    let mode = ext.ext().to_env_extension().async_mode().clone();
    let s = crate::env::scoped_env_extension::get_state(
        &Inhabited::mk(
            crate::lean_globals::lean::compiler::c_simp_attr::INST_INHABITED_STATE_DEFAULT
                .get()
                .clone()
                .into_obj(),
        ),
        ext,
        env,
        &mode,
        false,
    );
    State::from_obj(s)
}

/// `Lean.Compiler.hasCSimpAttribute`: `declName` is a `@[csimp]` theorem.
#[lean_obj::lean_export("Lean.Compiler.hasCSimpAttribute", boxed)]
pub fn has_c_simp_attribute(env: LeanEnvironment, decl_name: &Name) -> bool {
    let s = state(env);
    SMap::<Name, Obj>::cast_ref(s.thm_names()).contains(decl_name)
}

type Res<T> = Result<T, lean_types::lean::exception::Exception>;

/// `isConstantReplacement? declName`: a theorem `@f = @g` between constants whose universe
/// arguments are the same distinct parameters, as the entry replacing `f` by `g`.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.CSimpAttr.0.Lean.Compiler.CSimp.isConstantReplacement?",
    boxed
)]
pub fn is_constant_replacement(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
) -> Res<lean_types::Option<Entry>> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::level::LevelView;
    use lean_types::prelude::*;
    let info = crate::core::rt::monad_env::get_const_val(m, decl_name.clone())?;
    let eq = crate::data::util::recognizers::eq_q(info.r#type());
    let Some(p) = eq.get() else {
        return Ok(lean_types::Option::none());
    };
    let (lhs, rhs) = (p.snd().fst(), p.snd().snd());
    let (
        ExprView::Const {
            decl_name: from,
            us,
        },
        ExprView::Const {
            decl_name: to,
            us: vs,
        },
    ) = (lhs.view(), rhs.view())
    else {
        return Ok(lean_types::Option::none());
    };
    // `Std.HashSet.ofList us`'s size is `us.length` exactly when the levels are distinct.
    let levels: Vec<_> = us.iter().cloned().collect();
    let distinct = levels.iter().enumerate().all(|(i, l)| {
        levels[..i]
            .iter()
            .all(|k| !slean_leanobj::level::level_eq(k, l))
    });
    let params = levels
        .iter()
        .all(|l| matches!(l.view(), LevelView::Param { .. }));
    let others: Vec<_> = vs.iter().cloned().collect();
    let same = levels.len() == others.len()
        && levels
            .iter()
            .zip(&others)
            .all(|(a, b)| slean_leanobj::level::level_eq(a, b));
    if distinct && params && same {
        Ok(lean_types::Option::some(Entry::mk(
            from.clone(),
            to.clone(),
            decl_name,
        )))
    } else {
        Ok(lean_types::Option::none())
    }
}

crate::builtin_options! {
    namespace "Lean";
    #[lean_obj::lean_export("_private.Lean.Compiler.CSimpAttr.0.Lean.initFn._@.Lean.Compiler.CSimpAttr.1038069392._hygCtx._hyg.4", io, boxed)] init_fn_linter_csimp_noncomputable = "linter.csimpNoncomputable": Bool = false,
        "enable the `csimpNoncomputable` linter, which warns when a `@[csimp]` theorem replaces a definition that is not marked `noncomputable`.";
}

crate::static_name! {
    LINTER_CSIMP_NONCOMPUTABLE_N = "linter.csimpNoncomputable";
}

/// `lintComputable fromDeclName` (src/Lean/Compiler/CSimpAttr.lean): with
/// `linter.csimpNoncomputable` on, the warning that a definition a `@[csimp]` theorem replaces is
/// not `noncomputable`, so code compiled before the theorem may still call it. Recursors and
/// structure projections, which cannot be `noncomputable`, are exempt.
fn lint_computable(m: &mut lean_types::monad::CoreM<'_>, from_decl_name: &Name) -> Res<()> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::core::rt::log::LogM as _;
    let opt = LINTER_CSIMP_NONCOMPUTABLE_N.get();
    let opts = crate::core::rt::log::get_linter_options(m);
    if !crate::elab::linter::init::get_linter_value(opt, false, &opts) {
        return Ok(());
    }
    let env = m.env();
    if crate::compiler_ir::compiler::noncomputable_attr::is_noncomputable_by_default(
        env.clone(),
        from_decl_name.clone(),
    ) || crate::env::monad_env::is_rec_core(env.clone(), from_decl_name.clone())
        || crate::core::proj_fns::is_projection_fn(env, from_decl_name.clone())
    {
        return Ok(());
    }
    let msg = crate::m!(
        "`",
        crate::data::vocab::message_format::of_const_name_port(from_decl_name.clone(), false),
        "` is replaced by a `@[csimp]` theorem but is not marked `noncomputable`, so code compiled before this theorem may still use the slow definition."
    );
    let r = m.log_ref();
    crate::core::rt::log::log_lint(m, opt, &r, msg)
}

/// `CSimp.add declName kind`: a constant-replacement theorem's entry added to `ext` (`ext.add`:
/// `addCore` at the current namespace) after `lintComputable`, else the attribute's error.
#[lean_obj::lean_export("Lean.Compiler.CSimp.add", boxed, repr(x1 = u8))]
pub fn add(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
    kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::prelude::*;
    let Some(entry) = is_constant_replacement(m, decl_name)?.get().cloned() else {
        return crate::compiler_ir::throw_error(
            m,
            crate::core::rt::message::of_str(
                "invalid 'csimp' theorem, only constant replacement theorems (e.g., `@f = @g`) are currently supported.",
            ),
        );
    };
    lint_computable(m, entry.from_decl_name())?;
    let ns = m.context().to_cold().curr_namespace().clone();
    let ext = ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(
        crate::lean_globals::lean::compiler::c_simp_attr::EXT.get(),
    )
    .clone();
    m.modify_env(|env| {
        crate::env::scoped_env_extension::add_core(env, ext, entry.into_obj(), kind, ns)
    });
    Ok(())
}

/// The `@[csimp]` attribute's `add` (`initFn._lam_0`, the attribute's name captured):
/// `ensureNoArgs`, `ensureAttrDeclIsPublic`, then [`add`].
#[lean_obj::lean_export(
    "_private.Lean.Compiler.CSimpAttr.0.Lean.Compiler.CSimp.initFn._lam_0",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_0(
    m: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    decl: Obj,
    stx: Obj,
    kind: u8,
) -> Res<Obj> {
    use lean_types::lean::attributes::AttributeKind;
    let kind = AttributeKind::from_repr(kind);
    let stx = lean_types::init::prelude::Syntax::from_obj(stx);
    crate::env::attributes::ensure_no_args(m, stx)?;
    let decl = Name::from_obj(decl);
    crate::env::attributes::ensure_attr_decl_is_public(
        m,
        Name::from_obj(attr),
        decl.clone(),
        kind,
    )?;
    add(m, decl, kind)?;

    Ok(Obj::boxed(0))
}

/// The `@[csimp]` attribute's `erase` (`initFn._lam_1`, the attribute's name captured): the
/// default, ``throwError m!"Attribute `[{attr}]` cannot be erased"``.
#[lean_obj::lean_export(
    "_private.Lean.Compiler.CSimpAttr.0.Lean.Compiler.CSimp.initFn._lam_1",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn init_fn_lam_1(m: &mut lean_types::monad::CoreM<'_>, attr: Obj, _decl: &Obj) -> Res<Obj> {
    let msg = crate::m!(
        "Attribute `[",
        crate::data::vocab::message::message_of_name(Name::from_obj(attr)),
        "]` cannot be erased"
    );
    crate::compiler_ir::throw_error(m, msg)
}

/// Tags compiler simplification theorems, which allow one value to be replaced by another equal value
/// in compiled code. This is typically used to replace a slow function whose definition is convenient
/// in proofs with a faster equivalent or to make noncomputable functions computable. In particular,
/// many operations on lists and arrays are replaced by tail-recursive equivalents.
///
/// A compiler simplification theorem cannot take any parameters and must prove a statement `@f = @g`
/// where `f` and `g` may be arbitrary constants. In functions defined after the theorem tagged
/// `@[csimp]`, any occurrence of `f` is replaced with `g` in compiled code, but not in the type
/// theory. In this sense, `@[csimp]` is a safer alternative to `@[implemented_by]`.
///
/// However it is still possible to register unsound `@[csimp]` lemmas by using `unsafe` or unsound
/// axioms (like `sorryAx`).
#[lean_obj::builtin_doc(
    decl = "_private.Lean.Compiler.CSimpAttr.0.Lean.Compiler.CSimp.initFn",
    lean_src = "Lean/Compiler/CSimpAttr.lean:72",
    doc
)]
#[lean_obj::lean_export(
    "_private.Lean.Compiler.CSimpAttr.0.Lean.Compiler.CSimp.initFn",
    io,
    boxed
)]
pub fn init_fn() -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let shared = |n: Name| lean_obj::Shared::new(n).into_inner();
    let attr = shared(crate::core::rt::names::name(&["csimp"]));
    let r#ref = shared(crate::data::data::options::private_name(
        "Lean.Compiler.CSimpAttr",
        "Lean.Compiler.CSimp.initFn",
    ));
    let core = AttributeImplCore::mk(
        r#ref,
        attr.clone(),
        lean_obj::LString::new("simplification theorem for the compiler"),
        AttributeApplicationTime::AfterTypeChecking,
    );
    let imp = AttributeImpl::mk(
        core,
        init_fn_add(attr.clone().into_obj()).into_obj(),
        init_fn_erase(attr.into_obj()).into_obj(),
    );
    crate::env::attributes::register_builtin_attribute(lean_obj::Shared::new(imp).into_inner())
        .map(|_| ())
}

lean_obj::import! {
    pap fn init_fn_add(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_initFn___lam__0___boxed" / 7;
    pap fn init_fn_erase(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_initFn___lam__1___boxed" / 5;
}

/// `ext`'s `exportEntry?` (the `ext` initFn's `_lam_0`): the descriptor's default, the entry at
/// every `.olean` level (`OLeanEntries.mk (some e) (some e) (some e)`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.CSimpAttr.0.Lean.Compiler.CSimp.initFn._lam_0._@.Lean.Compiler.CSimpAttr.309491121._hygCtx._hyg.2",
    boxed
)]
pub fn ext_init_fn_lam_0(_s: &Obj, e: Obj) -> Obj {
    use lean_types::containers::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let s = lean_types::Option::<Obj>::some(e);
    OLeanEntries::<lean_types::Option<Obj>>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `ext`'s `addEntry := fun { map, thmNames } e => { map := map.insert e.fromDeclName e, thmNames
/// := thmNames.insert e.thmName }` (the `ext` initFn's `_lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.CSimpAttr.0.Lean.Compiler.CSimp.initFn._lam_1._@.Lean.Compiler.CSimpAttr.309491121._hygCtx._hyg.2"
)]
pub fn ext_init_fn_lam_1(s: Obj, e: Obj) -> Obj {
    use lean_types::lean::compiler::c_simp_attr::EntryApi as _;
    let s = State::from_obj(s);
    let e = Entry::from_obj(e);
    let map = s
        .map()
        .clone()
        .insert(e.from_decl_name().clone(), e.clone());
    let thm_names = SMap::<Name, Obj>::from_obj(s.thm_names().clone())
        .insert(e.thm_name().clone(), Obj::boxed(0));
    State::mk(map, thm_names.into_obj()).into_obj()
}

/// `src/Lean/Compiler/CSimpAttr.lean`'s `builtin_initialize ext : SimpleScopedEnvExtension Entry
/// State ← registerSimpleScopedEnvExtension { initial := {}, addEntry := …, finalizeImport := fun s
/// => s.switch }`: its `initFn`, the callbacks the paps the compiled closed terms build (spec 002
/// FR26) and every value multi-threaded (FR25).
#[lean_obj::lean_export(
    "_private.Lean.Compiler.CSimpAttr.0.Lean.Compiler.CSimp.initFn._@.Lean.Compiler.CSimpAttr.309491121._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn ext_init_fn() -> Result<Obj, lean_types::init::system::io_error::Error> {
    use lean_types::containers::OptionApi as _;

    let initial = crate::lean_globals::lean::compiler::c_simp_attr::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone()
        .into_obj();
    let descr = lean_types::compat::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
        crate::core::rt::names::name(&["Lean", "Compiler", "CSimp", "ext"]),
        ext_add_entry().into_obj(),
        initial,
        ext_finalize_import().into_obj(),
        ext_export_entry().into_obj(),
        false,
        false,
        lean_types::Option::none(),
    );
    let descr = lean_obj::Shared::new(descr).into_inner();
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(descr)
}

lean_obj::import! {
    pap fn ext_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_initFn___lam__1_00___x40_Lean_Compiler_CSimpAttr_309491121____hygCtx___hyg_2_" / 2;
    pap fn ext_finalize_import() -> lean_obj::closure::Closure = "l_Lean_Compiler_CSimp_State_switch" / 1;
    pap fn ext_export_entry() -> lean_obj::closure::Closure = "l___private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_initFn___lam__0_00___x40_Lean_Compiler_CSimpAttr_309491121____hygCtx___hyg_2____boxed" / 2;
}

/// `Lean.Compiler.CSimp.replaceConstant? env e`: when `e` is a constant some `@[csimp]` theorem
/// replaces, the replacement at `e`'s universe levels, the theorem's module recorded as used
/// (outside the exported part, `withoutExporting`).
#[lean_obj::lean_export("Lean.Compiler.CSimp.replaceConstant?", boxed)]
pub fn replace_constant_q(
    m: &mut lean_types::monad::CoreM<'_>,
    env: LeanEnvironment,
    e: &lean_types::lean::expr::Expr,
) -> Res<lean_types::Option<lean_types::lean::expr::Expr>> {
    use lean_types::OptionApi as _;
    use lean_types::lean::compiler::c_simp_attr::EntryApi as _;
    use lean_types::lean::expr::{ExprApi as _, ExprView};
    let s = state(env);
    let ExprView::Const { decl_name, us } = e.view() else {
        return Ok(lean_types::Option::none());
    };
    let Some(ent) = s.map().find(decl_name) else {
        return Ok(lean_types::Option::none());
    };
    let (thm, to) = (ent.thm_name().clone(), ent.to_decl_name().clone());
    crate::compiler_ir::compiler::implemented_by_attr::without_exporting(m, |m| {
        crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &thm, false)
    })?;
    Ok(lean_types::Option::some(
        lean_types::lean::expr::Expr::r#const(to, us.clone()),
    ))
}
