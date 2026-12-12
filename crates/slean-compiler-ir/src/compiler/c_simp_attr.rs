//! Port of `Lean.Compiler.CSimpAttr` (`src/Lean/Compiler/CSimpAttr.lean`): the `@[csimp]` queries,
//! the attribute (its `@[builtin_init]` `initFn` and lambdas, `add`, `isConstantReplacement?`). The
//! extension's registration and the `CoreM` replacements (`replaceConstant?`, which records the
//! theorem's module through the monad-generic `recordExtraModUseFromDecl` under
//! `withoutExporting`) stay Lean's.

use lean_calls::lean::compiler::c_simp_attr::{EXT, INST_INHABITED_STATE_DEFAULT};
use lean_containers::SMapExt;
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Inhabited, InhabitedApi, Name};
use lean_types::lean::compiler::c_simp_attr::{Entry, State, StateApi};
use lean_types::lean::data::s_map::SMap;
use lean_types::lean::environment::{EnvExtensionApi, LeanEnvironment, PersistentEnvExtensionApi};
use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi};

/// `Lean.Compiler.CSimp.State.switch`: both maps to their second stage.
pub fn state_switch(s: State) -> State {
    let map = s.map().clone().switch();
    let thm_names = SMap::<Name, Obj>::from_obj(s.thm_names().clone()).switch();
    State::mk(map, thm_names.into_obj())
}

/// `CSimp.ext.getState env`.
fn state(env: LeanEnvironment) -> State {
    let ext = ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(EXT.get());
    let mode = ext.ext().to_env_extension().async_mode().clone();
    let s = slean_env::scoped_env_extension::get_state(
        &Inhabited::mk(INST_INHABITED_STATE_DEFAULT.get().clone().into_obj()),
        ext,
        env,
        &mode,
        false,
    );
    State::from_obj(s)
}

/// `Lean.Compiler.hasCSimpAttribute`: `declName` is a `@[csimp]` theorem.
pub fn has_c_simp_attribute(env: LeanEnvironment, decl_name: &Name) -> bool {
    let s = state(env);
    SMap::<Name, Obj>::cast_ref(s.thm_names()).contains(decl_name)
}

type Res<T> = Result<T, lean_types::lean::exception::Exception>;

/// `isConstantReplacement? declName`: a theorem `@f = @g` between constants whose universe
/// arguments are the same distinct parameters, as the entry replacing `f` by `g`.
pub fn is_constant_replacement(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
) -> Res<lean_types::Option<Entry>> {
    use lean_types::lean::declaration::ConstantValApi as _;
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::level::LevelView;
    use lean_types::prelude::*;
    let info = slean_core::rt::monad_env::get_const_val(m, decl_name.clone())?;
    let eq = slean_data::util::recognizers::eq_q(info.r#type());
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
            .all(|k| !lean_calls::lean::level::level_beq(k, l))
    });
    let params = levels
        .iter()
        .all(|l| matches!(l.view(), LevelView::Param { .. }));
    let others: Vec<_> = vs.iter().cloned().collect();
    let same = levels.len() == others.len()
        && levels
            .iter()
            .zip(&others)
            .all(|(a, b)| lean_calls::lean::level::level_beq(a, b));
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

/// `CSimp.add declName kind`: a constant-replacement theorem's entry added to `ext` (`ext.add`:
/// `addCore` at the current namespace), else the attribute's error.
pub fn add(
    m: &mut lean_types::monad::CoreM<'_>,
    decl_name: Name,
    kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::prelude::*;
    use slean_core::rt::core_m::CoreOps as _;
    let Some(entry) = is_constant_replacement(m, decl_name)?.get().cloned() else {
        return crate::throw_error(
            m,
            slean_core::rt::message::of_str(
                "invalid 'csimp' theorem, only constant replacement theorems (e.g., `@f = @g`) are currently supported.",
            ),
        );
    };
    let ns = m.context().to_cold().curr_namespace().clone();
    let ext = ScopedEnvExtension::<Obj, Obj, Obj>::cast_ref(EXT.get()).clone();
    m.modify_env(|env| {
        slean_env::scoped_env_extension::add_core(env, ext, entry.into_obj(), kind, ns)
    });
    Ok(())
}

/// The `@[csimp]` attribute's `add` (`initFn._lam_0`, the attribute's name captured):
/// `ensureNoArgs`, `ensureAttrDeclIsPublic`, then [`add`].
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
    slean_env::attributes::ensure_no_args(m, stx)?;
    let decl = Name::from_obj(decl);
    slean_env::attributes::ensure_attr_decl_is_public(m, Name::from_obj(attr), decl.clone(), kind)?;
    add(m, decl, kind)?;
    Ok(Obj::boxed(0))
}

/// The `@[csimp]` attribute's `erase` (`initFn._lam_1`, the attribute's name captured): the
/// default, ``throwError m!"Attribute `[{attr}]` cannot be erased"``.
pub fn init_fn_lam_1(m: &mut lean_types::monad::CoreM<'_>, attr: Obj, _decl: &Obj) -> Res<Obj> {
    let msg = slean_core::m!(
        "Attribute `[",
        lean_calls::lean::message::of_name(Name::from_obj(attr)),
        "]` cannot be erased"
    );
    crate::throw_error(m, msg)
}

/// `@[builtin_init] private def initFn := registerBuiltinAttribute { name := `csimp, … }`: the
/// attribute, its `add` and `erase` the paps of the lambdas' exported entries with the compiled
/// closed terms' captured name (spec 002 FR26), `ref` the `initFn`'s own name.
pub fn init_fn() -> Result<(), lean_types::init::system::io_error::Error> {
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    let shared = |n: Name| lean_obj::Shared::new(n).into_inner();
    let attr = shared(slean_core::rt::names::name(&["csimp"]));
    let r#ref = shared(slean_data::data::options::private_name(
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
    lean_calls::lean::attributes::register_builtin_attribute(
        lean_obj::Shared::new(imp).into_inner(),
    )
    .map(|_| ())
}

lean_obj::import! {
    pap fn init_fn_add(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_initFn___lam__0___boxed" / 7;
    pap fn init_fn_erase(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Compiler_CSimpAttr_0__Lean_Compiler_CSimp_initFn___lam__1___boxed" / 5;
}
