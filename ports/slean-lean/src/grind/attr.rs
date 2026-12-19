//! Port of Lean v4.36.0's `src/Lean/Meta/Tactic/Grind/Attr.lean`: `getAttrKindCore` (the
//! `grind` attribute modifier's kind, the quotation patterns of `Parser.Attr.grindMod` as the
//! compiled match checks them: the modifier's node kind, then its optional arguments' null nodes)
//! and `getAttrKindFromOpt`. The tactic-meta track adds the extension queries and updates
//! (`Extension.is*`/`add*`/`erase*Attr`, `isGlobalSplit`, `getExtension?`,
//! `throwInvalidUsrModifier`) and `mkGrindAttr`'s `add` handler (`_lam_2`); kernel perf adds
//! `mkGrindAttr`'s registration with its handlers' `AttrM` wrappers and `erase` body, and
//! `registerAttr`.
//!
//! Safe code over the `CoreM` handle and lean-types views; entries from export!.

use crate::grind::handles::Res;
use crate::m;
use lean_obj::Nat;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::meta::tactic::grind::attr::{AttrKind, AttrKindApi};
use lean_types::lean::meta::tactic::grind::extension::{
    EMatchTheoremKind as K, EMatchTheoremKindApi,
};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

crate::name! {
    K_GRIND_MOD = "Lean.Parser.Attr.grindMod",
    K_GRIND = "grind",
    K_EQ = "Lean.Parser.Attr.grindEq",
    K_DEF = "Lean.Parser.Attr.grindDef",
    K_FWD = "Lean.Parser.Attr.grindFwd",
    K_BWD = "Lean.Parser.Attr.grindBwd",
    K_EQ_RHS = "Lean.Parser.Attr.grindEqRhs",
    K_EQ_BOTH = "Lean.Parser.Attr.grindEqBoth",
    K_EQ_BWD = "Lean.Parser.Attr.grindEqBwd",
    K_LR = "Lean.Parser.Attr.grindLR",
    K_RL = "Lean.Parser.Attr.grindRL",
    K_USR = "Lean.Parser.Attr.grindUsr",
    K_GEN = "Lean.Parser.Attr.grindGen",
    K_CASES = "Lean.Parser.Attr.grindCases",
    K_CASES_EAGER = "Lean.Parser.Attr.grindCasesEager",
    K_INTRO = "Lean.Parser.Attr.grindIntro",
    K_EXT = "Lean.Parser.Attr.grindExt",
    K_INJ = "Lean.Parser.Attr.grindInj",
    K_FUN_CC = "Lean.Parser.Attr.grindFunCC",
    K_NORM = "Lean.Parser.Attr.grindNorm",
    K_UNFOLD = "Lean.Parser.Attr.grindUnfold",
    K_HOM = "Lean.Parser.Attr.grindHom",
    K_HOM_FALLBACK = "Lean.Parser.Attr.grindHomFallback",
    K_HOM_PRED = "Lean.Parser.Attr.grindHomPred",
    K_SYM = "Lean.Parser.Attr.grindSym",
    K_SIMP_POST = "Lean.Parser.Tactic.simpPost",
    K_SIMP_PRE = "Lean.Parser.Tactic.simpPre",
}

fn of_kind(s: &Syntax, k: &Name) -> bool {
    slean_init::core_data::init::prelude::syntax_is_of_kind(s.clone(), k)
}

fn arg(s: &Syntax, i: usize) -> Syntax {
    slean_init::core_data::init::prelude::syntax_get_arg(s, &Nat::small(i))
}

fn null_n(s: &Syntax, n: usize) -> bool {
    slean_init::core_data::init::prelude::syntax_matches_null(s.clone(), &Nat::small(n))
}

/// `throwError msg` at the current reference.
fn throw<T>(m: &mut CoreM<'_>, msg: lean_types::lean::message::MessageData) -> Res<T> {
    use crate::core::rt::trace::TraceM;
    let r = crate::core::rt::core_m::CoreOps::ref_(m);
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

fn unexpected<T>(m: &mut CoreM<'_>, stx: &Syntax) -> Res<T> {
    let msg = m!(
        "unexpected `grind` theorem kind: `",
        crate::data::vocab::message_format::of_syntax(stx.clone()),
        "`"
    );
    throw(m, msg)
}

/// An optional `gen` argument (`$[gen]?`): `Some(false)` when absent, `Some(true)` when present,
/// `None` when the argument has neither shape.
fn opt_gen(s: &Syntax) -> Option<bool> {
    if null_n(s, 0) {
        Some(false)
    } else if null_n(s, 1) && of_kind(&arg(s, 0), K_GEN.get()) {
        Some(true)
    } else {
        None
    }
}

/// `getAttrKindCore stx`: the attribute kind of a `grindMod` modifier.
pub fn get_attr_kind_core(m: &mut CoreM<'_>, stx: &Syntax) -> Res<AttrKind> {
    if !of_kind(stx, K_GRIND_MOD.get()) {
        return unexpected(m, stx);
    }
    let x = arg(stx, 0);
    let gen_at = |m: &mut CoreM<'_>, i: usize, f: fn(bool) -> K| -> Res<AttrKind> {
        match opt_gen(&arg(&x, i)) {
            Some(g) => Ok(AttrKind::ematch(f(g))),
            None => unexpected(m, stx),
        }
    };
    if of_kind(&x, K_EQ.get()) {
        return gen_at(m, 1, K::eq_lhs);
    }
    if of_kind(&x, K_DEF.get()) {
        return gen_at(m, 1, K::default);
    }
    if of_kind(&x, K_FWD.get()) {
        return Ok(AttrKind::ematch(K::fwd()));
    }
    if of_kind(&x, K_BWD.get()) {
        return gen_at(m, 1, K::bwd);
    }
    if of_kind(&x, K_EQ_RHS.get()) {
        return gen_at(m, 2, K::eq_rhs);
    }
    if of_kind(&x, K_EQ_BOTH.get()) {
        return gen_at(m, 3, K::eq_both);
    }
    if of_kind(&x, K_EQ_BWD.get()) {
        return Ok(AttrKind::ematch(K::eq_bwd()));
    }
    if of_kind(&x, K_LR.get()) {
        return Ok(AttrKind::ematch(K::left_right()));
    }
    if of_kind(&x, K_RL.get()) {
        return Ok(AttrKind::ematch(K::right_left()));
    }
    if of_kind(&x, K_USR.get()) {
        return Ok(AttrKind::ematch(K::user()));
    }
    if of_kind(&x, K_GEN.get()) {
        return Ok(AttrKind::ematch(K::default(true)));
    }
    if of_kind(&x, K_CASES.get()) {
        return Ok(AttrKind::cases(false));
    }
    if of_kind(&x, K_CASES_EAGER.get()) {
        return Ok(AttrKind::cases(true));
    }
    if of_kind(&x, K_INTRO.get()) {
        return Ok(AttrKind::intro());
    }
    if of_kind(&x, K_EXT.get()) {
        return Ok(AttrKind::ext());
    }
    if of_kind(&x, K_INJ.get()) {
        return Ok(AttrKind::inj());
    }
    if of_kind(&x, K_FUN_CC.get()) {
        return Ok(AttrKind::fun_cc());
    }
    if of_kind(&x, K_NORM.get()) {
        // `norm $[↑|↓]? $[←]?`: the direction (`post`, default `↑`), then the inverse marker.
        let dir = arg(&x, 1);
        let post = if null_n(&dir, 0) {
            true
        } else if null_n(&dir, 1) {
            let d = arg(&dir, 0);
            if of_kind(&d, K_SIMP_POST.get()) {
                true
            } else if of_kind(&d, K_SIMP_PRE.get()) {
                false
            } else {
                return unexpected(m, stx);
            }
        } else {
            return unexpected(m, stx);
        };
        let inv = arg(&x, 2);
        let inv = if null_n(&inv, 0) {
            false
        } else if null_n(&inv, 1) {
            true
        } else {
            return unexpected(m, stx);
        };
        return Ok(AttrKind::norm(post, inv));
    }
    if of_kind(&x, K_UNFOLD.get()) {
        return Ok(AttrKind::unfold());
    }
    if of_kind(&x, K_HOM.get()) {
        return Ok(AttrKind::homo(false));
    }
    if of_kind(&x, K_HOM_FALLBACK.get()) {
        return Ok(AttrKind::homo(true));
    }
    if of_kind(&x, K_HOM_PRED.get()) {
        return Ok(AttrKind::homo_pred());
    }
    if of_kind(&x, K_SYM.get()) {
        let prio = arg(&x, 1);
        return match slean_init::core_data::init::meta::defs::syntax_is_nat_lit_q(&prio).get() {
            Some(n) => Ok(AttrKind::symbol(n.clone())),
            None => {
                // `throwErrorAt prio "priority expected"`.
                use crate::core::rt::trace::TraceM;
                let old = crate::core::rt::core_m::CoreOps::ref_(m);
                let r = slean_init::core_data::init::prelude::replace_ref(&prio, &old);
                let msg = m.add_message_context(m!("priority expected"))?;
                Err(Exception::error(r, msg))
            }
        };
    }
    unexpected(m, stx)
}

/// `getAttrKindFromOpt stx`: `infer` without a modifier, else the modifier's kind.
pub fn get_attr_kind_from_opt(m: &mut CoreM<'_>, stx: &Syntax) -> Res<AttrKind> {
    let opt = arg(stx, 1);
    if slean_init::core_data::init::meta::defs::syntax_is_none(&opt) {
        Ok(AttrKind::infer())
    } else {
        get_attr_kind_core(m, &arg(&opt, 0))
    }
}

/// `getAttrKindCore`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getAttrKindCore", boxed)]
pub fn entry_get_attr_kind_core(m: &mut CoreM<'_>, stx: Syntax) -> Res<AttrKind> {
    get_attr_kind_core(m, &stx)
}

/// `getAttrKindFromOpt`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.getAttrKindFromOpt", boxed)]
pub fn entry_get_attr_kind_from_opt(m: &mut CoreM<'_>, stx: &Syntax) -> Res<AttrKind> {
    get_attr_kind_from_opt(m, stx)
}

/// `throwInvalidUsrModifier` (tactic-meta track).
#[lean_obj::lean_export("Lean.Meta.Grind.throwInvalidUsrModifier", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn throw_invalid_usr_modifier(m: &mut CoreM<'_>) -> Res<lean_obj::Obj> {
    throw(
        m,
        m!("the modifier `usr` is only relevant in parameters for `grind only`"),
    )
}

/// `ext.getState (← getEnv)` for a `grind` attribute's extension.
fn state(
    m: &CoreM<'_>,
    ext: &lean_obj::Obj,
) -> lean_types::lean::meta::tactic::grind::extension::ExtensionState {
    use crate::core::rt::core_m::CoreOps as _;
    crate::grind::main_driver::ext_state(ext, m.env())
}

/// `ext.isExtTheorem declName` (tactic-meta track).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.Extension.isExtTheorem", boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn extension_is_ext_theorem(
    m: &mut CoreM<'_>,
    ext: &lean_obj::Obj,
    decl_name: &Name,
) -> Res<bool> {
    use lean_obj::Value as _;
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi as _;
    use slean_rt::containers::phash_set::PersistentHashSetExt as _;
    let s = state(m, ext);
    Ok(
        lean_types::lean::data::persistent_hash_set::PersistentHashSet::<Name>::cast_ref(
            s.ext_thms(),
        )
        .contains(decl_name),
    )
}

/// `ext.isInjectiveTheorem declName` (tactic-meta track).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.Extension.isInjectiveTheorem", boxed, red_arg(x0 borrowed, x1, x3 borrowed, void), red_arg_boxed)]
pub fn extension_is_injective_theorem(
    m: &mut CoreM<'_>,
    ext: &lean_obj::Obj,
    decl_name: Name,
) -> Res<bool> {
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi as _;
    use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginApi as _, Theorems};
    let s = state(m, ext);
    let inj = Theorems::<lean_obj::Obj>::from_obj(s.inj().clone().into_obj());
    Ok(crate::grind::theorems::contains(
        &inj,
        &Origin::decl(decl_name),
    ))
}

/// `ext.hasFunCCAttr declName` (tactic-meta track).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.Extension.hasFunCCAttr", boxed, red_arg(x0 borrowed, x1 borrowed, x3 borrowed, void), red_arg_boxed)]
pub fn extension_has_fun_cc_attr(
    m: &mut CoreM<'_>,
    ext: &lean_obj::Obj,
    decl_name: &Name,
) -> Res<bool> {
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi as _;
    use slean_rt::containers::TreeSetExt as _;
    let s = state(m, ext);
    Ok(s.fun_cc()
        .contains(slean_rt::containers::name::quick_cmp, decl_name))
}

/// `isGlobalSplit declName` (tactic-meta track): a builtin split, or a type tagged `[grind cases]`.
#[lean_obj::lean_export("Lean.Meta.Grind.isGlobalSplit", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
pub fn is_global_split(m: &mut CoreM<'_>, decl_name: &Name) -> Res<bool> {
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi as _;
    let s = state(
        m,
        crate::lean_globals::lean::meta::tactic::grind::attr::GRIND_EXT.get(),
    );
    Ok(crate::grind::cases::cases_types_is_split(
        s.cases_types(),
        decl_name,
    ))
}

/// `ext.add entry attrKind`.
fn ext_add(
    m: &mut CoreM<'_>,
    ext: &lean_obj::Obj,
    entry: lean_types::lean::meta::tactic::grind::extension::Entry,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    crate::grind::handles::scoped_env_extension_add(m, ext, entry.into_obj(), attr_kind)
}

/// `ext.addCasesAttr declName eager attrKind` (tactic-meta track).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.Extension.addCasesAttr", boxed, repr(x3 = u8))]
pub fn extension_add_cases_attr(
    m: &mut CoreM<'_>,
    ext: lean_obj::Obj,
    decl_name: Name,
    eager: bool,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::{Entry, EntryApi as _};
    crate::grind::cases::validate_cases_attr(m, decl_name.clone(), eager)?;
    ext_add(m, &ext, Entry::cases(decl_name, eager), attr_kind)
}

/// `ext.addExtAttr declName attrKind` (tactic-meta track).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.Extension.addExtAttr", boxed, repr(x2 = u8))]
pub fn extension_add_ext_attr(
    m: &mut CoreM<'_>,
    ext: lean_obj::Obj,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::{Entry, EntryApi as _};
    crate::grind::ext_attr::validate_ext_attr(m, decl_name.clone())?;
    ext_add(m, &ext, Entry::ext(decl_name), attr_kind)
}

/// `ext.addFunCCAttr declName attrKind` (tactic-meta track).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.Extension.addFunCCAttr", boxed, repr(x2 = u8))]
pub fn extension_add_fun_cc_attr(
    m: &mut CoreM<'_>,
    ext: lean_obj::Obj,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::{Entry, EntryApi as _};
    ext_add(m, &ext, Entry::fun_cc(decl_name), attr_kind)
}

/// `modifyEnv fun env => ext.modifyState env f` for a `grind` attribute's extension, `f`
/// replacing one field of the top state with `v` (`{ s with field := v }`).
fn modify_ext_state(
    m: &mut CoreM<'_>,
    ext: &lean_obj::Obj,
    v: lean_obj::Obj,
    with: fn(
        lean_types::lean::meta::tactic::grind::extension::ExtensionState,
        lean_obj::Obj,
    ) -> lean_types::lean::meta::tactic::grind::extension::ExtensionState,
) {
    use lean_obj::Value as _;
    use lean_types::lean::meta::tactic::grind::extension::{Entry, ExtensionState};
    // The extension may apply `f` on another thread: the captured value is shared.
    let v = lean_obj::Shared::new(v);
    let f = lean_obj::closure::Closure::from_fn(1, move |mut args| {
        let s = ExtensionState::from_obj(args.pop().expect("one argument"));
        with(s, v.get().clone()).into_obj()
    });
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        Entry,
        Entry,
        ExtensionState,
    >::from_obj(ext.clone());
    crate::core::rt::core_m::CoreOps::modify_env(m, |env| {
        crate::env::scoped_env_extension::modify_state(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext)),
            env,
            f.into_obj(),
        )
    });
}

/// `ext.eraseExtAttr declName` (tactic-meta track).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.Extension.eraseExtAttr",
    boxed
)]
pub fn extension_erase_ext_attr(m: &mut CoreM<'_>, ext: lean_obj::Obj, decl_name: Name) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi as _;
    let s = state(m, &ext);
    let ext_thms =
        crate::grind::ext_attr::ext_theorems_erase_decl(m, s.ext_thms().clone(), decl_name)?;
    modify_ext_state(m, &ext, ext_thms, |s, v| s.with_ext_thms(v));
    Ok(())
}

/// `ext.eraseCasesAttr declName` (tactic-meta track).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.Extension.eraseCasesAttr",
    boxed
)]
pub fn extension_erase_cases_attr(
    m: &mut CoreM<'_>,
    ext: lean_obj::Obj,
    decl_name: Name,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::{CasesTypes, ExtensionStateApi as _};
    crate::grind::cases::ensure_not_builtin_cases(m, decl_name.clone())?;
    let s = state(m, &ext);
    let cases_types =
        crate::grind::cases::cases_types_erase_decl(m, s.cases_types().clone(), decl_name)?;
    modify_ext_state(m, &ext, cases_types.into_obj(), |s, v| {
        s.with_cases_types(CasesTypes::from_obj(v))
    });
    Ok(())
}

/// `ext.eraseFunCCAttr declName` (tactic-meta track).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.Extension.eraseFunCCAttr",
    boxed
)]
pub fn extension_erase_fun_cc_attr(
    m: &mut CoreM<'_>,
    ext: lean_obj::Obj,
    decl_name: Name,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi as _;
    use lean_types::lean_std::data::tree_set::basic::TreeSet;
    use slean_rt::containers::TreeSetExt as _;
    let s = state(m, &ext);
    if !s
        .fun_cc()
        .contains(slean_rt::containers::name::quick_cmp, &decl_name)
    {
        crate::grind::extension::throw_not_marked_with_grind_attribute(m, decl_name.clone())?;
    }
    let fun_cc = s
        .fun_cc()
        .clone()
        .erase(slean_rt::containers::name::quick_cmp, &decl_name);
    modify_ext_state(m, &ext, fun_cc.into_obj(), |s, v| {
        s.with_fun_cc(TreeSet::from_obj(v))
    });
    Ok(())
}

/// `modifyEnv fun env => ext.modifyState env f` in `MetaM` (`MonadEnv MetaM`: the `MetaM` cache
/// resets too).
fn modify_ext_state_meta(
    m: &mut lean_types::monad::MetaM<'_>,
    ext: &lean_obj::Obj,
    v: lean_obj::Obj,
    with: fn(
        lean_types::lean::meta::tactic::grind::extension::ExtensionState,
        lean_obj::Obj,
    ) -> lean_types::lean::meta::tactic::grind::extension::ExtensionState,
) {
    modify_ext_state(m.inner_mut(), ext, v, with);
    m.state().update(|ms| {
        ms.with_cache(
            crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
                .get()
                .clone(),
        )
    });
}

/// `ext.eraseEMatchAttr declName` (tactic-meta track).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.Extension.eraseEMatchAttr",
    boxed
)]
pub fn extension_erase_e_match_attr(
    m: &mut lean_types::monad::MetaM<'_>,
    ext: lean_obj::Obj,
    decl_name: Name,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi as _;
    use lean_types::lean::meta::tactic::grind::theorems::Theorems;
    let s = state(m.inner_mut(), &ext);
    let ematch = crate::grind::theorems::erase_decl(
        m,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(s.ematch().clone())),
        decl_name,
    )?;
    modify_ext_state_meta(m, &ext, ematch.into_obj(), |s, v| {
        s.with_ematch(Theorems::from_obj(v))
    });
    Ok(())
}

/// `ext.eraseInjectiveAttr declName` (tactic-meta track).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.Extension.eraseInjectiveAttr",
    boxed
)]
pub fn extension_erase_injective_attr(
    m: &mut lean_types::monad::MetaM<'_>,
    ext: lean_obj::Obj,
    decl_name: Name,
) -> Res<()> {
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi as _;
    use lean_types::lean::meta::tactic::grind::theorems::Theorems;
    let s = state(m.inner_mut(), &ext);
    let inj = crate::grind::theorems::erase_decl(
        m,
        ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(s.inj().clone())),
        decl_name,
    )?;
    modify_ext_state_meta(m, &ext, inj.into_obj(), |s, v| {
        s.with_inj(Theorems::from_obj(v))
    });
    Ok(())
}

/// `getExtension? attrName` (tactic-meta track): the extension registered for a `grind`-like
/// attribute, its declaration recorded as a meta use of this module.
#[lean_obj::lean_export("Lean.Meta.Grind.getExtension?", boxed)]
pub fn get_extension_q(
    m: &mut CoreM<'_>,
    attr_name: &Name,
) -> Res<lean_types::Option<lean_obj::Obj>> {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::PersistentEnvExtensionApi as _;
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    use slean_rt::containers::hash_map::HashMapExt as _;
    let map = lean_obj::monad::LeanRef::<
        lean_types::lean_std::data::hash_map::basic::HashMap<Name, lean_obj::Obj>,
    >::new(
        crate::lean_globals::lean::meta::tactic::grind::attr::EXTENSION_MAP_REF
            .get()
            .clone(),
    )
    .map(|r| r.get());
    let ext = map.and_then(|map| map.get(attr_name).cloned());
    let Some(ext) = ext else {
        return Ok(lean_types::Option::none());
    };
    let decl_name = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    >::from_obj(ext.clone())
    .ext()
    .name()
    .clone();
    crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &decl_name, true)?;
    Ok(lean_types::Option::some(ext))
}

/// The `add` handler of the attributes `mkGrindAttr` registers (`mkGrindAttr._lam_2`, its body
/// under `MetaM.run'` and `withoutExporting`; tactic-meta track): the attribute's modifier
/// dispatched to the extension (or, for `symbol`, `norm`, `unfold`, `homo` and `homo_pred`, which
/// only the default `[grind]` attribute takes, to their own stores).
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.mkGrindAttr._lam_2",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn entry_lam_add(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: lean_obj::Obj,
    _lifted_false: u8,
    attr_kind: u8,
    stx: lean_obj::Obj,
    ext: lean_obj::Obj,
    show_info: u8,
    min_indexable: u8,
    attr_name: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_types::OptionApi as _;
    use lean_types::lean::declaration::InductiveValApi as _;
    use lean_types::lean::meta::tactic::grind::attr::AttrKindView;
    use lean_types::lean::meta::tactic::grind::extension::{
        EMatchTheoremKind, EMatchTheoremKindApi as _, EMatchTheoremKindView,
    };
    let decl_name = Name::from_obj(decl_name);
    let attr_name = Name::from_obj(attr_name);
    let stx = Syntax::from_obj(stx);
    let (min_indexable, show_info) = (min_indexable != 0, show_info != 0);
    let kind = lean_types::lean::attributes::AttributeKind::from_repr(attr_kind);
    let is_default = slean_rt::containers::name::quick_cmp(&attr_name, K_GRIND.get())
        == std::cmp::Ordering::Equal;
    let only_default = |m: &mut lean_types::monad::MetaM<'_>, what: &str| -> Res<()> {
        if is_default {
            return Ok(());
        }
        crate::meta::synth_instance::throw_error(
            m,
            m!(
                what.to_string(),
                " must be set using the default `[grind]` attribute"
            ),
        )
    };
    let prio_default = || lean_obj::Nat::small(1000);
    let unit = || Ok(lean_obj::Obj::boxed(0));
    let k = crate::grind::attr::entry_get_attr_kind_from_opt(m.inner_mut(), &stx)?;
    match k.view() {
        AttrKindView::Symbol { prio } => {
            only_default(m, "symbol priorities")?;
            crate::grind::e_match_theorem::add_symbol_priority_attr(
                m,
                decl_name,
                kind,
                prio.clone(),
            )?;
            unit()
        }
        AttrKindView::Norm { post, inv } => {
            only_default(m, "normalizer")?;
            crate::simp::simp_theorems::exports::meta_add_simp_theorem(
                m,
                crate::lean_globals::lean::meta::tactic::grind::attr::NORM_EXT
                    .get()
                    .clone(),
                decl_name,
                post,
                inv,
                lean_types::lean::attributes::AttributeKind::from_repr(attr_kind),
                prio_default(),
            )?;
            unit()
        }
        AttrKindView::Unfold => {
            only_default(m, "declaration to unfold")?;
            let ok = crate::simp::attr::exports::add_decl_to_unfold(
                m,
                crate::lean_globals::lean::meta::tactic::grind::attr::NORM_EXT
                    .get()
                    .clone(),
                decl_name,
                false,
                false,
                prio_default(),
                lean_types::lean::attributes::AttributeKind::from_repr(attr_kind),
            )?;
            if !ok {
                return crate::meta::synth_instance::throw_error(
                    m,
                    m!("cannot mark declaration to be unfolded by `grind`"),
                );
            }
            unit()
        }
        AttrKindView::Homo { .. } => {
            only_default(m, "homomorphism rules")?;
            let fallback = match k.view() {
                AttrKindView::Homo { fallback } => fallback,
                _ => false,
            };
            crate::grind::homomorphism::add_homo_attr(
                m,
                decl_name,
                lean_types::lean::attributes::AttributeKind::from_repr(attr_kind),
                fallback,
            )?;
            unit()
        }
        AttrKindView::HomoPred => {
            only_default(m, "homomorphism predicates")?;
            crate::grind::homomorphism::add_homo_pred_attr(
                m,
                decl_name,
                lean_types::lean::attributes::AttributeKind::from_repr(attr_kind),
            )?;
            unit()
        }
        AttrKindView::Cases { eager } => {
            extension_add_cases_attr(m.inner_mut(), ext, decl_name, eager, kind)?;
            unit()
        }
        AttrKindView::FunCC => {
            extension_add_fun_cc_attr(m.inner_mut(), ext, decl_name, kind)?;
            unit()
        }
        AttrKindView::Ext => {
            extension_add_ext_attr(m.inner_mut(), ext, decl_name, kind)?;
            unit()
        }
        AttrKindView::Ematch { k } if matches!(k.view(), EMatchTheoremKindView::User) => {
            throw_invalid_usr_modifier(m.inner_mut())
        }
        AttrKindView::Ematch { k } => {
            let prios = crate::grind::e_match_theorem::get_global_symbol_priorities(m.inner_mut())?;
            crate::grind::e_match_theorem::extension_add_e_match_attr(
                m,
                ext,
                decl_name,
                kind,
                k.clone(),
                prios,
                show_info,
                min_indexable,
            )?;
            unit()
        }
        AttrKindView::Intro => {
            let info = crate::grind::cases::is_cases_attr_predicate_candidate_q(
                m,
                decl_name.clone(),
                false,
            )?;
            let Some(info) = info.get().cloned() else {
                return crate::meta::synth_instance::throw_error(
                    m,
                    m!(
                        "invalid `[",
                        crate::data::vocab::message::message_of_name(attr_name),
                        " intro]`, `",
                        crate::data::vocab::message_format::of_const_name_port(decl_name, false),
                        "` is not an inductive predicate"
                    ),
                );
            };
            for ctor in info.ctors().iter() {
                let prios =
                    crate::grind::e_match_theorem::get_global_symbol_priorities(m.inner_mut())?;
                crate::grind::e_match_theorem::extension_add_e_match_attr(
                    m,
                    ext.clone(),
                    ctor.clone(),
                    kind,
                    EMatchTheoremKind::default(false),
                    prios,
                    show_info,
                    min_indexable,
                )?;
            }
            unit()
        }
        AttrKindView::Infer => {
            let cases = crate::grind::cases::is_cases_attr_candidate_q(
                m.inner_mut(),
                decl_name.clone(),
                false,
            )?;
            if let Some(cases_name) = cases.get().cloned() {
                extension_add_cases_attr(
                    m.inner_mut(),
                    ext.clone(),
                    cases_name.clone(),
                    false,
                    kind,
                )?;
                let pred =
                    crate::meta::basic_misc::exports::is_inductive_predicate_q(m, cases_name)?;
                if let Some(info) = pred.get().cloned() {
                    for ctor in info.ctors().iter() {
                        let prios = crate::grind::e_match_theorem::get_global_symbol_priorities(
                            m.inner_mut(),
                        )?;
                        crate::grind::e_match_theorem::extension_add_e_match_attr(
                            m,
                            ext.clone(),
                            ctor.clone(),
                            kind,
                            EMatchTheoremKind::default(false),
                            prios,
                            show_info,
                            min_indexable,
                        )?;
                    }
                }
            } else {
                let prios =
                    crate::grind::e_match_theorem::get_global_symbol_priorities(m.inner_mut())?;
                crate::grind::emt_suggest::extension_add_ematch_attr_and_suggest(
                    m,
                    ext,
                    stx,
                    decl_name,
                    lean_types::lean::attributes::AttributeKind::from_repr(attr_kind),
                    prios,
                    min_indexable,
                    show_info,
                    false,
                )?;
            }
            unit()
        }
        AttrKindView::Inj => {
            crate::grind::injective::extension_add_injective_attr(
                m,
                ext,
                decl_name,
                lean_types::lean::attributes::AttributeKind::from_repr(attr_kind),
            )?;
            unit()
        }
    }
}

// ----- `mkGrindAttr`'s registration, its handlers' wrappers, and `registerAttr` -----

use lean_obj::Value as _;

lean_obj::import! {
    /// `mkGrindAttr`'s `erase` handler (`_lam_1`, exported below) over its captures.
    pap fn erase_handler(ext: lean_obj::Obj, empty: lean_obj::Obj, show_info: lean_obj::Obj, attr_name: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__1___boxed" / 8;
    /// `mkGrindAttr`'s `add` handler (`_lam_3`, exported below) over its captures.
    pap fn add_handler(ext: lean_obj::Obj, show_info: lean_obj::Obj, min_indexable: lean_obj::Obj, attr_name: lean_obj::Obj, empty: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___boxed" / 11;
}

/// `MetaM.run' x` from an attribute handler's `AttrM` (Lean's default `Meta.Context` and
/// `Meta.State`), the result's state dropped.
fn meta_run_prime<T>(
    c: &mut CoreM<'_>,
    x: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> Res<T>,
) -> Res<T> {
    use lean_obj::monad::MonadHandle as _;
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone();
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone();
    let (r, _) = lean_obj::monad::Layer::run(&ctx, st, c.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        let m: &mut lean_types::monad::MetaM<'_> = &mut m3;
        x(m)
    });
    r
}

/// `mkGrindAttr`'s `erase` body (`_lam_0`, `MetaM`): `declName`'s entry erased from the store
/// it belongs to (cases types, extensionality theorems, injectivity theorems, function
/// congruence, or E-matching theorems).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.mkGrindAttr._lam_0",
    via = "Lean.Meta.MetaM",
    boxed
)]
pub fn mk_grind_attr_lam_0(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: lean_obj::Obj,
    ext: lean_obj::Obj,
    _unit: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    let decl_name = Name::from_obj(decl_name);
    if crate::grind::cases::is_cases_attr_candidate(m.inner_mut(), decl_name.clone(), false)? {
        extension_erase_cases_attr(m.inner_mut(), ext, decl_name)?;
    } else if extension_is_ext_theorem(m.inner_mut(), &ext, &decl_name)? {
        extension_erase_ext_attr(m.inner_mut(), ext, decl_name)?;
    } else if extension_is_injective_theorem(m.inner_mut(), &ext, decl_name.clone())? {
        extension_erase_injective_attr(m, ext, decl_name)?;
    } else if extension_has_fun_cc_attr(m.inner_mut(), &ext, &decl_name)? {
        extension_erase_fun_cc_attr(m.inner_mut(), ext, decl_name)?;
    } else {
        extension_erase_e_match_attr(m, ext, decl_name)?;
    }
    Ok(lean_obj::Obj::boxed(0))
}

/// `mkGrindAttr`'s `erase` handler (`_lam_1`, `AttrM`): `MetaM.run'` of the body, after the
/// `[attr?]` attributes' refusal. `_empty` is the empty set the compiled code passes for the
/// default meta context's.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.mkGrindAttr._lam_1",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn mk_grind_attr_lam_1(
    c: &mut CoreM<'_>,
    ext: lean_obj::Obj,
    _empty: lean_obj::Obj,
    show_info: u8,
    attr_name: lean_obj::Obj,
    decl_name: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    meta_run_prime(c, |m| {
        if show_info != 0 {
            let n = crate::data::vocab::message::message_of_name(Name::from_obj(attr_name));
            return crate::meta::synth_instance::throw_error(
                m,
                m!(
                    "`[",
                    n.clone(),
                    "?]` is a helper attribute for displaying inferred patterns, if you want to remove the attribute, consider using `[",
                    n,
                    "]` instead"
                ),
            );
        }
        mk_grind_attr_lam_0(m, decl_name, ext, lean_obj::Obj::boxed(0))
    })
}

/// `mkGrindAttr`'s `add` handler (`_lam_3`, `AttrM`): `MetaM.run'` of the declaration's
/// non-meta use recorded, then the body (`_lam_2`) without exporting.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.mkGrindAttr._lam_3",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn mk_grind_attr_lam_3(
    c: &mut CoreM<'_>,
    ext: lean_obj::Obj,
    show_info: u8,
    min_indexable: u8,
    attr_name: lean_obj::Obj,
    _empty: lean_obj::Obj,
    decl_name: lean_obj::Obj,
    stx: lean_obj::Obj,
    attr_kind: u8,
) -> Res<lean_obj::Obj> {
    meta_run_prime(c, |m| {
        crate::env::extra_mod_uses::record_extra_mod_use_from_decl(
            m,
            Name::cast_ref(&decl_name),
            false,
        )?;
        crate::meta::imports::without_exporting(m, |m| {
            entry_lam_add(
                m,
                decl_name,
                0,
                attr_kind,
                stx,
                ext,
                show_info,
                min_indexable,
                attr_name,
            )
        })
    })
}

/// `mkGrindAttr attrName minIndexable showInfo ext ref` (private): the builtin attribute
/// `attrName` (`?`, `!` or `!?` appended for `showInfo` and `minIndexable`), its description
/// built as Lean's string interpolation builds it, applied after compilation.
#[allow(unreachable_code)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.mkGrindAttr",
    io,
    boxed
)]
pub fn mk_grind_attr(
    attr_name: Name,
    min_indexable: bool,
    show_info: bool,
    ext: lean_obj::Obj,
    r#ref: Name,
) -> Result<(), lean_types::init::system::io_error::Error> {
    // spec 036 FR4: v4.37 changed this function (port-drift); its compiled original runs there.

    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    // `{}` (an empty tree) for the default meta context, as the compiled handlers take it
    let empty = || lean_obj::Obj::boxed(1);
    let b = |v: bool| lean_obj::Obj::boxed(v as usize);
    let erase = erase_handler(
        ext.clone(),
        empty(),
        b(show_info),
        attr_name.clone().into_obj(),
    );
    let add = add_handler(
        ext,
        b(show_info),
        b(min_indexable),
        attr_name.clone().into_obj(),
        empty(),
    );
    let name = match (min_indexable, show_info) {
        (false, false) => attr_name.clone(),
        (false, true) => slean_init::core_data::init::meta::defs::name_append_after(
            attr_name.clone(),
            lean_obj::LString::new("?"),
        ),
        (true, false) => slean_init::core_data::init::meta::defs::name_append_after(
            attr_name.clone(),
            lean_obj::LString::new("!"),
        ),
        (true, true) => slean_init::core_data::init::meta::defs::name_append_after(
            attr_name.clone(),
            lean_obj::LString::new("!?"),
        ),
    };
    let s = slean_init::core_data::init::data::to_string::name::name_to_string(attr_name, true);
    let s = s.as_str();
    let header = match (min_indexable, show_info) {
        (false, false) => format!("The `[{s}]` attribute is used to annotate declarations."),
        (false, true) => format!(
            "The `[{s}?]` attribute is identical to the `[{s}]` attribute, but displays inferred pattern information."
        ),
        (true, false) => format!(
            "The `[{s}!]` attribute is used to annotate declarations, but selecting minimal indexable subterms."
        ),
        (true, true) => format!(
            "The `[{s}!?]` attribute is identical to the `[{s}!]` attribute, but displays inferred pattern information."
        ),
    };
    let descr = format!(
        "{header}When applied to an equational theorem, `[{s} =]`, `[{s} =_]`, or `[{s} _=_]`\
will mark the theorem for use in heuristic instantiations by the `{s}` tactic,\n      \
using respectively the left-hand side, the right-hand side, or both sides of the theorem.\
When applied to a function, `[{s} =]` automatically annotates the equational theorems associated with that function.\
When applied to a theorem `[{s} ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem\n      \
(that is, it will use the theorem for backwards reasoning).\
When applied to a theorem `[{s} →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses\n      \
(that is, it will use the theorem for forwards reasoning).\
The attribute `[{s}]` by itself will effectively try `[{s} ←]` (if the conclusion is sufficient for instantiation) and then `[{s} →]`.\
The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.\
For example, if a theorem `@[{s} =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,\
`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`."
    );
    let core = AttributeImplCore::mk(
        r#ref,
        name,
        lean_obj::LString::new(&descr),
        AttributeApplicationTime::AfterCompilation,
    );
    let attr = AttributeImpl::mk(core, add.into_obj(), erase.into_obj());
    crate::env::attributes::register_builtin_attribute(attr).map(drop)
}

/// `registerAttr attrName ref`: the extension `ref` names, its four attributes (`attr?`, `attr`,
/// `attr!?`, `attr!`, in Lean's order), and its entry in `extensionMapRef`.
#[lean_obj::lean_export("Lean.Meta.Grind.registerAttr", io, boxed)]
pub fn register_attr(
    attr_name: Name,
    r#ref: Name,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use slean_rt::containers::hash_map::HashMapExt as _;
    let ext = crate::grind::extension::mk_extension(r#ref.clone())?;
    for (min_indexable, show_info) in [(false, true), (false, false), (true, true), (true, false)] {
        mk_grind_attr(
            attr_name.clone(),
            min_indexable,
            show_info,
            ext.clone(),
            r#ref.clone(),
        )?;
    }
    type Map = lean_types::lean_std::data::hash_map::basic::HashMap<Name, lean_obj::Obj>;
    let r = lean_obj::monad::LeanRef::<Map>::new(
        crate::lean_globals::lean::meta::tactic::grind::attr::EXTENSION_MAP_REF
            .get()
            .clone(),
    )
    .expect("extensionMapRef is an IO.Ref");
    r.modify(|map| map.insert(attr_name, ext.clone()));
    Ok(ext)
}
