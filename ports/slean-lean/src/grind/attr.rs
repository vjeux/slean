//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/Attr.lean`: `getAttrKindCore` (the
//! `grind` attribute modifier's kind, the quotation patterns of `Parser.Attr.grindMod` as the
//! compiled match checks them: the modifier's node kind, then its optional arguments' null nodes)
//! and `getAttrKindFromOpt`. The tactic-meta track adds the extension queries and updates
//! (`Extension.is*`/`add*`/`erase*Attr`, `isGlobalSplit`, `getExtension?`,
//! `throwInvalidUsrModifier`) and `mkGrindAttr`'s `add` handler; kernel perf adds `mkGrindAttr`'s
//! registration with its handlers and `registerAttr`. v4.37 adds `normSymExt` (the `Sym.simp`
//! normalization theorems the `[grind norm]`/`[grind unfold]` attributes populate together with
//! `normExt`) and the attributes' `isGuardedBy` (`registerAutomationAttr`).
//!
//! Safe code over the `CoreM` handle and lean-types views; entries from export!.

use crate::grind::handles::Res;
use crate::m;
use lean_obj::Nat;
use lean_types::List;
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::head_index::HeadIndex;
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
    CLS_NORM_SYM = "grind.norm.sym",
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
fn add_body(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: lean_obj::Obj,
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
            add_norm_theorem(m, decl_name, post, inv, kind, prio_default())?;
            unit()
        }
        AttrKindView::Unfold => {
            only_default(m, "declaration to unfold")?;
            if !add_norm_decl_to_unfold(m, decl_name, kind)? {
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

// ----- `normSymExt`: the `Sym.simp` normalization theorems -----

use lean_types::lean::meta::tactic::grind::attr::{
    NormSymEntry, NormSymEntryView, NormSymTheorems,
};

/// `NormSymTheorems.addEntry s e`: `e`'s theorem inserted into `pre` or `post`, or its entry added
/// to the `Sym.dsimp` declarations.
#[lean_obj::lean_export("Lean.Meta.Grind.NormSymTheorems.addEntry")]
pub fn norm_sym_theorems_add_entry(s: NormSymTheorems, e: NormSymEntry) -> NormSymTheorems {
    match e.view() {
        NormSymEntryView::Pre { thm } => {
            let pre = crate::sym::simp::theorems::theorems_insert(s.pre().clone(), thm.clone());
            s.with_pre(pre)
        }
        NormSymEntryView::Post { thm } => {
            let post = crate::sym::simp::theorems::theorems_insert(s.post().clone(), thm.clone());
            s.with_post(post)
        }
        NormSymEntryView::Dsimp { entry } => {
            let dsimp = crate::sym::d_simp::rewrite::decls_add_entry(s.dsimp().clone(), entry);
            s.with_dsimp(dsimp)
        }
    }
}

/// `NormSymEntry.declName?` (private): the declaration an entry refers to (entries on private
/// declarations are not exported).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.NormSymEntry.declName?"
)]
pub fn norm_sym_entry_decl_name_q(e: NormSymEntry) -> lean_types::Option<Name> {
    use lean_types::OptionApi as _;
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::meta::sym::d_simp::rewrite::EntryView;
    use lean_types::lean::meta::sym::simp::theorems::{Theorem, TheoremApi as _};
    let of_thm = |thm: &Theorem| match thm.expr().view() {
        ExprView::Const { decl_name, .. } => lean_types::Option::some(decl_name.clone()),
        _ => lean_types::Option::none(),
    };
    match e.view() {
        NormSymEntryView::Pre { thm } | NormSymEntryView::Post { thm } => of_thm(thm),
        NormSymEntryView::Dsimp { entry } => match entry.view() {
            EntryView::Thm { thm } => of_thm(thm),
            EntryView::Unfold { decl_name } => lean_types::Option::some(decl_name.clone()),
        },
    }
}

/// `normSymExt`'s `exportEntry?` (`initFn._lam_2`): an entry on a private declaration only at the
/// private level, any other at every level.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.initFn._lam_2._@.Lean.Meta.Tactic.Grind.Attr.2087691235._hygCtx._hyg.2",
    boxed
)]
pub fn norm_sym_export_entry(_env: &lean_obj::Obj, e: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::OptionApi as _;
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let private = norm_sym_entry_decl_name_q(NormSymEntry::cast_ref(&e).clone())
        .get()
        .is_some_and(crate::core::private_name::is_private_name);
    let some = lean_types::Option::<lean_obj::Obj>::some(e);
    if private {
        let none = lean_types::Option::<lean_obj::Obj>::none();
        OLeanEntries::<lean_types::Option<lean_obj::Obj>>::mk(none.clone(), none, some).into_obj()
    } else {
        OLeanEntries::<lean_types::Option<lean_obj::Obj>>::mk(some.clone(), some.clone(), some)
            .into_obj()
    }
}

/// `normSymExt`'s `finalizeImport := id` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.initFn._lam_0._@.Lean.Meta.Tactic.Grind.Attr.2087691235._hygCtx._hyg.2",
    boxed
)]
pub fn norm_sym_finalize_import(s: &lean_obj::Obj) -> lean_obj::Obj {
    s.clone()
}

lean_obj::import! {
    /// `NormSymTheorems.addEntry` (exported above).
    pap fn norm_sym_add_entry_pap() -> lean_obj::closure::Closure = "l_Lean_Meta_Grind_NormSymTheorems_addEntry" / 2;
    /// `normSymExt`'s `exportEntry?` (exported above).
    pap fn norm_sym_export_entry_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2____boxed" / 2;
    /// `normSymExt`'s `finalizeImport` (exported above).
    pap fn norm_sym_finalize_import_pap() -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2____boxed" / 1;
}

/// `builtin_initialize normSymExt : SimpleScopedEnvExtension NormSymEntry NormSymTheorems ←
/// registerSimpleScopedEnvExtension { initial := {}, addEntry := NormSymTheorems.addEntry,
/// exportEntry? := … }`: its `initFn` (`finalizeImport := id`, no `entryDecl?`). The descriptor's
/// closures are compiled-code closures (a snapshot holds the descriptor).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.initFn._@.Lean.Meta.Tactic.Grind.Attr.2087691235._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_norm_sym_ext() -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    let initial: NormSymTheorems = lean_types::derive::Inhabited::default_value();
    let descr = crate::env::scoped_env_extension::simple_scoped_env_ext_descr_mk::<
        lean_obj::Obj,
        NormSymTheorems,
    >(
        crate::core::rt::names::name(&["Lean", "Meta", "Grind", "normSymExt"]),
        norm_sym_add_entry_pap().into_obj(),
        initial,
        norm_sym_finalize_import_pap().into_obj(),
        norm_sym_export_entry_pap().into_obj(),
        false,
        false,
        lean_types::Option::none(),
    );
    let descr = lean_types::lean::scoped_env_extension::SimpleScopedEnvExtensionDescr::<
        lean_obj::Obj,
        lean_obj::Obj,
    >::from_obj(descr.into_obj());
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(descr)
}

/// `normSymExt.getState env` (its `Inhabited` instance the empty theorem sets).
pub fn norm_sym_ext_state(env: lean_types::lean::environment::LeanEnvironment) -> NormSymTheorems {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::ScopedEnvExtensionApi as _;
    let ext = lean_types::lean::scoped_env_extension::ScopedEnvExtension::<
        lean_obj::Obj,
        lean_obj::Obj,
        lean_obj::Obj,
    >::from_obj(
        crate::lean_globals::lean::meta::tactic::grind::attr::NORM_SYM_EXT
            .get()
            .clone(),
    );
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    let initial: NormSymTheorems = lean_types::derive::Inhabited::default_value();
    let inst = lean_types::init::prelude::Inhabited::<lean_obj::Obj>::from_obj(initial.into_obj());
    NormSymTheorems::from_obj(crate::env::scoped_env_extension::get_state(
        &inst,
        &ext,
        env,
        &async_mode,
        false,
    ))
}

/// `try x catch ex => h ex` in `MetaM`: interrupts and runtime exceptions are rethrown.
fn try_catch<T>(
    m: &mut lean_types::monad::MetaM<'_>,
    x: impl FnOnce(&mut lean_types::monad::MetaM<'_>) -> Res<T>,
    h: impl FnOnce(&mut lean_types::monad::MetaM<'_>, Exception) -> Res<T>,
) -> Res<T> {
    match x(m) {
        Ok(v) => Ok(v),
        Err(ex) => {
            if crate::env::exception::is_interrupt(&ex)
                || crate::env::core_m::is_runtime(ex.clone())
            {
                Err(ex)
            } else {
                h(m, ex)
            }
        }
    }
}

/// `trace[grind.norm.sym] "skipping …{.ofConstName declName}`: {ex.toMessageData}"`.
fn trace_skipping(
    m: &mut lean_types::monad::MetaM<'_>,
    what: &str,
    decl_name: &Name,
    ex: Exception,
) -> Res<()> {
    let msg = crate::env::exception::to_message_data(ex);
    let decl_name = decl_name.clone();
    crate::core::rt::trace::trace(m, CLS_NORM_SYM.get(), || {
        m!(
            what.to_string(),
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
            "`: ",
            msg
        )
    })
}

/// `mkNormSymTheorem? thm` (private): the `Sym.simp` theorem of a `[grind norm]` theorem, or `none`
/// (with a trace) if it is not a global declaration or cannot be converted.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.mkNormSymTheorem?",
    boxed
)]
pub fn mk_norm_sym_theorem_q(
    m: &mut lean_types::monad::MetaM<'_>,
    thm: lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorem,
) -> Res<lean_types::Option<lean_types::lean::meta::sym::simp::theorems::Theorem>> {
    use lean_types::OptionApi as _;
    use lean_types::lean::expr::ExprView;
    use lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheoremApi as _;
    // Global simp theorems, including the reversed ones (`[grind norm ←]`), are stored as
    // constants: `mkSimpTheoremFromConst` creates an auxiliary lemma when it has to adapt the
    // statement.
    let ExprView::Const { decl_name, .. } = thm.proof().view() else {
        let key = crate::simp::simp_theorems::exports::origin_key(thm.origin());
        crate::core::rt::trace::trace(m, CLS_NORM_SYM.get(), || {
            m!(
                "skipping `",
                crate::data::vocab::message::message_of_name(key),
                "`, not a global declaration"
            )
        })?;
        return Ok(lean_types::Option::none());
    };
    let decl_name = decl_name.clone();
    try_catch(
        m,
        |m| {
            let t = crate::sym::simp::theorems::mk_theorem_from_decl(m, &decl_name)?;
            Ok(lean_types::Option::some(t))
        },
        |m, ex| {
            trace_skipping(m, "skipping `", &decl_name, ex)?;
            Ok(lean_types::Option::none())
        },
    )
}

/// `addNormTheorem declName post inv attrKind prio`: the `[grind norm]` theorem `declName` added
/// to `normExt` and, as a `Sym.simp` theorem (with its `rfl` form for `Sym.dsimp` when `post`), to
/// `normSymExt`.
#[lean_obj::lean_export("Lean.Meta.Grind.addNormTheorem", boxed, repr(x3 = u8))]
pub fn add_norm_theorem(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    post: bool,
    inv: bool,
    attr_kind: lean_types::lean::attributes::AttributeKind,
    prio: Nat,
) -> Res<()> {
    use lean_types::OptionApi as _;
    use lean_types::lean::meta::sym::d_simp::rewrite::{Entry, EntryApi as _};
    use lean_types::lean::meta::tactic::simp::simp_theorems::{
        SimpEntry, SimpEntryApi as _, SimpTheoremApi as _,
    };
    let is_exporting = !matches!(
        attr_kind,
        lean_types::lean::attributes::AttributeKind::Local
    ) && !crate::core::private_name::is_private_name(&decl_name);
    let simp_thms = crate::meta::imports::with_exporting(m, is_exporting, |m| {
        crate::simp::simp_theorems::mk_simp_theorem_from_const(m, &decl_name, post, inv, prio, true)
    })?;
    let norm_ext = crate::lean_globals::lean::meta::tactic::grind::attr::NORM_EXT
        .get()
        .clone();
    let norm_sym_ext = crate::lean_globals::lean::meta::tactic::grind::attr::NORM_SYM_EXT
        .get()
        .clone();
    for simp_thm in simp_thms {
        crate::grind::handles::scoped_env_extension_add(
            m,
            &norm_ext,
            SimpEntry::thm(simp_thm.clone()).into_obj(),
            attr_kind,
        )?;
        let Some(thm) = mk_norm_sym_theorem_q(m, simp_thm.clone())?.get().cloned() else {
            continue;
        };
        let e = if post {
            NormSymEntry::post(thm.clone())
        } else {
            NormSymEntry::pre(thm.clone())
        };
        crate::grind::handles::scoped_env_extension_add(m, &norm_sym_ext, e.into_obj(), attr_kind)?;
        if post && simp_thm.rfl() {
            crate::grind::handles::scoped_env_extension_add(
                m,
                &norm_sym_ext,
                NormSymEntry::dsimp(Entry::thm(thm)).into_obj(),
                attr_kind,
            )?;
        }
    }
    Ok(())
}

/// `addNormSymDeclToUnfold declName attrKind`: the `[grind unfold]` declaration `declName`'s
/// equational theorems added to `normSymExt` as `post` theorems, and its `Sym.dsimp` entries
/// (nothing for a reducible declaration, which `Sym` preprocessing unfolds eagerly; a trace when
/// it cannot be unfolded).
#[lean_obj::lean_export("Lean.Meta.Grind.addNormSymDeclToUnfold", boxed, repr(x1 = u8))]
pub fn add_norm_sym_decl_to_unfold(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<()> {
    let env = crate::core::rt::core_m::CoreOps::env(m.inner_mut()).clone();
    if (crate::env::reducibility_attrs::get_reducibility_status_core_ex(env, decl_name.clone())
        as u8)
        == 0
    {
        return Ok(());
    }
    let norm_sym_ext = crate::lean_globals::lean::meta::tactic::grind::attr::NORM_SYM_EXT
        .get()
        .clone();
    let ext2 = norm_sym_ext.clone();
    try_catch(
        m,
        |m| {
            let thms = crate::sym::simp::theorems::mk_theorems_from_decl(m, &decl_name)?;
            for thm in thms.iter() {
                crate::grind::handles::scoped_env_extension_add(
                    m,
                    &norm_sym_ext,
                    NormSymEntry::post(thm.clone()).into_obj(),
                    attr_kind,
                )?;
            }
            for e in crate::sym::d_simp::rewrite::decls_mk_entries(m, &decl_name)? {
                crate::grind::handles::scoped_env_extension_add(
                    m,
                    &ext2,
                    NormSymEntry::dsimp(e).into_obj(),
                    attr_kind,
                )?;
            }
            Ok(())
        },
        |m, ex| trace_skipping(m, "skipping unfold `", &decl_name, ex),
    )
}

/// `addNormDeclToUnfold declName attrKind`: the `[grind unfold]` declaration `declName` added to
/// `normExt` and `normSymExt`; `false` if it cannot be unfolded.
#[lean_obj::lean_export("Lean.Meta.Grind.addNormDeclToUnfold", boxed, repr(x1 = u8))]
pub fn add_norm_decl_to_unfold(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    attr_kind: lean_types::lean::attributes::AttributeKind,
) -> Res<bool> {
    let ok = crate::simp::attr::exports::add_decl_to_unfold(
        m,
        crate::lean_globals::lean::meta::tactic::grind::attr::NORM_EXT
            .get()
            .clone(),
        decl_name.clone(),
        false,
        false,
        Nat::small(1000),
        attr_kind,
    )?;
    if !ok {
        return Ok(false);
    }
    add_norm_sym_decl_to_unfold(m, decl_name, attr_kind)?;
    Ok(true)
}

// ----- `mkGrindAttr`'s registration, its handlers, and `registerAttr` -----

use lean_obj::Value as _;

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

/// `mkGrindAttr`'s `erase` body (`MetaM`): `declName`'s entry erased from the store it belongs to
/// (cases types, extensionality theorems, injectivity theorems, function congruence, or E-matching
/// theorems).
fn erase_body(
    m: &mut lean_types::monad::MetaM<'_>,
    decl_name: Name,
    ext: lean_obj::Obj,
) -> Res<()> {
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
    Ok(())
}

lean_obj::import! {
    /// `mkGrindAttr`'s `erase` handler (`_lam_1`, exported below) over its captures.
    pap fn erase_handler_pap(ext: lean_obj::Obj, empty: lean_obj::Obj, show_info: lean_obj::Obj, attr_name: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___boxed" / 8;
    /// `mkGrindAttr`'s `add` handler (`_lam_3`, exported below) over its captures.
    pap fn add_handler_pap(ext: lean_obj::Obj, show_info: lean_obj::Obj, min_indexable: lean_obj::Obj, attr_name: lean_obj::Obj, empty: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__4___boxed" / 11;
    /// `mkGrindAttr`'s `isGuardedBy` (`_lam_4`, exported below) over its captures.
    pap fn is_guarded_by_pap(empty: lean_obj::Obj, ext: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__5___boxed" / 8;
}

/// `mkGrindAttr`'s `erase` handler (`_lam_1`, `AttrM`): `MetaM.run'` of the body, after the
/// `[attr?]` attributes' refusal. `_empty` is the empty set the compiled code passes for the
/// default meta context's.
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.mkGrindAttr._lam_2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn erase_handler(
    c: &mut CoreM<'_>,
    ext: lean_obj::Obj,
    _empty: lean_obj::Obj,
    show_info: u8,
    attr_name: lean_obj::Obj,
    decl_name: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    let (show_info, attr_name, decl_name) = (
        show_info != 0,
        Name::from_obj(attr_name),
        Name::from_obj(decl_name),
    );
    meta_run_prime(c, |m| {
        if show_info {
            let n = crate::data::vocab::message::message_of_name(attr_name);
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
        erase_body(m, decl_name, ext)?;
        Ok(lean_obj::Obj::boxed(0))
    })
}

/// `mkGrindAttr`'s `add` handler (`_lam_3`, `AttrM`): `MetaM.run'` of the declaration's non-meta
/// use recorded, then the body without exporting.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.mkGrindAttr._lam_4",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn add_handler(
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
    let (attr_name, decl_name, stx) = (
        Name::from_obj(attr_name),
        Name::from_obj(decl_name),
        Syntax::from_obj(stx),
    );
    meta_run_prime(c, |m| {
        crate::env::extra_mod_uses::record_extra_mod_use_from_decl(m, &decl_name, false)?;
        crate::meta::imports::without_exporting(m, |m| {
            add_body(
                m,
                decl_name.into_obj(),
                attr_kind,
                stx.into_obj(),
                ext,
                show_info,
                min_indexable,
                attr_name.into_obj(),
            )
        })
    })
}

/// `mkGrindAttr`'s `isGuardedBy` (`_lam_4`, `CoreM`): `(ext.isGuardedBy p declName stx).run'`
/// (`_empty` the empty set the compiled code passes for the default meta context's).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.Attr.0.Lean.Meta.Grind.mkGrindAttr._lam_5",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn is_guarded_by_handler(
    c: &mut CoreM<'_>,
    _empty: lean_obj::Obj,
    ext: &lean_obj::Obj,
    p: lean_obj::Obj,
    decl_name: Name,
    stx: &Syntax,
) -> Res<bool> {
    meta_run_prime(c, |m| extension_is_guarded_by(m, ext, &p, &decl_name, stx))
}

/// `p n` for the predicate `p : Name → Bool` an automation attribute's `isGuardedBy` gets.
fn holds(p: &lean_obj::Obj, n: &Name) -> bool {
    lean_obj::closure::Closure::from_obj(p.clone())
        .apply1(n.clone().into_obj())
        .unbox()
        .is_some_and(|b| b != 0)
}

/// `allGuarded thms`: `thms` is non-empty and each has a symbol (a constant or a projection's
/// structure) satisfying `p` (a theorem is only activated once all of its symbols occur in the
/// goal).
fn all_guarded(p: &lean_obj::Obj, symbols: impl IntoIterator<Item = List<HeadIndex>>) -> bool {
    use lean_types::lean::head_index::HeadIndexView;
    let mut any = false;
    for syms in symbols {
        any = true;
        let ok = syms.iter().any(|h| match h.view() {
            HeadIndexView::Const { const_name } => holds(p, const_name),
            HeadIndexView::Proj { struct_name, .. } => holds(p, struct_name),
            _ => false,
        });
        if !ok {
            return false;
        }
    }
    any
}

/// `Extension.isGuardedBy ext p declName stx` (private): `grind` only uses `declName`, as added to
/// `ext` by the attribute syntax `stx`, on terms that contain a constant satisfying `p` (see
/// `registerAutomationAttr`).
fn extension_is_guarded_by(
    m: &mut lean_types::monad::MetaM<'_>,
    ext: &lean_obj::Obj,
    p: &lean_obj::Obj,
    decl_name: &Name,
    stx: &Syntax,
) -> Res<bool> {
    use lean_types::OptionApi as _;
    use lean_types::lean::declaration::{ConstantInfoView, InductiveValApi as _};
    use lean_types::lean::meta::tactic::grind::attr::AttrKindView;
    use lean_types::lean::meta::tactic::grind::extension::{
        EMatchTheorem, EMatchTheoremApi as _, EMatchTheoremKindView, ExtensionStateApi as _,
        InjectiveTheorem, InjectiveTheoremApi as _,
    };
    use lean_types::lean::meta::tactic::grind::theorems::{Origin, OriginApi as _};
    let ematch_guarded = |m: &mut lean_types::monad::MetaM<'_>, origins: Vec<Name>| -> bool {
        let st = state(m.inner_mut(), ext);
        let thms = st.ematch();
        let mut syms: Vec<List<HeadIndex>> = Vec::new();
        for o in origins {
            let found = crate::grind::theorems::find(
                lean_types::lean::meta::tactic::grind::theorems::Theorems::<lean_obj::Obj>::cast_ref(
                    thms.obj(),
                ),
                &Origin::decl(o),
            );
            for t in found.iter() {
                syms.push(EMatchTheorem::cast_ref(t).symbols().clone());
            }
        }
        all_guarded(p, syms)
    };
    let decl_guarded = |m: &mut lean_types::monad::MetaM<'_>| -> Res<bool> {
        let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
        let env = crate::core::rt::core_m::CoreOps::env(m.inner_mut()).clone();
        let ctor_or_axiom = matches!(
            info.view(),
            ConstantInfoView::CtorInfo { .. } | ConstantInfoView::AxiomInfo { .. }
        );
        if crate::core::original_const_kind::was_originally_theorem(env, decl_name.clone())
            || ctor_or_axiom
        {
            Ok(ematch_guarded(m, vec![decl_name.clone()]))
        } else {
            let eqns = crate::meta::eqns::get_eqns_for_q(m, decl_name)?.unwrap_or_default();
            Ok(ematch_guarded(m, eqns))
        }
    };
    let k = get_attr_kind_from_opt(m.inner_mut(), stx)?;
    match k.view() {
        AttrKindView::Symbol { .. } | AttrKindView::FunCC | AttrKindView::Unfold => {
            Ok(holds(p, decl_name))
        }
        AttrKindView::Norm { inv, .. } => {
            let pred = |n: &Name| holds(p, n);
            crate::simp::simp_theorems::is_simp_theorem_from_const_guarded_by(
                m, &pred, decl_name, inv,
            )
        }
        AttrKindView::Inj => {
            let st = state(m.inner_mut(), ext);
            let found = crate::grind::theorems::find(
                lean_types::lean::meta::tactic::grind::theorems::Theorems::<lean_obj::Obj>::cast_ref(
                    st.inj().obj(),
                ),
                &Origin::decl(decl_name.clone()),
            );
            Ok(all_guarded(
                p,
                found
                    .iter()
                    .map(|t| InjectiveTheorem::cast_ref(t).symbols().clone())
                    .collect::<Vec<_>>(),
            ))
        }
        AttrKindView::Ematch { k } if matches!(k.view(), EMatchTheoremKindView::User) => Ok(false),
        AttrKindView::Ematch { .. } => decl_guarded(m),
        AttrKindView::Intro => {
            let info = crate::grind::cases::is_cases_attr_predicate_candidate_q(
                m,
                decl_name.clone(),
                false,
            )?;
            let Some(info) = info.get().cloned() else {
                return Ok(false);
            };
            let ctors: Vec<Name> = info.ctors().iter().cloned().collect();
            Ok(ematch_guarded(m, ctors))
        }
        AttrKindView::Infer => {
            if crate::grind::cases::is_cases_attr_candidate(
                m.inner_mut(),
                decl_name.clone(),
                false,
            )? {
                return Ok(false);
            }
            decl_guarded(m)
        }
        AttrKindView::Cases { .. }
        | AttrKindView::Ext
        | AttrKindView::Homo { .. }
        | AttrKindView::HomoPred => Ok(false),
    }
}

/// `mkGrindAttr attrName minIndexable showInfo ext ref` (private): the builtin attribute
/// `attrName` (`?`, `!` or `!?` appended for `showInfo` and `minIndexable`), its description
/// built as Lean's string interpolation builds it, applied after compilation.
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
    use lean_types::lean::attributes::{
        AttributeApplicationTime, AttributeImpl, AttributeImplApi as _, AttributeImplCore,
        AttributeImplCoreApi as _,
    };
    // `{}` (an empty tree) for the default meta context, as the compiled handlers take it
    let empty = || lean_obj::Obj::boxed(1);
    let b = |v: bool| lean_obj::Obj::boxed(v as usize);
    let erase = erase_handler_pap(
        ext.clone(),
        empty(),
        b(show_info),
        attr_name.clone().into_obj(),
    );
    let add = add_handler_pap(
        ext.clone(),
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
    // `registerAutomationAttr name fun p declName stx => (ext.isGuardedBy p declName stx).run'`
    let is_guarded_by = is_guarded_by_pap(empty(), ext);
    crate::env::attributes::register_automation_attr(name.clone(), is_guarded_by.into_obj())?;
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
    let attr = AttributeImpl::mk(
        core,
        add.into_obj(),
        erase.into_obj(),
        crate::env::attributes::default_forwarded_attrs(),
    );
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

/// This module's closed constants (spec 016): the `Inhabited` instances of `NormSymEntry` and
/// `NormSymTheorems` (lean-types skips their exported functions), each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_types::lean::meta::tactic::grind::attr::{NormSymEntry, NormSymTheorems};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedNormSymEntry.default", module = "Lean.Meta.Tactic.Grind.Attr")] pub c_l_lean_meta_grind_instinhabitednormsymentry_default "Lean.Meta.Grind.instInhabitedNormSymEntry.default" = {
        lean_obj::Value::into_obj(<NormSymEntry as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedNormSymEntry", module = "Lean.Meta.Tactic.Grind.Attr")] pub c_l_lean_meta_grind_instinhabitednormsymentry "Lean.Meta.Grind.instInhabitedNormSymEntry" = { c_l_lean_meta_grind_instinhabitednormsymentry_default() } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedNormSymTheorems.default", module = "Lean.Meta.Tactic.Grind.Attr")] pub c_l_lean_meta_grind_instinhabitednormsymtheorems_default "Lean.Meta.Grind.instInhabitedNormSymTheorems.default" = {
        lean_obj::Value::into_obj(<NormSymTheorems as lean_types::derive::Inhabited>::default_value())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Grind.instInhabitedNormSymTheorems", module = "Lean.Meta.Tactic.Grind.Attr")] pub c_l_lean_meta_grind_instinhabitednormsymtheorems "Lean.Meta.Grind.instInhabitedNormSymTheorems" = { c_l_lean_meta_grind_instinhabitednormsymtheorems_default() } }
}
