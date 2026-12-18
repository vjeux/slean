//! Port of `Lean.Compiler.LCNF.Visibility` (`src/Lean/Compiler/LCNF/Visibility.lean`, Copyright
//! Lean FRO, Apache 2.0) on lean-obj's safe API: the module system's visibility inference for
//! compiled declarations (`markDeclPublicRec`, the `inferVisibility` pass), the phase-distinction
//! check `checkMeta`, and `checkTemplateVisibility`.

use crate::compiler::lcnf::basic::alt_code;
use crate::compiler::lcnf::compiler_m::CompilerTrace;
use crate::core::rt::core_m::CoreOps;
use crate::core::rt::names::name;
use lean_obj::{LArray, Nat};
use lean_types::init::prelude::Name;
use lean_types::init::prelude::NameApi as _;
use lean_types::lean::compiler::lcnf::basic::SignatureApi as _;
use lean_types::lean::compiler::lcnf::basic::{
    CasesApi as _, Code, CodeView, Decl, DeclApi as _, DeclValueView, FunDeclApi as _,
    LetDeclApi as _, LetValueView, Purity,
};
use lean_types::lean::environment::{
    EffectiveImportApi as _, EnvironmentHeaderApi as _, LeanEnvironment,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::setup::ImportApi as _;
use lean_types::monad::CompilerM;
use lean_types::prelude::*;

type Res<T> = Result<T, Exception>;

use crate::compiler_ir::compiler::lcnf::public_decls_ext::{is_decl_public, set_decl_public};

/// `collectUsedDecls code`: the constants `code` references, in `NameSet` order.
fn collect_used_decls(code: &Code) -> Vec<Name> {
    fn go(code: &Code, s: &mut Vec<Name>) {
        match code.view() {
            CodeView::Let { decl, k } => {
                match decl.value().view() {
                    LetValueView::Const { decl_name, .. }
                    | LetValueView::Fap {
                        r#fn: decl_name, ..
                    }
                    | LetValueView::Pap {
                        r#fn: decl_name, ..
                    } => s.push(decl_name.clone()),
                    _ => {}
                }
                go(k, s);
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k, .. } => {
                go(k, s);
                go(decl.value(), s);
            }
            CodeView::Cases { cases } => {
                for alt in cases.alts().iter() {
                    go(alt_code(alt), s);
                }
            }
            _ => {}
        }
    }
    let mut s = Vec::new();
    go(code, &mut s);
    s.sort_by(slean_rt::containers::name::quick_cmp);
    s.dedup_by(|a, b| slean_rt::containers::name::quick_cmp(a, b) == std::cmp::Ordering::Equal);
    s
}

fn decl_code(decl: &Decl) -> Option<Code> {
    match decl.value().view() {
        DeclValueView::Code { code } => Some(code.clone()),
        _ => None,
    }
}

/// `shouldExportBody decl`.
fn should_export_body(m: &mut CompilerM<'_>, pu: Purity, decl: &Decl) -> Res<bool> {
    if crate::compiler::lcnf::basic_ports::entries::decl_is_template_like(
        m.inner_mut(),
        pu,
        decl.clone(),
    )? {
        return Ok(true);
    }
    let Some(code) = decl_code(decl) else {
        return Ok(false);
    };
    let env = crate::env::environment::set_exporting(m.inner().env().clone(), true);
    let is_defn =
        crate::env::environment::find_async_q(env, decl.to_signature().name().clone(), false)
            .get()
            .is_some_and(|c| c.kind() == lean_types::lean::environment::ConstantKind::Defn);
    let small =
        crate::core::rt::options::get_nat(m.inner().options(), &name(&["compiler", "small"]), 1);
    Ok(is_defn && crate::compiler::lcnf::basic::size_le(pu, &code, &Nat::small(small)))
}

/// `markDeclPublicRec phase decl`.
pub fn mark_decl_public_rec(m: &mut CompilerM<'_>, pu: Purity, phase: u8, decl: &Decl) -> Res<()> {
    let dn = decl.to_signature().name().clone();
    m.inner_mut()
        .modify_env(|env| set_decl_public(env, dn.clone()));
    if should_export_body(m, pu, decl)? {
        let env = m.inner().env().clone();
        if !crate::compiler::lcnf::phase_ext::is_decl_transparent(
            env,
            lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase),
            &dn,
        ) {
            let cls = name(&["Compiler", "inferVisibility"]);
            crate::core::rt::trace::trace(&mut CompilerTrace(m), &cls, || {
                crate::m!(
                    "Marking ",
                    dn.clone(),
                    " as transparent because it is opaque and its body looks relevant"
                )
            })?;
            m.inner_mut().modify_env(|env| {
                crate::compiler::lcnf::phase_ext::set_decl_transparent(
                    env,
                    lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase),
                    dn.clone(),
                )
            });
        }
        if let Some(code) = decl_code(decl) {
            for r in collect_used_decls(&code) {
                let found = crate::compiler::lcnf::phase_ext::get_local_decl_at(
                    m,
                    &r,
                    lean_types::lean::compiler::lcnf::compiler_m::Phase::from_repr(phase),
                )?;
                if let Some(ref_decl) = found.get().cloned() {
                    if !is_decl_public(&m.inner().env().clone(), &r) {
                        let cls = name(&["Compiler", "inferVisibility"]);
                        crate::core::rt::trace::trace(&mut CompilerTrace(m), &cls, || {
                            crate::m!(
                                "Marking ",
                                r.clone(),
                                " as opaque because it is used by transparent ",
                                dn.clone()
                            )
                        })?;
                        mark_decl_public_rec(m, pu, phase, &ref_decl)?;
                    }
                }
            }
        }
    }
    Ok(())
}

fn of_const_name(n: &Name) -> lean_types::lean::message::MessageData {
    crate::data::vocab::message_format::of_const_name_port(n.clone(), false)
}

/// `env.header.modules[modIdx]?.any (!·.isExported)`.
fn module_not_exported(env: &LeanEnvironment, mod_idx: &Nat) -> bool {
    let header = crate::env::environment::header(env);
    let i = mod_idx.to_small();
    i.and_then(|i| {
        header
            .modules()
            .iter()
            .nth(i)
            .map(|imp| !imp.to_import().is_exported())
    })
    .unwrap_or(false)
}

/// `env.header.moduleNames[modIdx]!`.
fn module_name(env: &LeanEnvironment, mod_idx: &Nat) -> Name {
    let header = crate::env::environment::header(env);
    mod_idx
        .to_small()
        .map(|i| {
            lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
                .get(i)
                .cloned()
                .unwrap_or_else(lean_types::init::prelude::Name::anonymous)
        })
        .unwrap_or_else(Name::anonymous)
}

fn throw<T>(m: &mut CompilerM<'_>, msg: lean_types::lean::message::MessageData) -> Res<T> {
    crate::compiler::lcnf::compiler_m::throw_error(m, msg)
}

/// `checkMeta origDecl`.
pub fn check_meta(m: &mut CompilerM<'_>, pu: Purity, orig_decl: &Decl) -> Res<()> {
    let env = m.inner().env().clone();
    let opts = m.inner().options().clone();
    if !crate::env::environment::header(&env).is_module()
        || crate::core::rt::options::get_bool(&opts, &name(&["compiler", "inLeanIR"]), false)
        || !crate::core::rt::options::get_bool(&opts, &name(&["compiler", "checkMeta"]), true)
    {
        return Ok(());
    }
    // `IRPhases`: runtime, comptime, all (`Lean.IRPhases`).
    let ir_phases = crate::compiler_ir::compiler::meta_attr::get_ir_phases(
        env,
        orig_decl.to_signature().name().clone(),
    );
    if ir_phases == lean_types::lean::setup::IRPhases::All {
        return Ok(());
    }
    let is_public = !crate::core::private_name::is_private_name(orig_decl.to_signature().name());
    let mut visited: Vec<Name> = Vec::new();
    check_meta_go(
        m,
        pu,
        orig_decl,
        ir_phases == lean_types::lean::setup::IRPhases::Comptime,
        is_public,
        orig_decl,
        &mut visited,
    )
}

fn check_meta_go(
    m: &mut CompilerM<'_>,
    pu: Purity,
    orig_decl: &Decl,
    is_meta: bool,
    is_public: bool,
    decl: &Decl,
    visited: &mut Vec<Name>,
) -> Res<()> {
    let Some(code) = decl_code(decl) else {
        return Ok(());
    };
    let orig = orig_decl.to_signature().name().clone();
    for r in collect_used_decls(&code) {
        if visited.contains(&r) {
            continue;
        }
        visited.push(r.clone());
        let env = m.inner().env().clone();
        if is_meta && is_public {
            if let Some(mod_idx) = crate::env::environment::get_module_idx_for_q(&env, &r)
                .get()
                .cloned()
            {
                if crate::compiler_ir::compiler::meta_attr::is_marked_meta(env.clone(), r.clone()) {
                    if module_not_exported(&env, &mod_idx) {
                        let msg = crate::m!(
                            "Invalid public `meta` definition `",
                            of_const_name(&orig),
                            "`, `",
                            of_const_name(&r),
                            "` is not accessible here; consider adding `public import ",
                            module_name(&env, &mod_idx),
                            "`"
                        );
                        return throw(m, msg);
                    }
                } else if module_not_exported(&env, &mod_idx) {
                    let msg = crate::m!(
                        "Invalid public `meta` definition `",
                        of_const_name(&orig),
                        "`, `",
                        of_const_name(&r),
                        "` is not accessible here; consider adding `public meta import ",
                        module_name(&env, &mod_idx),
                        "`"
                    );
                    return throw(m, msg);
                }
            }
        }
        let opts = m.inner().options().clone();
        let relaxed_check = crate::core::rt::options::get_bool(
            &opts,
            &name(&["compiler", "relaxedMetaCheck"]),
            false,
        ) && !crate::env::environment::is_imported_const(&env, &r);
        let ir_phases =
            crate::compiler_ir::compiler::meta_attr::get_ir_phases(env.clone(), r.clone());
        if !relaxed_check && ir_phases == lean_types::lean::setup::IRPhases::Runtime && is_meta {
            if let Some(mod_idx) = crate::env::environment::get_module_idx_for_q(&env, &r)
                .get()
                .cloned()
            {
                let msg = crate::m!(
                    "Invalid `meta` definition `",
                    of_const_name(&orig),
                    "`, `",
                    of_const_name(&r),
                    "` is not accessible here; consider adding `public meta import ",
                    module_name(&env, &mod_idx),
                    "`"
                );
                return throw(m, msg);
            }
            let msg = crate::m!(
                "Invalid `meta` definition `",
                of_const_name(&orig),
                "`, `",
                of_const_name(&r),
                "` not marked `meta`"
            );
            return throw(m, msg);
        }
        if !relaxed_check && ir_phases == lean_types::lean::setup::IRPhases::Comptime && !is_meta {
            if let Some(mod_idx) = crate::env::environment::get_module_idx_for_q(&env, &r)
                .get()
                .cloned()
            {
                if !crate::compiler_ir::compiler::meta_attr::is_marked_meta(env.clone(), r.clone())
                {
                    let msg = crate::m!(
                        "Invalid definition `",
                        of_const_name(&orig),
                        "`, may not access declaration `",
                        of_const_name(&r),
                        "` imported as `meta`; consider adding `import ",
                        module_name(&env, &mod_idx),
                        "`"
                    );
                    return throw(m, msg);
                }
            }
            let msg = crate::m!(
                "Invalid definition `",
                of_const_name(&orig),
                "`, may not access declaration `",
                of_const_name(&r),
                "` marked as `meta`"
            );
            return throw(m, msg);
        }
        if ir_phases == lean_types::lean::setup::IRPhases::All
            || (is_public && crate::core::private_name::is_private_name(&r))
        {
            let found = crate::compiler::lcnf::phase_ext::get_local_decl_q(m, &r)?;
            if let Some(sigma) = found.get().cloned() {
                // `refDecl.castPurity! pu`.
                let ref_decl = cast_purity(&sigma, pu);
                check_meta_go(m, pu, orig_decl, is_meta, is_public, &ref_decl, visited)?;
            }
        }
    }
    Ok(())
}

/// `refDecl.castPurity! pu` for a `(pu : Purity) × Decl pu`.
fn cast_purity(
    sigma: &lean_types::init::core::Sigma<lean_types::Boxed<Purity>, lean_obj::Obj>,
    pu: Purity,
) -> Decl {
    let d = <Decl as lean_obj::Value>::cast_ref(sigma.snd()).clone();
    crate::compiler::lcnf::basic_ports::entries::decl_cast_purity_x21(
        lean_types::lean::compiler::lcnf::basic::Purity::from_repr(sigma.fst().get() as u8),
        &d,
        pu,
    )
}

/// `inferVisibility phase`'s `run decls`.
pub fn infer_visibility_run(
    m: &mut CompilerM<'_>,
    phase: u8,
    decls: LArray<Decl>,
) -> Res<LArray<Decl>> {
    let pu = if phase == 2 {
        Purity::Impure
    } else {
        Purity::Pure
    };
    if crate::env::environment::header(&m.inner().env().clone()).is_module() {
        for decl in decls.iter() {
            let env = crate::env::environment::set_exporting(m.inner().env().clone(), true);
            if crate::env::environment::contains(env, decl.to_signature().name().clone(), true) {
                let cls = name(&["Compiler", "inferVisibility"]);
                let dn = decl.to_signature().name().clone();
                crate::core::rt::trace::trace(&mut CompilerTrace(m), &cls, || {
                    crate::m!(
                        "Marking ",
                        dn.clone(),
                        " as opaque because it is a public def"
                    )
                })?;
                mark_decl_public_rec(m, pu, phase, decl)?;
            }
        }
    }
    Ok(decls)
}

/// Port entries of `Lean.Compiler.LCNF.Visibility`.
pub mod entries {
    use super::*;

    /// `markDeclPublicRec`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.markDeclPublicRec", boxed, repr(x0 = u8, x1 = u8))]
    pub fn mark_decl_public_rec(
        m: &mut CompilerM<'_>,
        pu: Purity,
        phase: lean_types::lean::compiler::lcnf::compiler_m::Phase,
        decl: Decl,
    ) -> Res<()> {
        super::mark_decl_public_rec(m, pu, phase as u8, &decl)
    }
    /// `checkMeta`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.checkMeta", boxed, repr(x0 = u8))]
    pub fn check_meta(m: &mut CompilerM<'_>, pu: Purity, orig_decl: Decl) -> Res<()> {
        super::check_meta(m, pu, &orig_decl)
    }
    /// `inferVisibility`'s pass function.
    pub fn infer_visibility_lam_0(
        m: &mut CompilerM<'_>,
        phase: u8,
        decls: LArray<Decl>,
    ) -> Res<LArray<Decl>> {
        super::infer_visibility_run(m, phase, decls)
    }
}

lean_obj::import! {
    pap fn infer_visibility_run_pap(phase: lean_obj::Obj) -> lean_obj::closure::Closure =
        "l_Lean_Compiler_LCNF_inferVisibility___lam__0___boxed" / 7;
}

/// `inferVisibility phase : Pass` (src/Lean/Compiler/LCNF/Visibility.lean): its `run` a native
/// closure of the ported pass function (the pass manager keeps it).
#[lean_obj::lean_export("Lean.Compiler.LCNF.inferVisibility", boxed, repr(x0 = u8))]
pub fn infer_visibility(
    phase: lean_types::lean::compiler::lcnf::compiler_m::Phase,
) -> lean_types::lean::compiler::lcnf::pass_manager::Pass {
    use lean_obj::Value as _;
    use lean_types::lean::compiler::lcnf::pass_manager::{Pass, PassApi as _};
    Pass::mk(
        Nat::small(0),
        phase,
        phase,
        false,
        name(&["inferVisibility"]),
        infer_visibility_run_pap(lean_obj::Obj::boxed(phase as usize)).into_obj(),
    )
}

/// `inferVisibility._lam_0`, the pass function the closure runs (untyped, as the closure passes it).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.inferVisibility._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn infer_visibility_lam_entry(
    m: &mut CompilerM<'_>,
    phase: u8,
    decls: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_obj::Value as _;
    infer_visibility_run(m, phase, LArray::from_obj(decls)).map(|d| d.into_obj())
}

/// `checkTemplateVisibility`'s `run decls` (src/Lean/Compiler/LCNF/Visibility.lean:131): in a
/// `module` file, every public template-like declaration checked (`go decl decl |>.run' {}`).
pub fn check_template_visibility_run(
    m: &mut CompilerM<'_>,
    decls: LArray<Decl>,
) -> Res<LArray<Decl>> {
    if crate::env::environment::header(&m.inner().env().clone()).is_module() {
        for decl in decls.iter() {
            let dn = decl.to_signature().name().clone();
            if !crate::core::private_name::is_private_name(&dn)
                && crate::compiler::lcnf::basic_ports::entries::decl_is_template_like(
                    m.inner_mut(),
                    lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                    decl.clone(),
                )?
            {
                let mut visited: Vec<Name> = Vec::new();
                check_template_visibility_go(m, decl, decl, &mut visited)?;
            }
        }
    }
    Ok(decls)
}

/// `checkTemplateVisibility.go origDecl decl` (the `NameSet` state `visited`): each constant the
/// code uses, once: a local private template-like declaration checked transitively; one from a
/// module not imported publicly an error (unless `compiler.inLeanIR`); any other recorded as an
/// extra module use from the exporting view.
fn check_template_visibility_go(
    m: &mut CompilerM<'_>,
    orig_decl: &Decl,
    decl: &Decl,
    visited: &mut Vec<Name>,
) -> Res<()> {
    let Some(code) = decl_code(decl) else {
        return Ok(());
    };
    let orig = orig_decl.to_signature().name().clone();
    for r in collect_used_decls(&code) {
        if visited.contains(&r) {
            continue;
        }
        visited.push(r.clone());
        let local = crate::compiler::lcnf::phase_ext::get_local_decl_at(
            m,
            &r,
            lean_types::lean::compiler::lcnf::compiler_m::Phase::Base,
        )?;
        if let Some(local_decl) = local.get().cloned() {
            if crate::core::private_name::is_private_name(local_decl.to_signature().name())
                && crate::compiler::lcnf::basic_ports::entries::decl_is_template_like(
                    m.inner_mut(),
                    lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                    local_decl.clone(),
                )?
            {
                check_template_visibility_go(m, orig_decl, &local_decl, visited)?;
            }
            continue;
        }
        let env = m.inner().env().clone();
        let Some(mod_idx) = crate::env::environment::get_module_idx_for_q(&env, &r)
            .get()
            .cloned()
        else {
            continue;
        };
        if module_not_exported(&env, &mod_idx) {
            let opts = m.inner().options().clone();
            if !crate::core::rt::options::get_bool(&opts, &name(&["compiler", "inLeanIR"]), false) {
                let msg = crate::m!(
                    "Cannot compile inline/specializing declaration `",
                    of_const_name(&orig),
                    "` as it uses `",
                    of_const_name(&r),
                    "` of module `",
                    module_name(&env, &mod_idx),
                    "` which must be imported publicly. This limitation may be lifted in the future."
                );
                return throw(m, msg);
            }
        } else {
            // `withExporting <| recordExtraModUseFromDecl (isMeta := getIRPhases env ref == .comptime) ref`
            let is_meta =
                (crate::compiler_ir::compiler::meta_attr::get_ir_phases(env.clone(), r.clone())
                    as u8)
                    == 1;
            with_exporting_core(m.inner_mut(), true, |core| {
                crate::env::extra_mod_uses::record_extra_mod_use_from_decl(core, &r, is_meta)
            })?;
        }
    }
    Ok(())
}

/// `withExporting (isExporting := e) x` at `CoreM` (src/Lean/Environment.lean).
fn with_exporting_core<T>(
    m: &mut lean_types::monad::CoreM<'_>,
    is_exporting: bool,
    x: impl FnOnce(&mut lean_types::monad::CoreM<'_>) -> Res<T>,
) -> Res<T> {
    use lean_types::lean::environment::{EnvironmentHeaderApi as _, LeanEnvironmentApi as _};
    let (is_module, old) = {
        let env = m.env();
        (
            crate::env::environment::header(&env).is_module(),
            env.is_exporting(),
        )
    };
    if !is_module || old == is_exporting {
        return x(m);
    }
    m.modify_env(|env| crate::env::environment::set_exporting(env, is_exporting));
    let r = x(m);
    m.modify_env(|env| crate::env::environment::set_exporting(env, old));
    r
}

/// `checkTemplateVisibility._lam_0`, the pass function its constant's closure runs (untyped).
#[lean_obj::lean_export(
    "Lean.Compiler.LCNF.checkTemplateVisibility._lam_0",
    via = "Lean.Compiler.LCNF.CompilerM",
    boxed
)]
pub fn check_template_visibility_lam_entry(
    m: &mut CompilerM<'_>,
    decls: lean_obj::Obj,
) -> Res<lean_obj::Obj> {
    use lean_obj::Value as _;
    check_template_visibility_run(m, LArray::from_obj(decls)).map(|d| d.into_obj())
}

/// `collectUsedDecls code s` (Lean/Compiler/LCNF/Visibility.lean), as compiled code calls it:
/// `s` with each constant `code` references inserted, in Lean's traversal order (a `let`'s
/// value before its continuation, a join point's or local function's continuation before its
/// body, the alternatives in order).
#[lean_obj::lean_export("_private.Lean.Compiler.LCNF.Visibility.0.Lean.Compiler.LCNF.collectUsedDecls", boxed, repr(x0 = u8))]
pub fn collect_used_decls_export(
    _pu: Purity,
    code: Code,
    s: lean_types::lean_std::data::tree_set::basic::TreeSet<Name>,
) -> lean_types::lean_std::data::tree_set::basic::TreeSet<Name> {
    type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;
    fn go(code: &Code, s: NameSet) -> NameSet {
        match code.view() {
            CodeView::Let { decl, k } => {
                let s = match decl.value().view() {
                    LetValueView::Const { decl_name, .. }
                    | LetValueView::Fap {
                        r#fn: decl_name, ..
                    }
                    | LetValueView::Pap {
                        r#fn: decl_name, ..
                    } => crate::data::data::name_map::basic::name_set_insert(s, decl_name.clone()),
                    _ => s,
                };
                go(k, s)
            }
            CodeView::Jp { decl, k } | CodeView::Fun { decl, k, .. } => go(decl.value(), go(k, s)),
            CodeView::Cases { cases } => cases.alts().iter().fold(s, |s, alt| go(alt_code(alt), s)),
            _ => s,
        }
    }
    go(&code, s)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        pap fn p_l_lean_compiler_lcnf_checktemplatevisibility_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Compiler_LCNF_checkTemplateVisibility___lam__0___boxed" / 6;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Compiler.LCNF.checkTemplateVisibility", module = "Lean.Compiler.LCNF.Visibility")] pub c_l_lean_compiler_lcnf_checktemplatevisibility "Lean.Compiler.LCNF.checkTemplateVisibility" = {
        let v5_x_1 = obj(p_l_lean_compiler_lcnf_checktemplatevisibility_lam_0_boxed_0());
        let v4_x_1 = s("checkTemplateVisibility");
        let v5_x_2 = f_l_lean_name_mkstr1(v4_x_1.clone());
        let v5_x_3 = 0u8;
        let v5_x_4 = 0u8;
        let v5_x_5 = nat(0);
        ctor(0, [v5_x_5.clone(), v5_x_2.clone(), v5_x_1.clone()], 3).u8(0, v5_x_4).u8(1, v5_x_4).u8(2, v5_x_3).finish()
    } }
}
