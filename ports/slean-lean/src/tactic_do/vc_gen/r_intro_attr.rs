//! `Lean.Elab.Tactic.VCGen.RIntroAttr` (`Lean/Elab/Tactic/VCGen/RIntroAttr.lean`): the
//! `@[vcgen_rintro]` rules, by which `vcgen` destructures a binder while it introduces the binders
//! of the target, like an `rintro` pattern fixed per binder type.
//!
//! A rule is a theorem whose conclusion is a `∀` telescope ending in an application of a parameter
//! `G`: its premises are the binders up to the last one that mentions `G`, and its conclusion is the
//! rest. The rules are keyed in a discrimination tree by their conclusion.

use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::imports::MetaResult;
use crate::tactic::meta::tactic::util::throw_error;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::elab::tactic::vc_gen::r_intro_attr::{RIntroEntry, RIntroEntryApi};
use lean_types::lean::expr::ExprView;
use lean_types::lean::meta::discr_tree::types::DiscrTree;
use lean_types::monad::MetaM;
use lean_types::prelude::*;

crate::tactic_do_name! {
    PROD_FORALL_INTRO = "Prod.forall_intro",
}

/// `eval_prio default`.
const PRIO_DEFAULT: usize = 1000;

/// `builtinRIntros`: the rules `vcgen` uses without registration.
pub fn builtin_rintros() -> Vec<Name> {
    vec![PROD_FORALL_INTRO.get().clone()]
}

/// `BEq RIntroEntry`: `e₁.declName == e₂.declName`.
fn rintro_entry_beq(a: &Obj, b: &Obj) -> bool {
    RIntroEntry::cast_ref(a).decl_name() == RIntroEntry::cast_ref(b).decl_name()
}

/// `d.insertKeyValue e.keys e`.
fn insert_entry(d: DiscrTree<RIntroEntry>, e: RIntroEntry) -> DiscrTree<RIntroEntry> {
    let keys = e.keys().clone();
    lean_obj::retype(crate::meta::discr_tree::basic::insert_key_value_with(
        &rintro_entry_beq,
        lean_obj::retype(d),
        &keys,
        e.into_obj(),
    ))
}

/// `mkRIntroEntry declName prio`: the entry of the rule `declName`, after checking that its
/// conclusion is a `∀` telescope ending in an application of a parameter.
pub fn mk_rintro_entry(m: &mut MetaM<'_>, decl_name: &Name, prio: Nat) -> MetaResult<RIntroEntry> {
    let info = crate::core::rt::monad_env::get_const_info(m, decl_name.clone())?;
    let ty = crate::data::vocab::declaration::ci_type(&info);
    let decl = decl_name.clone();
    let (num_binders, num_premises) = m.forall_telescope(ty, false, |m, xs, body| {
        let g = match crate::tactic_do::util::get_app_fn(&body).view() {
            ExprView::Fvar { fvar_id } => fvar_id.clone(),
            _ => {
                return throw_error(
                    m,
                    m!(
                        "`@[vcgen_rintro]`: the conclusion of `",
                        decl.clone(),
                        "` does not end in an application of a parameter"
                    ),
                );
            }
        };
        let mut num_premises = 0;
        for (i, x) in xs.iter().enumerate() {
            let is_g = matches!(x.view(), ExprView::Fvar { fvar_id } if *fvar_id == g);
            if is_g || {
                let t = m.infer_type(x.clone())?;
                crate::data::vocab::expr2::contains_fvar(&t, &g)
            } {
                num_premises = i + 1;
            }
        }
        Ok((xs.len(), num_premises))
    })?;
    if num_premises == num_binders {
        return throw_error(
            m,
            m!(
                "`@[vcgen_rintro]`: the conclusion of `",
                decl_name.clone(),
                "` is not a `∀`"
            ),
        );
    }
    let rule =
        super::rule_construction::mk_backward_rule_from_decl_num(m, decl_name, Some(num_premises))?;
    use lean_types::lean::meta::sym::apply::BackwardRuleApi as _;
    let keys = crate::sym::simp::discr_tree::mk_discr_tree_keys(rule.pattern().clone());
    Ok(RIntroEntry::mk(
        decl_name.clone(),
        Nat::small(num_premises),
        keys,
        prio,
    ))
}

/// `getRIntros`: the rules registered with `@[vcgen_rintro]`, and the rules of `builtinRIntros`
/// that exist in the environment (their entries computed once).
pub fn get_rintros(m: &mut MetaM<'_>) -> MetaResult<DiscrTree<RIntroEntry>> {
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
    use lean_types::lean_std::data::hash_map::basic::HashMap;
    use slean_rt::containers::hash_map::HashMapExt as _;
    let ext: ScopedEnvExtension<Obj, Obj, DiscrTree<RIntroEntry>> = Value::from_obj(
        crate::lean_globals::lean::elab::tactic::vc_gen::r_intro_attr::RINTRO_EXT
            .get()
            .clone(),
    );
    let async_mode = ext.ext().to_env_extension().async_mode().clone();
    let env = m.env();
    let inst =
        lean_types::init::prelude::Inhabited::mk(lean_obj::retype::<_, DiscrTree<RIntroEntry>>(
            crate::meta::discr_tree::basic::empty(),
        ));
    let mut d =
        crate::env::typed::scoped_ext_get_state(&inst, &ext, env.clone(), &async_mode, false);
    let entries_ref: lean_obj::monad::LeanRef<HashMap<Name, RIntroEntry>> =
        lean_obj::monad::LeanRef::new(
            crate::lean_globals::lean::elab::tactic::vc_gen::r_intro_attr::BUILTIN_RINTRO_ENTRIES
                .get()
                .clone(),
        )
        .expect("builtinRIntroEntries: an IO.Ref");
    for decl_name in builtin_rintros() {
        if !crate::env::environment::contains(env.clone(), decl_name.clone(), false) {
            continue;
        }
        let cached = entries_ref.get().get(&decl_name).cloned();
        let e = match cached {
            Some(e) => e,
            None => {
                let e = mk_rintro_entry(m, &decl_name, Nat::small(PRIO_DEFAULT))?;
                let (k, e2) = (decl_name.clone(), e.clone());
                entries_ref.modify(|c| c.insert(k, e2));
                e
            }
        };
        d = insert_entry(d, e);
    }
    Ok(d)
}

// ## The extension, the cache and the attribute (`builtin_initialize`)

/// `builtin_initialize rintroExt : SimpleScopedEnvExtension RIntroEntry (DiscrTree RIntroEntry) ←
/// registerSimpleScopedEnvExtension { initial := .empty, addEntry := fun d e => d.insertKeyValue
/// e.keys e }`: its `initFn`, every callback the pap of an exported lambda the compiled closed terms
/// build (spec 002 FR26).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.VCGen.RIntroAttr.0.Lean.Elab.Tactic.VCGen.initFn._@.Lean.Elab.Tactic.VCGen.RIntroAttr.3122143537._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_rintro_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
    let initial: Obj = crate::meta::discr_tree::basic::empty().into_obj();
    let descr = crate::env::scoped_env_extension::simple_scoped_env_ext_descr_mk::<Obj, Obj>(
        crate::core::rt::names::name(&["Lean", "Elab", "Tactic", "VCGen", "rintroExt"]),
        rintro_ext_add_entry().into_obj(),
        initial,
        rintro_ext_finalize_import().into_obj(),
        rintro_ext_export_entry().into_obj(),
        false,
        false,
        lean_types::Option::none(),
    );
    crate::env::scoped_env_extension::register_simple_scoped_env_extension(
        lean_obj::Shared::new(descr).into_inner(),
    )
}

/// `rintroExt`'s `finalizeImport := id` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.VCGen.RIntroAttr.0.Lean.Elab.Tactic.VCGen.initFn._lam_0._@.Lean.Elab.Tactic.VCGen.RIntroAttr.3122143537._hygCtx._hyg.2",
    boxed
)]
pub fn rintro_ext_lam_0(s: &Obj) -> Obj {
    s.clone()
}

/// `rintroExt`'s `addEntry := fun d e => d.insertKeyValue e.keys e` (`initFn._lam_1`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.VCGen.RIntroAttr.0.Lean.Elab.Tactic.VCGen.initFn._lam_1._@.Lean.Elab.Tactic.VCGen.RIntroAttr.3122143537._hygCtx._hyg.2"
)]
pub fn rintro_ext_lam_1(d: Obj, e: Obj) -> Obj {
    insert_entry(Value::from_obj(d), Value::from_obj(e)).into_obj()
}

/// `rintroExt`'s `exportEntry?`, the default (`initFn._lam_2`): the entry at every `.olean` level.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.VCGen.RIntroAttr.0.Lean.Elab.Tactic.VCGen.initFn._lam_2._@.Lean.Elab.Tactic.VCGen.RIntroAttr.3122143537._hygCtx._hyg.2",
    boxed
)]
pub fn rintro_ext_lam_2(_env: &Obj, e: Obj) -> Obj {
    use lean_types::lean::environment::{OLeanEntries, OLeanEntriesApi as _};
    let s = lean_types::Option::<Obj>::some(e);
    OLeanEntries::<lean_types::Option<Obj>>::mk(s.clone(), s.clone(), s).into_obj()
}

/// `rintroExt`'s `ofOLeanEntry := fun _ a => return a` (`initFn._lam_3`, at `ImportM`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.VCGen.RIntroAttr.0.Lean.Elab.Tactic.VCGen.initFn._lam_3._@.Lean.Elab.Tactic.VCGen.RIntroAttr.3122143537._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn rintro_ext_lam_3(_s: &Obj, a: Obj, _ctx: &Obj) -> Obj {
    lean_obj::closure::est_out(Ok(a))
}

/// `rintroExt`'s `mkInitial := return initial` (`initFn._lam_4`, `initial` closed over).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.VCGen.RIntroAttr.0.Lean.Elab.Tactic.VCGen.initFn._lam_4._@.Lean.Elab.Tactic.VCGen.RIntroAttr.3122143537._hygCtx._hyg.2",
    world,
    boxed
)]
pub fn rintro_ext_lam_4(initial: Obj) -> Obj {
    lean_obj::closure::est_out(Ok(initial))
}

/// `builtin_initialize builtinRIntroEntries : IO.Ref (Std.HashMap Name RIntroEntry) ← IO.mkRef {}`:
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.VCGen.RIntroAttr.0.Lean.Elab.Tactic.VCGen.initFn._@.Lean.Elab.Tactic.VCGen.RIntroAttr.985965299._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_builtin_rintro_entries() -> Result<Obj, lean_types::init::system::io_error::Error> {
    use slean_rt::containers::hash_map::HashMapExt as _;
    let empty = lean_types::lean_std::data::hash_map::basic::HashMap::<Name, RIntroEntry>::empty();
    Ok(lean_obj::monad::LeanRef::alloc(empty).as_obj().clone())
}

/// `builtin_initialize registerBuiltinAttribute { ref := decl_name%, name := `vcgen_rintro,
/// descr := "…", add := fun declName stx kind => do … }`: its `initFn` (`erase` the default over the
/// attribute's name).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.VCGen.RIntroAttr.0.Lean.Elab.Tactic.VCGen.initFn._@.Lean.Elab.Tactic.VCGen.RIntroAttr.421303122._hygCtx._hyg.2",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_rintro_attr() -> Result<Obj, lean_types::init::system::io_error::Error> {
    let s = |n: Name| lean_obj::Shared::new(n).into_inner();
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "Elab", "Tactic", "VCGen", "RIntroAttr"],
        &["Lean", "Elab", "Tactic", "VCGen", "initFn"],
        421303122,
        2,
    );
    let attr = s(crate::core::rt::names::name(&["vcgen_rintro"]));
    crate::meta::startup::register_builtin_attribute(
        s(r),
        attr.clone(),
        "register a rule by which `vcgen` destructures a binder while introducing binders",
        lean_types::lean::attributes::AttributeApplicationTime::AfterTypeChecking,
        // The closure's two captured values are the closed terms the compiled code passes; the
        // port does not read them.
        rintro_attr_add(Obj::boxed(0), Obj::boxed(0)),
        rintro_attr_erase(attr.into_obj()),
    )
}

/// `vcgen_rintro`'s `add := fun declName stx kind => do let prio ← getAttrParamOptPrio stx[1];
/// let e ← (mkRIntroEntry declName prio).run'; rintroExt.add e kind` (`initFn._lam_0`).
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.VCGen.RIntroAttr.0.Lean.Elab.Tactic.VCGen.initFn._lam_0._@.Lean.Elab.Tactic.VCGen.RIntroAttr.421303122._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn rintro_attr_lam_0(
    c: &mut lean_types::monad::CoreM<'_>,
    _c1: Obj,
    _c2: Obj,
    decl_name: Obj,
    stx: &Obj,
    kind: u8,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    let decl_name = Name::from_obj(decl_name);
    let stx = lean_types::init::prelude::Syntax::cast_ref(stx);
    let prio = crate::env::attributes::get_attr_param_opt_prio(
        c,
        slean_init::core_data::init::prelude::syntax_get_arg(stx, &Nat::small(1)),
    )?;
    let e = crate::meta::startup::run_meta(c, |m| mk_rintro_entry(m, &decl_name, prio))?;
    // `rintroExt.add e kind`: `modifyEnv (·.addCore …)` at the current namespace.
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let ns = c.ctx().to_cold().curr_namespace().clone();
    let ext = crate::lean_globals::lean::elab::tactic::vc_gen::r_intro_attr::RINTRO_EXT
        .get()
        .clone();
    crate::core::rt::core_m::CoreOps::modify_env(c, |env| {
        crate::env::scoped_env_extension::add_core(
            env,
            lean_obj::retype(ext),
            e.into_obj(),
            lean_types::lean::attributes::AttributeKind::from_repr(kind),
            ns,
        )
    });
    Ok(Obj::boxed(0))
}

/// `vcgen_rintro`'s default `erase` (`initFn._lam_1`): the attribute cannot be erased.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.VCGen.RIntroAttr.0.Lean.Elab.Tactic.VCGen.initFn._lam_1._@.Lean.Elab.Tactic.VCGen.RIntroAttr.421303122._hygCtx._hyg.2",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn rintro_attr_lam_1(
    c: &mut lean_types::monad::CoreM<'_>,
    attr: Obj,
    _decl: &Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    crate::meta::startup::attr_cannot_be_erased(c, &attr)
}

lean_obj::import! {
    pap fn rintro_ext_finalize_import() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_VCGen_RIntroAttr_0__Lean_Elab_Tactic_VCGen_initFn___lam__0_00___x40_Lean_Elab_Tactic_VCGen_RIntroAttr_3122143537____hygCtx___hyg_2____boxed" / 1;
    pap fn rintro_ext_add_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_VCGen_RIntroAttr_0__Lean_Elab_Tactic_VCGen_initFn___lam__1_00___x40_Lean_Elab_Tactic_VCGen_RIntroAttr_3122143537____hygCtx___hyg_2_" / 2;
    pap fn rintro_ext_export_entry() -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_VCGen_RIntroAttr_0__Lean_Elab_Tactic_VCGen_initFn___lam__2_00___x40_Lean_Elab_Tactic_VCGen_RIntroAttr_3122143537____hygCtx___hyg_2____boxed" / 2;
    pap fn rintro_attr_add(c1: Obj, c2: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_VCGen_RIntroAttr_0__Lean_Elab_Tactic_VCGen_initFn___lam__0_00___x40_Lean_Elab_Tactic_VCGen_RIntroAttr_421303122____hygCtx___hyg_2____boxed" / 8;
    pap fn rintro_attr_erase(attr: Obj) -> lean_obj::closure::Closure = "l___private_Lean_Elab_Tactic_VCGen_RIntroAttr_0__Lean_Elab_Tactic_VCGen_initFn___lam__1_00___x40_Lean_Elab_Tactic_VCGen_RIntroAttr_421303122____hygCtx___hyg_2____boxed" / 5;
}

// ## The declarations' compiled entries

/// `instBEqRIntroEntry`'s function (`_lam_0`).
#[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.instBEqRIntroEntry._lam_0", boxed)]
pub fn inst_beq_rintro_entry_lam_0(a: &RIntroEntry, b: &RIntroEntry) -> bool {
    a.decl_name() == b.decl_name()
}

lean_obj::import! {
    pap fn inst_beq_rintro_entry_pap() -> lean_obj::closure::Closure = "l_Lean_Elab_Tactic_VCGen_instBEqRIntroEntry___lam__0___boxed" / 2;
}

/// `instBEqRIntroEntry`: `⟨fun e₁ e₂ => e₁.declName == e₂.declName⟩`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.instBEqRIntroEntry",
    module = "Lean.Elab.Tactic.VCGen.RIntroAttr"
)]
pub fn inst_beq_rintro_entry() -> Obj {
    inst_beq_rintro_entry_pap().into_obj()
}

/// `instInhabitedRIntroEntry.default`: the anonymous rule without keys.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.instInhabitedRIntroEntry.default",
    module = "Lean.Elab.Tactic.VCGen.RIntroAttr"
)]
pub fn inst_inhabited_rintro_entry_default() -> RIntroEntry {
    RIntroEntry::mk(
        Name::anonymous(),
        Nat::small(0),
        LArray::new(),
        Nat::small(0),
    )
}

/// `instInhabitedRIntroEntry`: `⟨default⟩`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.instInhabitedRIntroEntry",
    module = "Lean.Elab.Tactic.VCGen.RIntroAttr"
)]
pub fn inst_inhabited_rintro_entry() -> RIntroEntry {
    inst_inhabited_rintro_entry_default()
}

/// `builtinRIntros`.
#[lean_obj::lean_export(
    "Lean.Elab.Tactic.VCGen.builtinRIntros",
    module = "Lean.Elab.Tactic.VCGen.RIntroAttr"
)]
pub fn builtin_rintros_entry() -> LArray<Name> {
    LArray::from_vec(builtin_rintros())
}

/// `mkRIntroEntry declName prio`.
#[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.mkRIntroEntry", boxed)]
pub fn mk_rintro_entry_entry(
    m: &mut MetaM<'_>,
    decl_name: Name,
    prio: Nat,
) -> MetaResult<RIntroEntry> {
    mk_rintro_entry(m, &decl_name, prio)
}

/// `getRIntros`.
#[lean_obj::lean_export("Lean.Elab.Tactic.VCGen.getRIntros", boxed)]
pub fn get_rintros_entry(m: &mut MetaM<'_>) -> MetaResult<DiscrTree<RIntroEntry>> {
    get_rintros(m)
}

/// `builtin_initialize vcgenSimpExt : Meta.Sym.Simp.SymSimpExtension ←
/// Meta.Sym.Simp.registerSymSimpAttr `vcgen_simp "simp theorems used by vcgen"` (SimpAttr.lean):
/// its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.VCGen.SimpAttr.0.Lean.Elab.Tactic.VCGen.initFn._@.Lean.Elab.Tactic.VCGen.SimpAttr.727399933._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_vcgen_simp_ext() -> Result<Obj, lean_types::init::system::io_error::Error> {
    crate::sym::simp::attr::entry_register_sym_simp_attr(
        lean_obj::Shared::new(crate::core::rt::names::name(&["vcgen_simp"])).into_inner(),
        lean_obj::Shared::new(lean_obj::LString::new("simp theorems used by vcgen")).into_inner(),
        lean_obj::Shared::new(crate::core::rt::names::name(&[
            "Lean",
            "Elab",
            "Tactic",
            "VCGen",
            "vcgenSimpExt",
        ]))
        .into_inner(),
    )
}
