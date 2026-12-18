//! `Lean.Meta.Tactic.Cbv.CbvSimproc` (`Lean/Meta/Tactic/Cbv/CbvSimproc.lean`): `cbv`'s simplification
//! procedures (`cbv_simproc`): their phases, the declarations' keys, the builtin registries and
//! the scoped extension, and the dispatch through a discrimination tree.
//!
//! The hand-written instances (`ToExpr CbvSimprocPhase`, `BEq` and `ToFormat CbvSimprocEntry`) are
//! Rust constants (spec 002 FR16). Stay compiled: the derived instances (lean-derive), the
//! extensions and attributes registered by the module's initializers (with their closures),
//! `addBuiltinCbvSimproc` (its `declareBuiltin` registration, the builtin-registration macros'
//! work).

use crate::core::rt::core_m::{CoreOps, CoreResult};
use crate::m;
use crate::meta::basic::MetaOps;
use crate::sym::simp::simp_m::{Res, meta};
use lean_obj::monad::LeanRef;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use lean_types::lean::environment::WriteLogApi as _;
use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::discr_tree::types::{DiscrTree, Key};
use lean_types::lean::meta::sym::simp::simp_m::{Result as SResult, ResultView};
use lean_types::lean::meta::tactic::cbv::cbv_simproc::{
    BuiltinCbvSimprocs, BuiltinCbvSimprocsApi, CbvSimprocDecl, CbvSimprocDeclApi,
    CbvSimprocDeclExtState, CbvSimprocDeclExtStateApi, CbvSimprocEntry, CbvSimprocEntryApi,
    CbvSimprocOLeanEntry, CbvSimprocOLeanEntryApi, CbvSimprocPhase, CbvSimprocs, CbvSimprocsApi,
};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::{CoreM, SimpM};
use lean_types::prelude::*;
use slean_rt::containers::{HashMapExt, PersistentHashMapExt, PersistentHashSetExt};

crate::name! {
    SIMP_PRE = "Lean.Parser.Tactic.simpPre",
    CBV_SIMPROC_EVAL = "Lean.Parser.cbvSimprocEval",
    TRACE_SIMPROCS = "Meta.Tactic.cbv.simprocs",
    PREFIX_SYM_SIMP = "Lean.Meta.Sym.Simp",
    PREFIX_CBV = "Lean.Meta.Tactic.Cbv",
    N_SYM_SIMPROC = "Lean.Meta.Sym.Simp.Simproc",
    N_CBV_SIMPROC_ATTR = "cbvSimprocAttr",
}

type Keys = LArray<Key>;

/// `s.addCore keys declName phase proc`.
pub fn cbv_simprocs_add_core(
    s: CbvSimprocs,
    keys: Keys,
    decl_name: Name,
    phase: CbvSimprocPhase,
    proc: Obj,
) -> CbvSimprocs {
    let entry = CbvSimprocEntry::mk(
        CbvSimprocOLeanEntry::mk(decl_name.clone(), phase, keys.clone()),
        proc,
    );
    let names = PersistentHashSet::<Name>::from_obj(s.simproc_names().clone());
    let erased = PersistentHashSet::<Name>::from_obj(s.erased().clone());
    let s = s
        .with_simproc_names(names.insert(decl_name.clone()).into_obj())
        .with_erased(erased.erase(&decl_name).into_obj());
    let inst =
        crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::INST_B_EQ_CBV_SIMPROC_ENTRY
            .get()
            .clone();
    let insert = |d: &DiscrTree<CbvSimprocEntry>| {
        lean_obj::retype::<_, DiscrTree<CbvSimprocEntry>>(
            crate::meta::discr_tree::basic::exports::insert_key_value(
                lean_obj::retype(inst.clone()),
                lean_obj::retype(d.clone()),
                keys.clone(),
                lean_obj::Value::into_obj(entry.clone()),
            ),
        )
    };
    match phase {
        CbvSimprocPhase::Pre => {
            let d = insert(s.pre());
            s.with_pre(d)
        }
        CbvSimprocPhase::Eval => {
            let d = insert(s.eval());
            s.with_eval(d)
        }
        CbvSimprocPhase::Post => {
            let d = insert(s.post());
            s.with_post(d)
        }
    }
}

/// `s.erase declName`.
pub fn cbv_simprocs_erase(s: CbvSimprocs, decl_name: &Name) -> CbvSimprocs {
    let erased = PersistentHashSet::<Name>::from_obj(s.erased().clone());
    let names = PersistentHashSet::<Name>::from_obj(s.simproc_names().clone());
    s.with_erased(erased.insert(decl_name.clone()).into_obj())
        .with_simproc_names(names.erase(decl_name).into_obj())
}

fn builtin_decls_ref() -> LeanRef<BuiltinCbvSimprocs> {
    LeanRef::new(
        crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::BUILTIN_CBV_SIMPROC_DECLS_REF
            .get()
            .clone(),
    )
    .expect("an IO.Ref")
}

/// `registerBuiltinCbvSimproc declName keys proc`: only during initialization, once per name.
pub fn register_builtin_cbv_simproc(
    decl_name: &Name,
    keys: Keys,
    proc: Obj,
) -> Result<(), IoError> {
    if !lean_types::externs::init::system::io::initializing() {
        return crate::tactic_meta::helpers::io_user_error(
            "Invalid builtin cbv simproc declaration: It can only be registered during initialization",
        );
    }
    let r = builtin_decls_ref();
    if HashMap::<Name, Keys>::cast_ref(r.get().keys().as_obj()).contains(decl_name) {
        let user = crate::core::private_name::private_to_user_name(decl_name.clone());
        return crate::tactic_meta::helpers::io_user_error(&format!(
            "Invalid builtin cbv simproc declaration `{}`: It has already been declared",
            crate::tactic_meta::helpers::name_to_string(&user)
        ));
    }
    r.modify(|s| {
        let ks = s.keys().clone().insert(decl_name.clone(), keys);
        let procs = s.procs().clone().insert(decl_name.clone(), proc);
        BuiltinCbvSimprocs::mk(ks, procs)
    });
    Ok(())
}

/// `CbvSimprocDecl.lt d₁ d₂`: by `Name.quickLt` of the declarations' names.
pub fn cbv_simproc_decl_lt(d1: &CbvSimprocDecl, d2: &CbvSimprocDecl) -> bool {
    crate::data::data::name::quick_lt(d1.decl_name(), d2.decl_name())
}

/// `as.binSearch k lt` (Init/Data/Array/BinSearch.lean), over the whole array.
fn bin_search<'a, T>(xs: &'a [T], k: &T, lt: impl Fn(&T, &T) -> bool) -> Option<&'a T> {
    if xs.is_empty() {
        return None;
    }
    let (mut lo, mut hi) = (0usize, xs.len() - 1);
    loop {
        let mid = (lo + hi) / 2;
        let a = &xs[mid];
        if lt(a, k) {
            if mid < hi {
                lo = mid + 1;
            } else {
                return None;
            }
        } else if lt(k, a) {
            if mid == 0 || mid - 1 < lo {
                return None;
            }
            hi = mid - 1;
        } else {
            return Some(a);
        }
    }
}

fn decl_ext() -> lean_types::lean::environment::PersistentEnvExtension<
    CbvSimprocDecl,
    CbvSimprocDecl,
    CbvSimprocDeclExtState,
> {
    crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::CBV_SIMPROC_DECL_EXT
        .get()
        .clone()
}

fn decl_ext_state(env: lean_types::lean::environment::LeanEnvironment) -> CbvSimprocDeclExtState {
    let ext = decl_ext();
    let mode = ext.to_env_extension().async_mode().clone();
    crate::env::typed::persistent_ext_get_state(
        crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::INST_INHABITED_CBV_SIMPROC_DECL_EXT_STATE
            .get()
            .clone(),
        &ext,
        env,
        &mode,
        crate::tactic_meta::ext::anonymous(),
        false,
    )
}

/// `getCbvSimprocDeclKeys? declName`: the keys of a cbv simproc declared in an imported module, in
/// this one or as a builtin.
pub fn get_cbv_simproc_decl_keys_q(
    c: &mut CoreM<'_>,
    decl_name: &Name,
) -> CoreResult<Option<Keys>> {
    let env = c.env();
    let keys = match crate::env::environment::get_module_idx_for_q(&env, decl_name)
        .get()
        .cloned()
    {
        Some(mod_idx) => {
            let entries: LArray<CbvSimprocDecl> = lean_obj::retype(crate::env::environment::get_module_entries(
                lean_obj::retype(crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::INST_INHABITED_CBV_SIMPROC_DECL_EXT_STATE.get().clone()),
                lean_obj::retype_ref(&decl_ext()),
                &env,
                &mod_idx,
                lean_types::lean::environment::OLeanLevel::from_repr(0),
            ));
            let k = CbvSimprocDecl::mk(decl_name.clone(), LArray::new());
            let es: Vec<CbvSimprocDecl> = entries.iter().cloned().collect();
            bin_search(&es, &k, cbv_simproc_decl_lt).map(|d| d.keys().clone())
        }
        None => {
            let s = decl_ext_state(env.clone());
            PersistentHashMap::<Name, Keys>::cast_ref(s.new_entries())
                .find(decl_name)
                .cloned()
        }
    };
    if let Some(keys) = keys {
        return Ok(Some(keys));
    }
    let s = decl_ext_state(env);
    Ok(s.builtin().get(decl_name).cloned())
}

/// `isCbvSimproc declName`.
pub fn is_cbv_simproc(c: &mut CoreM<'_>, decl_name: &Name) -> CoreResult<bool> {
    Ok(get_cbv_simproc_decl_keys_q(c, decl_name)?.is_some())
}

/// `isBuiltinCbvSimproc declName`.
pub fn is_builtin_cbv_simproc(c: &mut CoreM<'_>, decl_name: &Name) -> CoreResult<bool> {
    Ok(decl_ext_state(c.env()).builtin().contains(decl_name))
}

/// `registerCbvSimproc declName keys`: a cbv simproc declared in this module.
pub fn register_cbv_simproc(c: &mut CoreM<'_>, decl_name: &Name, keys: Keys) -> CoreResult<()> {
    let env = c.env();
    if crate::env::environment::get_module_idx_for_q(&env, decl_name)
        .get()
        .is_some()
    {
        return crate::tactic_meta::helpers::throw_error_core(
            c,
            m!(
                "Invalid cbv simproc declaration `",
                crate::tactic::calls::of_const_name(decl_name),
                "`: It is declared in an imported module"
            ),
        );
    }
    if is_cbv_simproc(c, decl_name)? {
        return crate::tactic_meta::helpers::throw_error_core(
            c,
            m!(
                "Invalid cbv simproc declaration `",
                crate::tactic::calls::of_const_name(decl_name),
                "`: It has already been declared"
            ),
        );
    }
    let (n, ks) = (decl_name.clone(), keys);
    c.modify_env(|env| {
        let ext = decl_ext();
        let mode = ext.to_env_extension().async_mode().clone();
        let caps = vec![n.clone().into_obj(), ks.clone().into_obj()];
        let f = lean_obj::closure::Closure::from_fn_with(caps, 1, |caps, mut args| {
            let s = CbvSimprocDeclExtState::from_obj(args.pop().expect("one argument"));
            let entries = PersistentHashMap::<Name, Keys>::from_obj(s.new_entries().clone());
            let entries = entries.insert(
                Name::from_obj(caps[0].clone()),
                Keys::from_obj(caps[1].clone()),
            );
            s.with_new_entries(entries.into_obj()).into_obj()
        });
        crate::env::environment::persistent_modify_state(
            ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(ext)),
            env,
            f.into_obj(),
            &mode,
            crate::tactic_meta::ext::anonymous(),
            true,
            lean_types::lean::environment::WriteLog::missing(),
        )
    });
    Ok(())
}

fn simproc_ext() -> lean_types::lean::scoped_env_extension::ScopedEnvExtension<
    CbvSimprocOLeanEntry,
    CbvSimprocEntry,
    CbvSimprocs,
> {
    crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::CBV_SIMPROC_EXTENSION
        .get()
        .clone()
}

/// `eraseCbvSimprocAttr declName`.
pub fn erase_cbv_simproc_attr(c: &mut CoreM<'_>, decl_name: &Name) -> CoreResult<()> {
    let s = crate::tactic_meta::ext::scoped_get_state(
        crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::INST_INHABITED_CBV_SIMPROCS
            .get(),
        &simproc_ext(),
        c.env(),
    );
    if !PersistentHashSet::<Name>::cast_ref(s.simproc_names()).contains(decl_name) {
        return crate::tactic_meta::helpers::throw_error_core(
            c,
            m!(
                "`",
                crate::tactic::calls::of_const_name(decl_name),
                "` does not have a [cbv_simproc] attribute"
            ),
        );
    }
    let n = decl_name.clone().into_obj();
    c.modify_env(|env| {
        crate::tactic_meta::ext::scoped_modify_state(&simproc_ext(), env, vec![n], |caps, s| {
            cbv_simprocs_erase(s, Name::cast_ref(&caps[0]))
        })
    });
    Ok(())
}

/// `parseCbvSimprocPhase stx`: `↓` is `pre`, `cbv_eval` is `eval`, none or `↑` is `post`.
pub fn parse_cbv_simproc_phase(stx: &Syntax) -> CbvSimprocPhase {
    use crate::tactic::syntax as sx;
    if sx::is_none(stx) {
        return CbvSimprocPhase::Post;
    }
    let inner = sx::arg(stx, 0);
    let k = sx::kind(&inner);
    if crate::tactic::calls::name_beq(&k, SIMP_PRE.get()) {
        CbvSimprocPhase::Pre
    } else if crate::tactic::calls::name_beq(&k, CBV_SIMPROC_EVAL.get()) {
        CbvSimprocPhase::Eval
    } else {
        CbvSimprocPhase::Post
    }
}

fn builtin_simprocs_ref() -> LeanRef<CbvSimprocs> {
    LeanRef::new(
        crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::BUILTIN_CBV_SIMPROCS_REF
            .get()
            .clone(),
    )
    .expect("an IO.Ref")
}

/// `addCbvSimprocBuiltinAttrCore ref declName phase proc`.
pub fn add_cbv_simproc_builtin_attr_core(
    r: &LeanRef<CbvSimprocs>,
    decl_name: &Name,
    phase: CbvSimprocPhase,
    proc: Obj,
) -> Result<(), IoError> {
    let decls = builtin_decls_ref().get();
    let Some(keys) = decls.keys().get(decl_name).cloned() else {
        let user = crate::core::private_name::private_to_user_name(decl_name.clone());
        return crate::tactic_meta::helpers::io_user_error(&format!(
            "Invalid `[builtin_cbv_simproc]` attribute: `{}` is not a builtin cbv simproc",
            crate::tactic_meta::helpers::name_to_string(&user)
        ));
    };
    let n = decl_name.clone();
    r.modify(|s| cbv_simprocs_add_core(s, keys, n, phase, proc));
    Ok(())
}

/// `addCbvSimprocBuiltinAttr declName phase proc`.
pub fn add_cbv_simproc_builtin_attr(
    decl_name: &Name,
    phase: CbvSimprocPhase,
    proc: Obj,
) -> Result<(), IoError> {
    add_cbv_simproc_builtin_attr_core(&builtin_simprocs_ref(), decl_name, phase, proc)
}

/// `getCbvSimprocs`.
pub fn get_cbv_simprocs(c: &mut CoreM<'_>) -> CoreResult<CbvSimprocs> {
    Ok(crate::tactic_meta::ext::scoped_get_state(
        crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::INST_INHABITED_CBV_SIMPROCS
            .get(),
        &simproc_ext(),
        c.env(),
    ))
}

/// The trace node message of one simproc's run in `cbvSimprocDispatch`.
fn dispatch_trace_msg(
    name: &Name,
    e: &Expr,
    r: &Result<SResult, lean_types::lean::exception::Exception>,
) -> lean_types::lean::message::MessageData {
    use crate::core::rt::message::indent_expr;
    match r {
        Ok(res) => match res.view() {
            ResultView::Step { e_prime, .. } => m!(
                "simproc ",
                name,
                ":",
                indent_expr(e),
                "\n==>",
                indent_expr(e_prime)
            ),
            ResultView::Rfl { done: true, .. } => m!("simproc ", name, ": done", indent_expr(e)),
            _ => m!("simproc ", name, ": no change"),
        },
        Err(err) => m!(
            "simproc ",
            name,
            ": ",
            crate::tactic::calls::exception_to_message_data(err)
        ),
    }
}

/// `cbvSimprocDispatch tree erased e`: the first matching simproc (not erased) that rewrites `e` or
/// marks it done, each run in a `Meta.Tactic.cbv.simprocs` trace node.
pub fn cbv_simproc_dispatch(
    d: &mut SimpM<'_>,
    tree: &DiscrTree<CbvSimprocEntry>,
    erased: &PersistentHashSet<Name>,
    e: &Expr,
) -> Res<SResult> {
    let mctx = meta(d).mctx();
    let candidates = crate::sym::simp::discr_tree::get_match_with_extra(
        &mctx,
        DiscrTree::<Obj>::cast_ref(tree.as_obj()),
        e,
    );
    if candidates.is_empty() {
        return Ok(SResult::rfl(false, false));
    }
    for c in candidates.iter() {
        let entry = CbvSimprocEntry::cast_ref(c.fst());
        let num_extra = c.snd().to_small().unwrap_or(usize::MAX);
        let decl_name = entry.to_cbv_simproc_o_lean_entry().decl_name().clone();
        if erased.contains(&decl_name) {
            continue;
        }
        let simproc_name = crate::core::private_name::private_to_user_name(decl_name);
        let simproc_name = slean_init::core_data::init::meta::defs::name_replace_prefix(
            simproc_name,
            PREFIX_SYM_SIMP.get(),
            &crate::tactic_meta::ext::anonymous(),
        );
        let simproc_name = slean_init::core_data::init::meta::defs::name_replace_prefix(
            simproc_name,
            PREFIX_CBV.get(),
            &crate::tactic_meta::ext::anonymous(),
        );
        let proc = entry.proc().clone();
        let e2 = e.clone();
        let result = crate::core::rt::trace::with_trace_node(
            d,
            TRACE_SIMPROCS.get(),
            crate::core::rt::trace::default_trace_result,
            |_, r| Ok(dispatch_trace_msg(&simproc_name, &e2, r)),
            |d| {
                if num_extra == 0 {
                    crate::sym::simp::simp_m::call_simproc(d, &proc, e.clone())
                } else {
                    crate::sym::simp::app::simp_over_applied(d, e, num_extra, &mut |d, e| {
                        crate::sym::simp::simp_m::call_simproc(d, &proc, e.clone())
                    })
                }
            },
            false,
            "",
        )?;
        match result.view() {
            ResultView::Step { .. } | ResultView::Rfl { done: true, .. } => return Ok(result),
            _ => {}
        }
    }
    Ok(SResult::rfl(false, false))
}

/// Entries for the generated exports (`ports.txt`): Lean's ABI shapes over the functions above.
/// `getCbvSimprocFromDeclImpl declName`: the simproc a declaration of type `Sym.Simp.Simproc`
/// evaluates to (`Environment.evalConst`, meta-checked), or the `IO.userError` naming why not.
fn get_cbv_simproc_from_decl(
    decl_name: &Name,
    ctx: &lean_types::lean::environment::Context,
) -> Result<Obj, IoError> {
    use lean_types::lean::environment::ContextApi as _;
    use lean_types::lean::expr::ExprView;
    let (env, opts) = (ctx.env(), ctx.opts());
    let Some(info) = crate::env::environment::find_q(env.clone(), decl_name.clone(), false)
        .get()
        .cloned()
    else {
        return crate::tactic_meta::helpers::io_user_error(&format!(
            "Unknown constant `{}`",
            crate::tactic_meta::helpers::name_to_string(decl_name)
        ));
    };
    let ty = crate::data::vocab::declaration::ci_type(&info);
    if let ExprView::Const { decl_name: n, .. } = ty.view()
        && slean_rt::containers::name::quick_cmp(n, N_SYM_SIMPROC.get())
            == std::cmp::Ordering::Equal
    {
        // `IO.ofExcept`: an evaluation error becomes `IO.userError`.
        return match crate::env::environment::eval_const(env, opts, decl_name, true).view() {
            lean_types::init::prelude::ExceptView::Ok { a0 } => Ok(a0.clone()),
            lean_types::init::prelude::ExceptView::Error { a0 } => {
                crate::tactic_meta::helpers::io_user_error(a0.as_str())
            }
            _ => unreachable!("Except: two constructors"),
        };
    }
    crate::tactic_meta::helpers::io_user_error(&format!(
        "Cbv simproc `{}` has an unexpected type: Expected `Simproc`, but found `{}`",
        crate::tactic_meta::helpers::name_to_string(
            &crate::core::private_name::private_to_user_name(decl_name.clone())
        ),
        slean_leanobj::print::dbg_to_string(&ty).as_str()
    ))
}

/// `toCbvSimprocEntry e`: `{ toCbvSimprocOLeanEntry := e, proc := 'getCbvSimprocFromDecl e.declName' }`.
fn to_cbv_simproc_entry(
    e: CbvSimprocOLeanEntry,
    ctx: &lean_types::lean::environment::Context,
) -> Result<CbvSimprocEntry, IoError> {
    let proc = get_cbv_simproc_from_decl(e.decl_name(), ctx)?;
    Ok(CbvSimprocEntry::mk(e, proc))
}

/// `addCbvSimprocAttrCore declName kind phase`: the declaration's simproc (evaluated through
/// `ImportM` at the current environment and options) registered under its declared keys.
fn add_cbv_simproc_attr_core(
    c: &mut CoreM<'_>,
    decl_name: Name,
    kind: lean_types::lean::attributes::AttributeKind,
    phase: CbvSimprocPhase,
) -> CoreResult<()> {
    use lean_types::lean::environment::ContextApi as _;
    let ctx = lean_types::lean::environment::Context::mk(
        c.env(),
        crate::env::core_m_ops::checked_options(c.ctx()),
    );
    let r = get_cbv_simproc_from_decl(&decl_name, &ctx);
    let proc = crate::tactic_meta::helpers::lift_io_core(c, r)?;
    let Some(keys) = get_cbv_simproc_decl_keys_q(c, &decl_name)? else {
        let msg = m!(
            "Invalid `[cbv_simproc]` attribute: `",
            crate::data::vocab::message_format::of_const_name_port(decl_name, false),
            "` is not a cbv simproc"
        );
        return crate::tactic_meta::helpers::throw_error_core(c, msg);
    };
    let entry = CbvSimprocEntry::mk(CbvSimprocOLeanEntry::mk(decl_name, phase, keys), proc);
    crate::tactic_meta::helpers::scoped_env_extension_add_core(
        c,
        crate::lean_globals::lean::meta::tactic::cbv::cbv_simproc::CBV_SIMPROC_EXTENSION
            .get()
            .clone()
            .into_obj(),
        entry.into_obj(),
        kind,
    );
    Ok(())
}

pub mod exports {
    use super::*;
    use lean_types::init::prelude::PUnit;

    /// `addCbvSimprocAttrCore declName kind phase` (`CoreM`).
    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.addCbvSimprocAttrCore", boxed, repr(x1 = u8, x2 = u8))]
    pub fn add_cbv_simproc_attr_core(
        c: &mut CoreM<'_>,
        decl_name: Name,
        kind: lean_types::lean::attributes::AttributeKind,
        phase: CbvSimprocPhase,
    ) -> CoreResult<()> {
        super::add_cbv_simproc_attr_core(c, decl_name, kind, phase)
    }

    /// `addCbvSimprocAttr declName stx attrKind` (`AttrM`): the `[cbv_simproc]` attribute's
    /// handler (its `MetaM.run {} {}` adds no context to the `CoreM` registration).
    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.addCbvSimprocAttr", boxed, repr(x2 = u8))]
    pub fn add_cbv_simproc_attr(
        c: &mut CoreM<'_>,
        decl_name: Name,
        stx: &Syntax,
        attr_kind: lean_types::lean::attributes::AttributeKind,
    ) -> CoreResult<()> {
        crate::env::attributes::ensure_attr_decl_is_meta(
            c,
            N_CBV_SIMPROC_ATTR.get().clone(),
            decl_name.clone(),
            lean_types::lean::attributes::AttributeKind::from_repr(attr_kind as u8),
        )?;
        let phase = super::parse_cbv_simproc_phase(&crate::tactic::syntax::arg(stx, 1));
        super::add_cbv_simproc_attr_core(c, decl_name, attr_kind, phase)
    }

    /// `getCbvSimprocFromDeclImpl declName` (`ImportM`, `implemented_by` of `getCbvSimprocFromDecl`).
    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.getCbvSimprocFromDeclImpl", io, boxed)]
    pub fn get_cbv_simproc_from_decl_impl(
        decl_name: Name,
        ctx: &lean_types::lean::environment::Context,
    ) -> Result<Obj, IoError> {
        super::get_cbv_simproc_from_decl(&decl_name, ctx)
    }

    /// `toCbvSimprocEntry e` (`ImportM`): an imported entry with its simproc evaluated.
    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.toCbvSimprocEntry", io, boxed)]
    pub fn to_cbv_simproc_entry(
        e: CbvSimprocOLeanEntry,
        ctx: &lean_types::lean::environment::Context,
    ) -> Result<CbvSimprocEntry, IoError> {
        super::to_cbv_simproc_entry(e, ctx)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.CbvSimprocs.addCore", boxed, repr(x3 = u8))]
    pub fn cbv_simprocs_add_core(
        s: CbvSimprocs,
        keys: Keys,
        decl_name: Name,
        phase: CbvSimprocPhase,
        proc: Obj,
    ) -> CbvSimprocs {
        crate::tactic_meta::init_ports();
        super::cbv_simprocs_add_core(s, keys, decl_name, phase, proc)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.CbvSimprocs.erase")]
    pub fn cbv_simprocs_erase(s: CbvSimprocs, decl_name: Name) -> CbvSimprocs {
        crate::tactic_meta::init_ports();
        super::cbv_simprocs_erase(s, &decl_name)
    }

    #[lean_obj::lean_export(
        "Lean.Meta.Tactic.Cbv.registerBuiltinCbvSimproc",
        io,
        boxed,
        types(ret = "()")
    )]
    pub fn register_builtin_cbv_simproc(
        decl_name: Name,
        keys: Keys,
        proc: Obj,
    ) -> Result<PUnit, IoError> {
        crate::tactic_meta::init_ports();
        super::register_builtin_cbv_simproc(&decl_name, keys, proc).map(|()| PUnit::unit())
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.CbvSimprocDecl.lt", boxed)]
    pub fn cbv_simproc_decl_lt(d1: &CbvSimprocDecl, d2: &CbvSimprocDecl) -> bool {
        super::cbv_simproc_decl_lt(d1, d2)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.getCbvSimprocDeclKeys?", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn get_cbv_simproc_decl_keys_q(
        c: &mut CoreM<'_>,
        decl_name: Name,
    ) -> CoreResult<lean_types::Option<Keys>> {
        crate::tactic_meta::init_ports();
        super::get_cbv_simproc_decl_keys_q(c, &decl_name).map(lean_types::Option::from_option)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.isCbvSimproc", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn is_cbv_simproc(c: &mut CoreM<'_>, decl_name: Name) -> CoreResult<bool> {
        crate::tactic_meta::init_ports();
        super::is_cbv_simproc(c, &decl_name)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.isBuiltinCbvSimproc", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_builtin_cbv_simproc(c: &mut CoreM<'_>, decl_name: &Name) -> CoreResult<bool> {
        crate::tactic_meta::init_ports();
        super::is_builtin_cbv_simproc(c, decl_name)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.registerCbvSimproc", boxed, types(ret = "()"))]
    pub fn register_cbv_simproc(c: &mut CoreM<'_>, decl_name: Name, keys: Keys) -> CoreResult<Obj> {
        crate::tactic_meta::init_ports();
        super::register_cbv_simproc(c, &decl_name, keys).map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.eraseCbvSimprocAttr", boxed, types(ret = "()"))]
    pub fn erase_cbv_simproc_attr(c: &mut CoreM<'_>, decl_name: Name) -> CoreResult<Obj> {
        crate::tactic_meta::init_ports();
        super::erase_cbv_simproc_attr(c, &decl_name).map(|()| Obj::boxed(0))
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.parseCbvSimprocPhase", boxed, ret_repr = u8)]
    pub fn parse_cbv_simproc_phase(stx: &Syntax) -> CbvSimprocPhase {
        crate::tactic_meta::init_ports();
        super::parse_cbv_simproc_phase(stx)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.addCbvSimprocBuiltinAttrCore", io, boxed, repr(x2 = u8), types(ret = "()"))]
    pub fn add_cbv_simproc_builtin_attr_core(
        r: &Obj,
        decl_name: Name,
        phase: CbvSimprocPhase,
        proc: Obj,
    ) -> Result<PUnit, IoError> {
        crate::tactic_meta::init_ports();
        let r = LeanRef::new(r.clone()).expect("an IO.Ref");
        super::add_cbv_simproc_builtin_attr_core(&r, &decl_name, phase, proc)
            .map(|()| PUnit::unit())
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.addCbvSimprocBuiltinAttr", io, boxed, repr(x1 = u8), types(ret = "()"))]
    pub fn add_cbv_simproc_builtin_attr(
        decl_name: Name,
        phase: CbvSimprocPhase,
        proc: Obj,
    ) -> Result<PUnit, IoError> {
        crate::tactic_meta::init_ports();
        super::add_cbv_simproc_builtin_attr(&decl_name, phase, proc).map(|()| PUnit::unit())
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.getCbvSimprocs", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_cbv_simprocs(c: &mut CoreM<'_>) -> CoreResult<CbvSimprocs> {
        crate::tactic_meta::init_ports();
        super::get_cbv_simprocs(c)
    }

    #[lean_obj::lean_export("Lean.Meta.Tactic.Cbv.cbvSimprocDispatch", boxed)]
    pub fn cbv_simproc_dispatch(
        d: &mut SimpM<'_>,
        tree: &DiscrTree<CbvSimprocEntry>,
        erased: &Obj,
        e: Expr,
    ) -> Res<SResult> {
        crate::tactic_meta::init_ports();
        super::cbv_simproc_dispatch(d, tree, PersistentHashSet::<Name>::cast_ref(erased), &e)
    }
}

crate::name! {
    N_PHASE = "Lean.Meta.Tactic.Cbv.CbvSimprocPhase",
    N_PHASE_PRE = "Lean.Meta.Tactic.Cbv.CbvSimprocPhase.pre",
    N_PHASE_EVAL = "Lean.Meta.Tactic.Cbv.CbvSimprocPhase.eval",
    N_PHASE_POST = "Lean.Meta.Tactic.Cbv.CbvSimprocPhase.post",
}

/// The closed terms of `ToExpr CbvSimprocPhase` (spec 002 FR16: built once, shared).
static PHASE_TYPE: lean_obj::LeanLazy<Expr> =
    lean_obj::LeanLazy::new(|| Expr::r#const(N_PHASE.get().clone(), lean_types::List::nil()));
static PHASE_PRE: lean_obj::LeanLazy<Expr> =
    lean_obj::LeanLazy::new(|| Expr::r#const(N_PHASE_PRE.get().clone(), lean_types::List::nil()));
static PHASE_EVAL: lean_obj::LeanLazy<Expr> =
    lean_obj::LeanLazy::new(|| Expr::r#const(N_PHASE_EVAL.get().clone(), lean_types::List::nil()));
static PHASE_POST: lean_obj::LeanLazy<Expr> =
    lean_obj::LeanLazy::new(|| Expr::r#const(N_PHASE_POST.get().clone(), lean_types::List::nil()));

/// `toExpr phase`: the phase's constructor constant.
pub fn cbv_simproc_phase_to_expr(phase: CbvSimprocPhase) -> Expr {
    match phase {
        CbvSimprocPhase::Pre => PHASE_PRE.get().clone(),
        CbvSimprocPhase::Eval => PHASE_EVAL.get().clone(),
        CbvSimprocPhase::Post => PHASE_POST.get().clone(),
    }
}

/// `instance : ToExpr CbvSimprocPhase`: each phase as its constructor's constant.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.Cbv.instToExprCbvSimprocPhase",
    module = "Lean.Meta.Tactic.Cbv.CbvSimproc"
)]
pub fn inst_to_expr_cbv_simproc_phase() -> lean_types::lean::to_expr::ToExpr<Obj> {
    use lean_types::lean::to_expr::{ToExpr, ToExprApi as _};
    let to_expr = lean_obj::closure::Closure::from_fn(1, |mut args| {
        let phase = args.pop().expect("one argument");
        let e = match phase.unbox() {
            Some(0) => PHASE_PRE.get(),
            Some(1) => PHASE_EVAL.get(),
            _ => PHASE_POST.get(),
        };
        e.clone().into_obj()
    });
    ToExpr::mk(to_expr.into_obj(), PHASE_TYPE.get().clone())
}

/// `instance : BEq CbvSimprocEntry where beq e₁ e₂ := e₁.declName == e₂.declName`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.Cbv.instBEqCbvSimprocEntry",
    module = "Lean.Meta.Tactic.Cbv.CbvSimproc"
)]
pub fn inst_beq_cbv_simproc_entry() -> Obj {
    use lean_types::lean::meta::tactic::cbv::cbv_simproc::{
        CbvSimprocEntry, CbvSimprocEntryApi as _, CbvSimprocOLeanEntryApi as _,
    };
    lean_obj::closure::Closure::from_fn(2, |mut args| {
        let e2 = CbvSimprocEntry::from_obj(args.pop().expect("two arguments"));
        let e1 = CbvSimprocEntry::from_obj(args.pop().expect("two arguments"));
        let eq = slean_rt::containers::name::quick_cmp(
            e1.to_cbv_simproc_o_lean_entry().decl_name(),
            e2.to_cbv_simproc_o_lean_entry().decl_name(),
        ) == std::cmp::Ordering::Equal;
        Obj::boxed(eq as usize)
    })
    .into_obj()
}

/// `instance : ToFormat CbvSimprocEntry where format e := format e.declName`.
#[lean_obj::lean_export(
    "Lean.Meta.Tactic.Cbv.instToFormatCbvSimprocEntry",
    module = "Lean.Meta.Tactic.Cbv.CbvSimproc"
)]
pub fn inst_to_format_cbv_simproc_entry() -> Obj {
    use lean_types::lean::meta::tactic::cbv::cbv_simproc::{
        CbvSimprocEntry, CbvSimprocEntryApi as _, CbvSimprocOLeanEntryApi as _,
    };
    lean_obj::closure::Closure::from_fn(1, |mut args| {
        let e = CbvSimprocEntry::from_obj(args.pop().expect("one argument"));
        let name = e.to_cbv_simproc_o_lean_entry().decl_name().clone();
        // `ToFormat Name`'s `format n := n.toString`.
        let fmt = crate::lean_globals::lean::data::format::INST_TO_FORMAT_NAME_LEAN.get();
        lean_obj::closure::Closure::cast_ref(fmt.as_obj()).apply1(name.into_obj())
    })
    .into_obj()
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "cbv_simproc/derived.rs"]
pub mod derived;
