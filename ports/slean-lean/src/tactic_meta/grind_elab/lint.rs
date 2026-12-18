//! Port of Lean v4.37.0's `src/Lean/Elab/Tactic/Grind/Lint.lean` (Copyright Amazon.com, Inc. or
//! its affiliates, Apache 2.0): the `#grind_lint` commands (skip, mute, inspect, check) and their
//! helpers.
//!
//! Stay Lean's: the extensions' registration (closed terms). The extensions'
//! `getState`/`addEntry` (inlined into Lean's callers) go through the compiled
//! `PersistentEnvExtension` ones at the extension's own async mode.
//!
//! Safe code over lean-types handles; entries from export!.

use lean_obj::{Nat, Value};
use lean_types::init::prelude::NameApi as _;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::meta::tactic::grind::theorems::Origin;
use slean_rt::containers::PersistentHashMapExt;

/// `sum cs`: the total number of generated instances.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.sum",
    boxed
)]
pub fn sum(cs: &lean_obj::Obj) -> Nat {
    let cs = PersistentHashMap::<Origin, Nat>::cast_ref(cs);
    cs.foldl(Nat::small(0), |r, _, c| r.add(c))
}

/// `nameEndsWithSuffix name suff`: the last component of `name` ends with `suff`'s string form.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.nameEndsWithSuffix",
    boxed
)]
pub fn name_ends_with_suffix(name: &Name, suff: Name) -> bool {
    match name.view() {
        NameView::Str { str, .. } => {
            let s = slean_init::core_data::init::data::to_string::name::name_to_string(suff, true);
            str.as_str().ends_with(s.as_str())
        }
        _ => false,
    }
}

use crate::m;
use crate::tactic::syntax::{arg, args, get_id};
use lean_obj::{LArray, LString, Obj};
use lean_types::init::prelude::Syntax;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::message::MessageData;
use lean_types::monad::{CommandM, MetaM, TermM};
use lean_types::prelude::*;

type Res<T> = crate::tactic_meta::grind_elab::runtime::Res<T>;
type NameSet = lean_types::lean_std::data::tree_set::basic::TreeSet<Name>;

crate::name! {
    K_LINT_SKIP = "Lean.Grind.grindLintSkip",
    K_LINT_MUTE = "Lean.Grind.grindLintMute",
    K_LINT_INSPECT = "Lean.Grind.grindLintInspect",
    K_LINT_CHECK = "Lean.Grind.grindLintCheck",
    K_SET_OPTION = "Lean.Parser.Command.set_option",
    K_IN = "Lean.Parser.Command.in",
    K_NULL = "null",
    TRACE_EMATCH_INSTANCE = "trace.grind.ematch.instance",
    CLS_THM = "thm",
    CAT_COMMAND = "command",
    H = "h",
    FALSE = "False",
    ROOT = "_root_",
}

/// The extension object of a `SimplePersistentEnvExtension Name NameSet`.
type Ext = lean_types::lean::environment::PersistentEnvExtension<
    Obj,
    Name,
    lean_types::Prod<lean_types::List<Name>, NameSet>,
>;

fn ext(o: &Obj) -> Ext {
    Ext::from_obj(o.clone())
}

/// `ext.getState env` of a `SimplePersistentEnvExtension Name NameSet` (the second component of
/// the persistent state, at the extension's own async mode).
pub(crate) fn ext_get_state(o: &Obj, env: LeanEnvironment) -> NameSet {
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let e = ext(o);
    let mode = e.to_env_extension().async_mode().clone();
    // `Inhabited (List Name × NameSet)`: the default pair.
    let inst: lean_types::init::prelude::Inhabited<
        lean_types::Prod<lean_types::List<Name>, NameSet>,
    > = lean_types::init::prelude::Inhabited::from_obj(
        lean_types::Prod::new(
            lean_types::List::<Name>::nil(),
            NameSet::from_obj(
                crate::lean_globals::lean::data::name_map::basic::NAME_SET_INST_INHABITED
                    .get()
                    .clone()
                    .into_obj(),
            ),
        )
        .into_obj(),
    );
    let st = lean_obj::retype::<_, lean_types::Prod<lean_types::List<Name>, NameSet>>(
        crate::env::environment::persistent_get_state_export(
            lean_obj::retype(inst),
            lean_obj::retype_ref(&e),
            env,
            &mode,
            Name::anonymous(),
            false,
        ),
    );
    st.snd().clone()
}

/// `ext.addEntry env n`.
fn ext_add_entry(o: &Obj, env: LeanEnvironment, n: Name) -> LeanEnvironment {
    ext_add_entry_pub(o, env, n)
}

/// `ext.addEntry env n` of a `SimplePersistentEnvExtension Name NameSet`.
pub(crate) fn ext_add_entry_pub(o: &Obj, env: LeanEnvironment, n: Name) -> LeanEnvironment {
    use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
    let e = ext(o);
    let mode = e.to_env_extension().async_mode().clone();

    {
        use lean_types::lean::environment::WriteLogApi;
        crate::env::environment::add_entry(
            ::lean_obj::retype(e),
            env,
            ::lean_obj::retype(n),
            &mode,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        )
    }
}

pub(crate) fn name_set_contains(s: &NameSet, n: &Name) -> bool {
    crate::data::data::name_map::basic::name_set_contains(s, n)
}

/// `checkEMatchTheorem declName`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.checkEMatchTheorem",
    boxed
)]
pub fn check_e_match_theorem(c: &mut lean_types::monad::CoreM<'_>, decl_name: Name) -> Res<()> {
    let ext = crate::lean_globals::lean::meta::tactic::grind::attr::GRIND_EXT
        .get()
        .clone();
    if !crate::grind::e_match_theorem::extension_is_e_match_theorem(c, &ext, decl_name.clone())? {
        return crate::tactic_meta::grind_elab::runtime::core_throw_error(
            c,
            m!(
                "`",
                crate::core::rt::message::of_name(&decl_name),
                "` is not marked with the `@[grind]` attribute for theorem instantiation"
            ),
        );
    }
    Ok(())
}

/// `liftTermElabM x` with a Rust `x` over the Lean values `captures` (the closure's own fixed
/// arguments, spec 003 FR13).
fn lift_term(
    c: &mut CommandM<'_>,
    captures: Vec<Obj>,
    x: impl Fn(&mut TermM<'_>, &[Obj]) -> Res<()> + Send + Sync + 'static,
) -> Res<()> {
    let k = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        captures,
        0,
        move |m, caps, _| x(m, caps).map(|()| Obj::boxed(0)).map_err(|e| e.into_obj()),
    );
    crate::elab::command::lift_term_elab_m(c, k.into_obj()).map(drop)
}

/// `modifyEnv f` at `TermElabM`.
fn modify_env(m: &mut TermM<'_>, f: impl FnOnce(LeanEnvironment) -> LeanEnvironment) {
    crate::meta::imports::meta_modify_env(m.inner_mut(), f)
}

fn env_of(m: &mut TermM<'_>) -> LeanEnvironment {
    use crate::core::rt::core_m::CoreOps;
    m.inner().inner().env()
}

/// `elabGrindLintSkip`: `#grind_lint skip (suffix)? ids*`.
#[lean_obj::builtin_command_elab(
    "Lean.Grind.grindLintSkip",
    decl = "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.elabGrindLintSkip",
    lean_src = "Lean/Elab/Tactic/Grind/Lint.lean:38"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.elabGrindLintSkip",
    boxed
)]
pub fn elab_grind_lint_skip(c: &mut CommandM<'_>, stx: Syntax) -> Res<()> {
    if !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&stx, K_LINT_SKIP.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let suffix = !crate::tactic_meta::grind_elab::runtime::stx_is_none(&arg(&stx, 2));
    let ids: LArray<Syntax> = args(&arg(&stx, 3)).iter().cloned().collect();
    lift_term(c, vec![ids.into_obj()], move |m, caps| {
        let ids: Vec<Syntax> = LArray::<Syntax>::cast_ref(&caps[0])
            .iter()
            .cloned()
            .collect();
        if suffix {
            let ext = crate::lean_globals::lean::elab::tactic::grind::lint::SKIP_SUFFIX_EXT
                .get()
                .clone();
            for id in &ids {
                let suffix_name = get_id(id);
                if name_set_contains(&ext_get_state(&ext, env_of(m)), &suffix_name) {
                    return crate::tactic::meta::tactic::util::throw_error(
                        m.inner_mut(),
                        m!(
                            "`",
                            crate::core::rt::message::of_name(&suffix_name),
                            "` is already in the `#grind_lint` skip suffix set"
                        ),
                    );
                }
                modify_env(m, |env| ext_add_entry(&ext, env, suffix_name));
            }
        } else {
            let ext = crate::lean_globals::lean::elab::tactic::grind::lint::SKIP_EXT
                .get()
                .clone();
            for id in &ids {
                let decl_name =
                    crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                        m.inner_mut().inner_mut(),
                        id.clone(),
                        lean_types::Option::none(),
                    )?;
                crate::tactic_meta::grind_elab::param::check_deprecated_at(
                    m.inner_mut(),
                    id,
                    &decl_name,
                )?;
                check_e_match_theorem(m.inner_mut().inner_mut(), decl_name.clone())?;
                if name_set_contains(&ext_get_state(&ext, env_of(m)), &decl_name) {
                    return crate::tactic::meta::tactic::util::throw_error(
                        m.inner_mut(),
                        m!(
                            "`",
                            crate::core::rt::message::of_name(&decl_name),
                            "` is already in the `#grind_lint` skip set"
                        ),
                    );
                }
                modify_env(m, |env| ext_add_entry(&ext, env, decl_name));
            }
        }
        Ok(())
    })
}

/// `elabGrindLintMute`: `#grind_lint mute ids*`.
#[lean_obj::builtin_command_elab(
    "Lean.Grind.grindLintMute",
    decl = "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.elabGrindLintMute",
    lean_src = "Lean/Elab/Tactic/Grind/Lint.lean:58"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.elabGrindLintMute",
    boxed
)]
pub fn elab_grind_lint_mute(c: &mut CommandM<'_>, stx: Syntax) -> Res<()> {
    if !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&stx, K_LINT_MUTE.get()) {
        return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
    }
    let ids: LArray<Syntax> = args(&arg(&stx, 2)).iter().cloned().collect();
    lift_term(c, vec![ids.into_obj()], |m, caps| {
        let ids: Vec<Syntax> = LArray::<Syntax>::cast_ref(&caps[0])
            .iter()
            .cloned()
            .collect();
        let ext = crate::lean_globals::lean::elab::tactic::grind::lint::MUTE_EXT
            .get()
            .clone();
        for id in &ids {
            let decl_name =
                crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                    m.inner_mut().inner_mut(),
                    id.clone(),
                    lean_types::Option::none(),
                )?;
            crate::tactic_meta::grind_elab::param::check_deprecated_at(
                m.inner_mut(),
                id,
                &decl_name,
            )?;
            check_e_match_theorem(m.inner_mut().inner_mut(), decl_name.clone())?;
            if name_set_contains(&ext_get_state(&ext, env_of(m)), &decl_name) {
                return crate::tactic::meta::tactic::util::throw_error(
                    m.inner_mut(),
                    m!(
                        "`",
                        crate::core::rt::message::of_name(&decl_name),
                        "` is already in the `#grind_lint` mute set"
                    ),
                );
            }
            modify_env(m, |env| ext_add_entry(&ext, env, decl_name));
        }
        Ok(())
    })
}

/// `defaultConfig`: `#grind_lint`'s configuration, `{}` (Grind.Config's declared defaults, its
/// derived `Inhabited` value) with no case-split branches, no lookahead or model-based theory
/// combination, and more E-matching rounds and instances.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.defaultConfig",
    module = "Lean.Elab.Tactic.Grind.Lint"
)]
pub fn default_config() -> lean_types::init::grind::config::Config {
    use lean_types::init::grind::config::ConfigApi as _;
    super::main_::default_config()
        .with_branches(Nat::small(0))
        .with_lookahead(false)
        .with_mbtc(false)
        .with_ematch(Nat::small(20))
        .with_instances(Nat::small(100))
        .with_gen(Nat::small(10))
        .with_min(Nat::small(10))
        .with_detailed(Nat::small(50))
}

/// `mkConfig items`: the configuration items over `#grind_lint`'s default configuration.
pub fn mk_config(
    m: &mut TermM<'_>,
    items: &LArray<Syntax>,
) -> Res<lean_types::init::grind::config::Config> {
    crate::tactic_meta::grind_elab::config::elab_config_items(m, default_config(), items.clone())
}

/// `mkParams config`: the default parameters without the muted theorems.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.mkParams",
    boxed
)]
pub fn mk_params(
    m: &mut MetaM<'_>,
    config: lean_types::init::grind::config::Config,
) -> Res<lean_types::lean::meta::tactic::grind::main::Params> {
    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::meta::tactic::grind::extension::ExtensionStateApi;
    use lean_types::lean::meta::tactic::grind::main::ParamsApi;
    use slean_rt::containers::TreeSetExt;
    let params = crate::grind::main_driver::exports::mk_default_params(m, config)?;
    let exts = params.extensions().clone();
    let Some(ext0) = exts.iter().next().cloned() else {
        unreachable!("the default parameters carry the `grind` extension")
    };
    let mut ematch = ext0.ematch().clone();
    let mute = ext_get_state(
        &crate::lean_globals::lean::elab::tactic::grind::lint::MUTE_EXT
            .get()
            .clone(),
        m.inner().env(),
    );
    let mute: Vec<Name> = mute.foldl(Vec::new(), |mut acc, n| {
        acc.push(n.clone());
        acc
    });
    for decl_name in mute {
        let em = ematch.clone();
        let r = lean_obj::except::try_catch(
            m,
            move |m| crate::grind::emt_misc::ematch_theorems_erase_decl(m, em, decl_name).map(Some),
            |_, _| Ok(None),
        )?;
        if let Some(e) = r {
            ematch = e;
        }
    }
    let mut all: Vec<_> = exts.iter().cloned().collect();
    all[0] = ext0.with_ematch(ematch);
    Ok(params.with_extensions(LArray::from_vec(all)))
}

fn trace_node(cls: &Name, msg: MessageData, children: Vec<MessageData>) -> MessageData {
    use lean_types::lean::message::{MessageDataApi, TraceData, TraceDataApi};
    let data = TraceData::mk(
        cls.clone(),
        lean_types::Option::none(),
        0.0,
        0.0,
        true,
        LString::new(""),
    );
    MessageData::trace(data, msg, LArray::from_vec(children))
}

/// `thmsToMessageData thms`: the instantiated theorems, most instances first.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.thmsToMessageData",
    boxed
)]
pub fn thms_to_message_data(m: &mut MetaM<'_>, thms: &Obj) -> Res<MessageData> {
    use lean_types::lean::meta::tactic::grind::theorems::OriginView;
    use slean_rt::containers::PersistentHashMapExt;
    let map = PersistentHashMap::<Origin, Nat>::cast_ref(thms);
    let mut data: Vec<(Name, Nat)> = map.foldl(Vec::new(), |mut acc, o, c| {
        if let OriginView::Decl { decl_name } = o.view() {
            acc.push((decl_name.clone(), c.clone()));
        }
        acc
    });
    data.sort_by(|(d1, c1), (d2, c2)| {
        let lt = |a: &(Name, Nat), b: &(Name, Nat)| {
            if a.1 == b.1 {
                crate::data::data::name::lt(&a.0, &b.0)
            } else {
                a.1 > b.1
            }
        };
        let (a, b) = ((d1.clone(), c1.clone()), (d2.clone(), c2.clone()));
        if lt(&a, &b) {
            std::cmp::Ordering::Less
        } else if lt(&b, &a) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    let mut children = Vec::new();
    for (decl_name, counter) in data {
        let e =
            crate::elab::info_tree::main::mk_const_with_level_params(m.inner_mut(), &decl_name)?;
        let msg = m!(
            crate::pp::pretty_printer::entries5::of_const(e),
            " ↦ ",
            crate::core::rt::message::of_text(&counter.to_string())
        );
        children.push(trace_node(CLS_THM.get(), msg, Vec::new()));
    }
    Ok(trace_node(CLS_THM.get(), m!("instances"), children))
}

/// `analyzeEMatchTheorem declName params`: `grind` on the artificial goal `h : type ⊢ False`
/// over the theorem's binders; whether its instances pass the configured threshold.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.analyzeEMatchTheorem",
    boxed
)]
pub fn analyze_e_match_theorem(
    m: &mut MetaM<'_>,
    decl_name: Name,
    params: lean_types::lean::meta::tactic::grind::main::Params,
) -> Res<bool> {
    use lean_types::init::grind::config::ConfigApi;

    use crate::meta::basic::MetaOps;
    use lean_types::lean::meta::tactic::grind::main::{ParamsApi, ResultApi};
    use lean_types::lean::meta::tactic::grind::types::CountersApi;
    // `getConstInfo declName`
    let env = {
        use crate::core::rt::core_m::CoreOps;
        m.inner().env()
    };
    let Some(info) = crate::env::environment::find_q(env, decl_name.clone(), false)
        .get()
        .cloned()
    else {
        return crate::meta::imports::throw_unknown_constant::<Obj>(m, decl_name).map(|_| false);
    };
    let mvar_id = m.forall_telescope(
        crate::data::vocab::declaration::ci_type(&info),
        false,
        |m, _xs, ty| {
            m.with_local_decl(
                H.get().clone(),
                lean_types::lean::expr::BinderInfo::Default,
                ty,
                |m, _h| {
                    let false_c = lean_types::lean::expr::Expr::r#const(
                        FALSE.get().clone(),
                        lean_types::List::nil(),
                    );
                    let mv = crate::meta::meta_basic::exports::mk_fresh_expr_mvar(
                        m,
                        lean_types::Option::some(false_c),
                        lean_types::lean::metavar_context::MetavarKind::from_repr(0),
                        Name::anonymous(),
                    )?;
                    let lean_types::lean::expr::ExprView::Mvar { mvar_id } = mv.view() else {
                        unreachable!("a fresh metavariable")
                    };
                    Ok(mvar_id.clone())
                },
            )
        },
    )?;
    let result = crate::grind::main_run::main(m, mvar_id, params.clone())?;
    let thms = result.counters().thm().clone();
    let s = sum(&thms);
    let cfg = params.config();
    if s > *cfg.min() {
        let msg = if s >= *cfg.instances() {
            m!(
                "instantiating `",
                crate::core::rt::message::of_name(&decl_name),
                "` triggers more than ",
                crate::core::rt::message::of_text(&s.to_string()),
                " additional `grind` theorem instantiations"
            )
        } else {
            m!(
                "instantiating `",
                crate::core::rt::message::of_name(&decl_name),
                "` triggers ",
                crate::core::rt::message::of_text(&s.to_string()),
                " additional `grind` theorem instantiations"
            )
        };
        crate::core::rt::log::log_info(m, msg)?;
    }
    if s > *cfg.detailed() {
        let details = thms_to_message_data(m, &thms)?;
        crate::core::rt::log::log_info(
            m,
            m!(crate::core::rt::message::of_name(&decl_name), "\n", details),
        )?;
    }
    Ok(s > *cfg.min())
}

/// `withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) x` at `TermElabM`.
fn without_heartbeats<R>(m: &mut TermM<'_>, x: impl FnOnce(&mut TermM<'_>) -> Res<R>) -> Res<R> {
    use lean_types::lean::core_m::{ColdApi, ContextApi};
    let ctx0 = m.inner().inner().ctx().clone();
    let cold = ctx0.to_cold().clone().with_max_heartbeats(Nat::small(0));
    let ctx = ctx0.with_to_cold(cold);
    m.with_inner(|meta| meta.map_inner(|core| core.rebind(&ctx)), x)
}

/// `elabGrindLintInspect`: `#grind_lint inspect items* ids*`.
#[lean_obj::builtin_command_elab(
    "Lean.Grind.grindLintInspect",
    decl = "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.elabGrindLintInspect",
    lean_src = "Lean/Elab/Tactic/Grind/Lint.lean:136"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.elabGrindLintInspect",
    boxed
)]
pub fn elab_grind_lint_inspect(c: &mut CommandM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    lift_term(c, vec![stx.into_obj()], |m, caps| {
        let stx = Syntax::from_obj(caps[0].clone());
        without_heartbeats(m, move |m| {
            if !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&stx, K_LINT_INSPECT.get())
            {
                return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
            }
            let items = args(&arg(&stx, 2));
            let ids: Vec<Syntax> = args(&arg(&stx, 3)).iter().cloned().collect();
            let config = mk_config(m, &items)?;
            let params = mk_params(m.inner_mut(), config)?;
            let mut add_code_action = false;
            for id in ids {
                let decl_name =
                    crate::elab::info_tree::main::realize_global_const_no_overload_with_info_entry(
                        m.inner_mut().inner_mut(),
                        id,
                        lean_types::Option::none(),
                    )?;
                if analyze_e_match_theorem(m.inner_mut(), decl_name, params.clone())? {
                    add_code_action = true;
                }
            }
            if add_code_action {
                let opts = m.inner().inner().ctx().to_cold().options().clone();
                if !crate::core::rt::options::get_bool(&opts, TRACE_EMATCH_INSTANCE.get(), false) {
                    // `(command| set_option trace.grind.ematch.instance true in $(⟨stx⟩):command)`,
                    // without hygiene
                    let q =
                        crate::tactic_meta::grind_elab::quote::Quote::new(m.inner().inner().ctx());
                    let id = Syntax::ident(
                        q.info.clone(),
                        lean_types::init::prelude::SubstringRaw::mk(
                            LString::new("trace.grind.ematch.instance"),
                            lean_types::init::prelude::PosRaw::mk(Nat::small(0)),
                            lean_types::init::prelude::PosRaw::mk(Nat::small(
                                "trace.grind.ematch.instance".len(),
                            )),
                        ),
                        TRACE_EMATCH_INSTANCE.get().clone(),
                        lean_types::List::nil(),
                    );
                    let set_opt = q.node(
                        K_SET_OPTION.get(),
                        vec![
                            q.atom("set_option"),
                            id,
                            q.node(K_NULL.get(), vec![]),
                            q.atom("true"),
                        ],
                    );
                    let s = q.node(K_IN.get(), vec![set_opt, q.atom("in"), stx.clone()]);
                    let sugg = Suggestion::mk(
                        SuggestionText::tsyntax(
                            CAT_COMMAND.get().clone(),
                            lean_types::init::prelude::TSyntax::from_obj(s.into_obj()),
                        ),
                        lean_types::Option::none(),
                        lean_types::Option::none(),
                        lean_types::Option::none(),
                        lean_types::Option::none(),
                        lean_types::Option::none(),
                    );
                    crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
                        m.inner_mut().inner_mut(),
                        stx.clone(),
                        sugg,
                        lean_types::Option::none(),
                        LString::new("Try this to display the actual theorem instances:"),
                        lean_types::Option::none(),
                        lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
                        crate::lean_globals::lean::message::NIL.get().clone(),
                    )?;
                }
            }
            Ok(())
        })
    })
}

/// `getTheorems prefixes? inModule`: the E-matching theorems to check, minus the skipped ones,
/// restricted to the prefixes (of their names, or of their modules).
pub fn get_theorems(
    c: &mut lean_types::monad::CoreM<'_>,
    prefixes: Option<Vec<Name>>,
    in_module: bool,
) -> Res<lean_types::List<Name>> {
    use slean_rt::containers::TreeSetExt;

    use crate::core::rt::core_m::CoreOps;
    use lean_types::lean::meta::tactic::grind::theorems::OriginView;
    let skip = ext_get_state(
        &crate::lean_globals::lean::elab::tactic::grind::lint::SKIP_EXT
            .get()
            .clone(),
        c.env(),
    );
    let skip_suffixes = ext_get_state(
        &crate::lean_globals::lean::elab::tactic::grind::lint::SKIP_SUFFIX_EXT
            .get()
            .clone(),
        c.env(),
    );
    let ext = crate::lean_globals::lean::meta::tactic::grind::attr::GRIND_EXT
        .get()
        .clone();
    let thms = crate::grind::e_match_theorem::extension_get_e_match_theorems(c, &ext)?;
    let origins = crate::grind::theorems::get_origins(::lean_obj::Value::cast_ref(
        ::lean_obj::Value::as_obj(&thms),
    ));
    let env = c.env();
    let suffixes: Vec<Name> = skip_suffixes.foldl(Vec::new(), |mut acc, n| {
        acc.push(n.clone());
        acc
    });
    let mut out = Vec::new();
    for origin in origins.iter() {
        let OriginView::Decl { decl_name } = origin.view() else {
            continue;
        };
        if name_set_contains(&skip, decl_name) {
            continue;
        }
        if suffixes
            .iter()
            .any(|suff| name_ends_with_suffix(decl_name, suff.clone()))
        {
            continue;
        }
        let Some(prefixes) = &prefixes else {
            out.push(decl_name.clone());
            continue;
        };
        if in_module {
            let Some(mod_idx) = crate::env::environment::get_module_idx_for_q(&env, decl_name)
                .get()
                .cloned()
            else {
                continue;
            };
            let header = crate::env::environment::header(&env);
            let mod_name = mod_idx
                .to_small()
                .map(|i| {
                    lean_types::lean::environment::EnvironmentHeaderApi::module_names(&header)
                        .get(i)
                        .cloned()
                        .unwrap_or_else(lean_types::init::prelude::Name::anonymous)
                })
                .unwrap_or_else(Name::anonymous);
            if prefixes
                .iter()
                .any(|pre| crate::data::data::name::is_prefix_of(pre, &mod_name))
            {
                out.push(decl_name.clone());
            }
        } else {
            let keep = prefixes.iter().any(|pre| {
                if pre == ROOT.get() {
                    crate::data::data::name::components(decl_name.clone())
                        .iter()
                        .count()
                        == 1
                } else {
                    crate::data::data::name::is_prefix_of(pre, decl_name)
                }
            });
            if keep {
                out.push(decl_name.clone());
            }
        }
    }
    Ok(lean_types::List::from_vec(out))
}

/// `elabGrindLintCheck`: `#grind_lint check items* (in module? ids*)?`, every E-matching theorem
/// in scope analyzed, with an `inspect` suggestion for the problematic ones.
#[lean_obj::builtin_command_elab(
    "Lean.Grind.grindLintCheck",
    decl = "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.elabGrindLintCheck",
    lean_src = "Lean/Elab/Tactic/Grind/Lint.lean:186"
)]
#[lean_obj::lean_export(
    "_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.elabGrindLintCheck",
    boxed
)]
pub fn elab_grind_lint_check(c: &mut CommandM<'_>, stx: Syntax) -> Res<()> {
    use lean_types::lean::meta::try_this::{
        Suggestion, SuggestionApi, SuggestionText, SuggestionTextApi,
    };
    lift_term(c, vec![stx.into_obj()], |m, caps| {
        let stx = Syntax::from_obj(caps[0].clone());
        without_heartbeats(m, move |m| {
            if !crate::tactic_meta::grind_elab::runtime::stx_is_of_kind(&stx, K_LINT_CHECK.get()) {
                return crate::tactic::elab::tactic::elab_term::throw_unsupported_syntax();
            }
            let items = args(&arg(&stx, 2));
            // `$[in $[module%$m?]? $ids?:ident*]?`
            let in_clause = arg(&stx, 3);
            let (prefixes, in_module) =
                if crate::tactic_meta::grind_elab::runtime::stx_is_none(&in_clause) {
                    (None, false)
                } else {
                    let in_module =
                        !crate::tactic_meta::grind_elab::runtime::stx_is_none(&arg(&in_clause, 1));
                    let ids: Vec<Name> = args(&arg(&in_clause, 2)).iter().map(get_id).collect();
                    (Some(ids), in_module)
                };
            let config = mk_config(m, &items)?;
            let params = mk_params(m.inner_mut(), config)?;
            let decls = get_theorems(m.inner_mut().inner_mut(), prefixes, in_module)?;
            let mut decls: Vec<Name> = decls.iter().cloned().collect();
            decls.sort_by(|a, b| {
                if crate::data::data::name::lt(a, b) {
                    std::cmp::Ordering::Less
                } else if crate::data::data::name::lt(b, a) {
                    std::cmp::Ordering::Greater
                } else {
                    std::cmp::Ordering::Equal
                }
            });
            let mut problematic = Vec::new();
            for decl_name in decls {
                let (d, p) = (decl_name.clone(), params.clone());
                let r = lean_obj::except::try_catch(
                    m,
                    move |m| analyze_e_match_theorem(m.inner_mut(), d, p).map(Ok),
                    |_, e| Ok(Err(e)),
                )?;
                match r {
                    Ok(true) => problematic.push(decl_name),
                    Ok(false) => {}
                    Err(e) => {
                        let msg = m!(
                            crate::core::rt::message::of_name(&decl_name),
                            " failed with ",
                            crate::env::exception::to_message_data(e)
                        );
                        crate::core::rt::log::log_error(m, msg)?;
                    }
                }
            }
            if !problematic.is_empty() {
                let check_cmd = crate::pp::pretty_printer::entries2::pp_category(
                    m.inner_mut().inner_mut(),
                    CAT_COMMAND.get().clone(),
                    stx.clone(),
                )?;
                let mut suggestion = slean_init::core_data::init::data::format::basic::pretty(
                    check_cmd,
                    &Nat::small(120),
                    Nat::small(0),
                    Nat::small(0),
                )
                .as_str()
                .to_string();
                suggestion.push('\n');
                for decl_name in problematic {
                    let n = slean_init::core_data::init::data::to_string::name::name_to_string(
                        decl_name, true,
                    );
                    suggestion.push_str(&format!("#grind_lint inspect {}\n", n.as_str()));
                }
                let s = Suggestion::mk(
                    SuggestionText::string(LString::new(&suggestion)),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                    lean_types::Option::none(),
                );
                crate::tactic_meta::meta::tactic::try_this::exports::add_suggestion(
                    m.inner_mut().inner_mut(),
                    stx.clone(),
                    s,
                    lean_types::Option::none(),
                    LString::new("Try this:"),
                    lean_types::Option::none(),
                    lean_types::lean::meta::hint::DiffGranularity::from_repr(4),
                    crate::lean_globals::lean::message::NIL.get().clone(),
                )?;
            }
            Ok(())
        })
    })
}

/// The export of `mkConfig`.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.mkConfig", boxed, red_arg(x0, x1 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
pub fn entry_mk_config(
    m: &mut TermM<'_>,
    items: LArray<lean_types::init::prelude::TSyntax>,
) -> Res<lean_types::init::grind::config::Config> {
    mk_config(m, &LArray::<Syntax>::from_obj(items.into_obj()))
}

/// The export of `getTheorems`.
#[lean_obj::lean_export("_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.getTheorems", boxed, red_arg(x0 borrowed, x1, x3 borrowed, void), red_arg_boxed)]
pub fn entry_get_theorems(
    c: &mut lean_types::monad::CoreM<'_>,
    prefixes: &lean_types::Option<LArray<Name>>,
    in_module: bool,
) -> Res<lean_types::List<Name>> {
    let prefixes = prefixes
        .get()
        .map(|a| a.iter().cloned().collect::<Vec<Name>>());
    get_theorems(c, prefixes, in_module)
}
