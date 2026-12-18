//! Port of `Lean.Compiler.LCNF.SpecInfo` (`src/Lean/Compiler/LCNF/SpecInfo.lean`):
//! `computeSpecEntries`, which parameters of an SCC's declarations qualify for specialization.
//! Lean's `saveSpecEntries` (its extension write and trace) calls this one through the export.

use crate::core::rt::core_m::CoreOps;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::lcnf::basic::{Decl, Param};
use lean_types::lean::compiler::lcnf::spec_info::{SpecEntry, SpecParamInfo};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::monad::CompilerM;
use lean_types::prelude::*;
use slean_rt::containers::tree_map::TreeMapExt;

type Res<T> = Result<T, Exception>;

/// The nullary `SpecParamInfo` constructors and `.fixedInst weak`.
#[derive(Clone, Copy, PartialEq)]
enum Info {
    FixedInst(bool),
    FixedHO,
    FixedNeutral,
    User,
    Other,
}

impl Info {
    /// `SpecParamInfo.causesSpecialization`.
    fn causes_specialization(self) -> bool {
        matches!(self, Info::FixedInst(false) | Info::FixedHO | Info::User)
    }

    fn to_lean(self) -> SpecParamInfo {
        match self {
            Info::FixedInst(weak) => SpecParamInfo::fixed_inst(weak),
            Info::FixedHO => SpecParamInfo::fixed_ho(),
            Info::FixedNeutral => SpecParamInfo::fixed_neutral(),
            Info::User => SpecParamInfo::user(),
            Info::Other => SpecParamInfo::other(),
        }
    }
}

/// `isNoSpecType` / `isWeakSpecType`: `type` (after its arrows) is an application of a constant
/// satisfying `p`.
fn head_const_satisfies(mut ty: &Expr, p: impl Fn(&Name) -> bool) -> bool {
    while let ExprView::ForallE { body, .. } = ty.view() {
        ty = body;
    }
    let mut f = ty;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
    }
    match f.view() {
        ExprView::Const { decl_name, .. } => p(decl_name),
        _ => false,
    }
}

/// `Expr.containsFVar` (Lean's own: it traverses every subterm, including the unfolded type
/// definitions LCNF types keep, which `Expr.forFVarM` does not).
fn contains_fvar(e: &Expr, f: &lean_types::lean::expr::FVarId) -> bool {
    crate::data::vocab::expr2::contains_fvar(e, f)
}

/// `hasFwdDeps`.
fn has_fwd_deps(params: &LArray<Param>, infos: &[Info], j: usize) -> bool {
    let param = params.get(j).expect("parameter j");
    for k in (j + 1)..params.len() {
        let info = infos.get(k).copied().unwrap_or(Info::Other);
        if info.causes_specialization() || matches!(info, Info::FixedInst(_)) {
            let param2 = params.get(k).expect("parameter k");
            if contains_fvar(param2.r#type(), param.fvar_id()) {
                return true;
            }
        }
    }
    false
}

/// `Lean.Compiler.LCNF.computeSpecEntries`.
#[lean_obj::lean_export("Lean.Compiler.LCNF.computeSpecEntries", boxed)]
pub fn compute_spec_entries(
    m: &mut CompilerM<'_>,
    decls: LArray<Decl>,
    auto_specialize: Obj,
    already_specialized: &LArray<lean_types::Boxed<bool>>,
) -> Res<LArray<SpecEntry>> {
    let auto = Closure::from_obj(auto_specialize);
    let mut auto_fn = |name: &Name, spec_args: &lean_types::Option<LArray<lean_obj::Nat>>| {
        auto.apply(vec![name.clone().into_obj(), spec_args.clone().into_obj()])
            .unbox()
            .is_some_and(|b| b != 0)
    };
    let already = |i: usize| already_specialized.get(i).map(|b| b.get()).unwrap_or(false);
    compute_spec_entries_with(m, &decls, &mut auto_fn, &already)
}

/// `computeSpecEntries` with Rust `autoSpecialize` and `alreadySpecialized`.
pub(crate) fn compute_spec_entries_with(
    m: &mut CompilerM<'_>,
    decls: &LArray<Decl>,
    auto_fn: &mut dyn FnMut(&Name, &lean_types::Option<LArray<lean_obj::Nat>>) -> bool,
    already: &dyn Fn(usize) -> bool,
) -> Res<LArray<SpecEntry>> {
    let mut decls_info: Vec<Vec<Info>> = Vec::new();
    for decl in decls.iter() {
        let sig = decl.to_signature();
        let env = m.inner().env().clone();
        if crate::compiler_ir::compiler::specialize::has_nospecialize_attribute(
            env.clone(),
            sig.name().clone(),
        ) {
            decls_info.push(vec![Info::Other; sig.params().len()]);
            continue;
        }
        let spec_args = crate::compiler_ir::compiler::specialize::get_specialization_args_q(
            env.clone(),
            sig.name().clone(),
        );
        let contains = |i: usize| {
            spec_args
                .get()
                .is_some_and(|a| a.iter().any(|n| n.to_u64() == Some(i as u64)))
        };
        let mut params_info = Vec::new();
        for (i, param) in sig.params().iter().enumerate() {
            let ty = param.r#type();
            let info = if contains(i) {
                Info::User
            } else if head_const_satisfies(ty, |n| {
                crate::compiler_ir::compiler::specialize::has_nospecialize_attribute(
                    env.clone(),
                    n.clone(),
                )
            }) {
                Info::Other
            } else if crate::compiler::lcnf::types::entries::is_type_former_type(ty.clone()) {
                Info::FixedNeutral
            } else if crate::compiler::lcnf::types::entries::is_arrow_class_q(
                m.inner_mut(),
                ty.clone(),
            )?
            .get()
            .is_some()
            {
                Info::FixedInst(head_const_satisfies(ty, |n| {
                    crate::compiler_ir::compiler::specialize::has_weak_specialize_attribute(
                        env.clone(),
                        n.clone(),
                    )
                }))
            } else {
                let auto_on = auto_fn(sig.name(), &spec_args);
                if auto_on && matches!(ty.view(), ExprView::ForallE { .. }) {
                    Info::FixedHO
                } else {
                    Info::Other
                }
            };
            params_info.push(info);
        }
        decls_info.push(params_info);
    }
    let mk_entry = |decl: &Decl, infos: &[Info], i: usize| {
        let arr: LArray<SpecParamInfo> = infos.iter().map(|x| x.to_lean()).collect();
        SpecEntry::mk(decl.to_signature().name().clone(), arr, already(i))
    };
    if decls_info
        .iter()
        .any(|ps| ps.iter().any(|x| x.causes_specialization()))
    {
        let fixed_obj =
            crate::compiler::lcnf::fixed_params::entries::mk_fixed_params_map(decls.clone());
        // `NameMap (Array Bool)`: a `Std.TreeMap` ordered by `Name.quickCmp`.
        let fixed = <lean_types::lean_std::data::tree_map::basic::TreeMap<
            Name,
            LArray<lean_types::Boxed<bool>>,
        > as Value>::cast_ref(&fixed_obj);
        let mut entries = Vec::with_capacity(decls.len());
        for (i, decl) in decls.iter().enumerate() {
            let name = decl.to_signature().name();
            let mask = fixed
                .get(
                    |a: &Name, b: &Name| slean_rt::containers::name::quick_cmp(a, b),
                    name,
                )
                .expect("mkFixedParamsMap has every declaration");
            // `Array.zipWith`: as long as the shorter of the two.
            let mut infos: Vec<Info> = decls_info[i]
                .iter()
                .zip(mask.iter())
                .map(|(info, fixed)| {
                    if fixed.get() || *info == Info::User {
                        *info
                    } else {
                        Info::Other
                    }
                })
                .collect();
            for j in 0..infos.len() {
                if infos[j] == Info::FixedNeutral
                    && !has_fwd_deps(decl.to_signature().params(), &infos, j)
                {
                    infos[j] = Info::Other;
                }
            }
            if infos.is_empty() {
                // `Array.zipWith`'s accumulator: the module's `#[]` when nothing is pushed.
                let empty = crate::compiler::closed!(LArray<SpecParamInfo>, LArray::new());
                entries.push(SpecEntry::mk(
                    decl.to_signature().name().clone(),
                    empty,
                    already(i),
                ));
                continue;
            }
            entries.push(mk_entry(decl, &infos, i));
        }
        return Ok(LArray::from_vec(entries));
    }
    Ok(decls
        .iter()
        .enumerate()
        .map(|(i, decl)| {
            mk_entry(
                decl,
                &vec![Info::Other; decl.to_signature().params().len()],
                i,
            )
        })
        .collect())
}

/// The rest of `SpecInfo.lean` at Lean's ABI (spec 002 FR3): the specialization extension's
/// entry operations, the parameter-kind queries and the `ToMessageData` instances. The
/// extension's registration stays the original's (builtin registrations, FR19).
pub mod entries {
    use super::*;
    use lean_types::List;
    use lean_types::lean::compiler::lcnf::spec_info::{
        SpecEntryApi, SpecParamInfoView, SpecState, SpecStateApi,
    };
    use lean_types::lean::environment::{LeanEnvironment, PersistentEnvExtension};
    use lean_types::lean::message::MessageData;
    use slean_rt::containers::phash_map::PersistentHashMapExt;

    type SpecMap = lean_types::lean::data::persistent_hash_map::PersistentHashMap<Name, SpecEntry>;

    mod paps {
        lean_obj::import! {
            /// `findAtSorted?` (exported below), for `findExtEntry?`.
            pub pap fn find_at_sorted() -> lean_obj::closure::Closure =
                "l___private_Lean_Compiler_LCNF_SpecInfo_0__Lean_Compiler_LCNF_findAtSorted_x3f___boxed" / 2;
            /// `instToMessageDataSpecParamInfo`'s function (exported below).
            pub pap fn spec_param_info_msg() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_instToMessageDataSpecParamInfo___lam__0___boxed" / 1;
            /// `instToMessageDataSpecEntry`'s function over the parameter instance.
            pub pap fn spec_entry_msg(inst: lean_obj::Obj) -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_instToMessageDataSpecEntry___lam__1" / 2;
            /// `getSpecEntry?`'s continuation over the declaration name and `pure`.
            pub pap fn get_spec_entry_k(decl_name: lean_obj::Obj, pure: lean_obj::Obj) -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_getSpecEntry_x3f___redArg___lam__0" / 3;
            /// `isSpecCandidate`'s continuation over the declaration name and `pure`.
            pub pap fn is_spec_candidate_k(decl_name: lean_obj::Obj, pure: lean_obj::Obj) -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_isSpecCandidate___redArg___lam__0" / 3;
            /// `saveSpecEntries`' `autoSpecialize` (exported below).
            pub pap fn save_auto() -> lean_obj::closure::Closure =
                "l_Lean_Compiler_LCNF_saveSpecEntries___lam__0___boxed" / 2;
        }
    }

    fn info_of(i: &SpecParamInfo) -> Info {
        match i.view() {
            SpecParamInfoView::FixedInst { weak } => Info::FixedInst(weak),
            SpecParamInfoView::FixedHO => Info::FixedHO,
            SpecParamInfoView::FixedNeutral => Info::FixedNeutral,
            SpecParamInfoView::User => Info::User,
            SpecParamInfoView::Other => Info::Other,
        }
    }

    /// `SpecParamInfo.causesSpecialization`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.SpecParamInfo.causesSpecialization", boxed)]
    pub fn causes_specialization(i: &SpecParamInfo) -> bool {
        info_of(i).causes_specialization()
    }

    /// `SpecState.addEntry s e`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.SpecState.addEntry")]
    pub fn spec_state_add_entry(s: SpecState, e: SpecEntry) -> SpecState {
        let m = SpecMap::from_obj(s.spec_info().clone()).insert(e.decl_name().clone(), e);
        SpecState::mk(m.into_obj())
    }

    /// `declLt a b`: `Name.quickLt` on the declaration names.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.SpecInfo.0.Lean.Compiler.LCNF.declLt",
        boxed
    )]
    pub fn decl_lt(a: &SpecEntry, b: &SpecEntry) -> bool {
        slean_rt::containers::name::quick_cmp(a.decl_name(), b.decl_name())
            == std::cmp::Ordering::Less
    }

    /// `sortEntries entries`: `entries.qsort declLt` (the extension's entries have distinct
    /// names, so every sort agrees with Lean's).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.SpecInfo.0.Lean.Compiler.LCNF.sortEntries"
    )]
    pub fn sort_entries(entries: LArray<SpecEntry>) -> LArray<SpecEntry> {
        let mut v: Vec<SpecEntry> = entries.iter().cloned().collect();
        v.sort_by(|a, b| slean_rt::containers::name::quick_cmp(a.decl_name(), b.decl_name()));
        LArray::from_vec(v)
    }

    /// `findAtSorted? entries declName`: `Array.binSearch` with `declLt`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.SpecInfo.0.Lean.Compiler.LCNF.findAtSorted?",
        boxed
    )]
    pub fn find_at_sorted_q(
        entries: &LArray<SpecEntry>,
        decl_name: Name,
    ) -> lean_types::Option<SpecEntry> {
        use std::cmp::Ordering::Less;
        let n = entries.len();
        if n == 0 {
            return lean_types::Option::none();
        }
        let lt_k = |a: &SpecEntry| {
            slean_rt::containers::name::quick_cmp(a.decl_name(), &decl_name) == Less
        };
        let k_lt = |a: &SpecEntry| {
            slean_rt::containers::name::quick_cmp(&decl_name, a.decl_name()) == Less
        };
        let (mut lo, mut hi) = (0usize, n - 1);
        loop {
            let m = (lo + hi) / 2;
            let a = entries.get(m).expect("in range");
            if lt_k(a) {
                if m < hi {
                    lo = m + 1;
                } else {
                    return lean_types::Option::none();
                }
            } else if k_lt(a) {
                if m == 0 || m - 1 < lo {
                    return lean_types::Option::none();
                }
                hi = m - 1;
            } else {
                return lean_types::Option::some(a.clone());
            }
        }
    }

    /// `isNoSpecType env type`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.SpecInfo.0.Lean.Compiler.LCNF.isNoSpecType",
        boxed
    )]
    pub fn is_no_spec_type(env: LeanEnvironment, ty: &Expr) -> bool {
        head_const_satisfies(ty, |n| {
            crate::compiler_ir::compiler::specialize::has_nospecialize_attribute(
                env.clone(),
                n.clone(),
            )
        })
    }

    /// `isWeakSpecType env type`.
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.SpecInfo.0.Lean.Compiler.LCNF.isWeakSpecType",
        boxed
    )]
    pub fn is_weak_spec_type(env: LeanEnvironment, ty: &Expr) -> bool {
        head_const_satisfies(ty, |n| {
            crate::compiler_ir::compiler::specialize::has_weak_specialize_attribute(
                env.clone(),
                n.clone(),
            )
        })
    }

    /// `hasFwdDeps decl paramsInfo j` (`paramsInfo[k]!` past its end: the default `.fixedInst
    /// false`).
    #[lean_obj::lean_export(
        "_private.Lean.Compiler.LCNF.SpecInfo.0.Lean.Compiler.LCNF.hasFwdDeps",
        boxed
    )]
    pub fn has_fwd_deps(
        decl: &Decl,
        params_info: &LArray<SpecParamInfo>,
        j: &lean_obj::Nat,
    ) -> bool {
        let params = decl.to_signature().params();
        let Some(j) = j.to_u64().map(|v| v as usize).filter(|&j| j < params.len()) else {
            return false;
        };
        let infos: Vec<Info> = (0..params.len())
            .map(|k| {
                params_info
                    .get(k)
                    .map(info_of)
                    .unwrap_or(Info::FixedInst(false))
            })
            .collect();
        super::has_fwd_deps(params, &infos, j)
    }

    /// `saveSpecEntries._lam_0 _ specArgs?`: `specArgs? == some #[]`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.saveSpecEntries._lam_0", boxed)]
    pub fn save_spec_entries_lam_0(_decl_name: &Obj, spec_args: &Obj) -> u8 {
        let a = lean_types::Option::<LArray<lean_obj::Nat>>::cast_ref(spec_args);
        a.get().is_some_and(|v| v.is_empty()) as u8
    }

    /// `saveSpecEntries decls`: the SCC's specialization entries, recorded (and traced) for the
    /// declarations with a parameter that causes specialization.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.saveSpecEntries", boxed)]
    pub fn save_spec_entries(m: &mut CompilerM<'_>, decls: LArray<Decl>) -> Res<()> {
        use lean_types::lean::environment::{EnvExtensionApi, PersistentEnvExtensionApi};
        let n = decls.len();
        let already: LArray<lean_types::Boxed<bool>> =
            (0..n).map(|_| lean_types::Boxed::new(false)).collect();
        let entries = compute_spec_entries(m, decls, paps::save_auto().into_obj(), &already)?;
        let c_info = crate::compiler::lcnf::simp::cls(&["Compiler", "specialize", "info"]);
        for entry in entries.iter() {
            if !entry.params_info().iter().any(causes_specialization) {
                continue;
            }
            if crate::compiler::lcnf::simp::tracing(m, &c_info) {
                let msg = crate::m!(
                    entry.decl_name().clone(),
                    " ",
                    params_info_msg(entry.params_info())
                );
                crate::compiler::lcnf::simp::add_trace(m, &c_info, msg)?;
            }
            let ext = <PersistentEnvExtension<Obj, SpecEntry, Obj> as Value>::cast_ref(
                crate::lean_globals::lean::compiler::lcnf::spec_info::SPEC_EXTENSION.get(),
            )
            .clone();
            let async_mode = ext.to_env_extension().async_mode().clone();
            let entry = entry.clone();
            m.inner_mut().modify_env(|env| {
                crate::env::typed::persistent_ext_add_entry(
                    ext,
                    env,
                    entry,
                    &async_mode,
                    Name::anonymous(),
                    lean_types::lean::environment::WriteLog::missing(),
                )
            });
        }
        Ok(())
    }

    /// `toMessageData (paramsInfo : Array SpecParamInfo)`: `MessageData.ofList` of each one's.
    fn params_info_msg(infos: &LArray<SpecParamInfo>) -> MessageData {
        let msgs: Vec<MessageData> = infos.iter().map(spec_param_info_msg).collect();
        let list = msgs
            .into_iter()
            .rev()
            .fold(List::nil(), |t, h| List::cons(h, t));
        crate::core::rt::message::of_list(list)
    }

    /// `getSpecEntryCore? env declName`: `findExtEntry? env specExtension declName findAtSorted?
    /// (·.2.specInfo.find?)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getSpecEntryCore?")]
    pub fn get_spec_entry_core_q(
        env: LeanEnvironment,
        decl_name: Name,
    ) -> lean_types::Option<SpecEntry> {
        let ext = <PersistentEnvExtension<Obj, SpecEntry, Obj> as Value>::cast_ref(
            crate::lean_globals::lean::compiler::lcnf::spec_info::SPEC_EXTENSION.get(),
        );
        // `Inhabited (List SpecEntry × SpecState)`: its default, `([], {})`.
        let dflt = lean_types::Prod::new(
            List::<SpecEntry>::nil().into_obj(),
            SpecState::mk(SpecMap::empty().into_obj()).into_obj(),
        );
        let inst = lean_types::init::prelude::Inhabited::<Obj>::from_obj(dflt.into_obj());
        // The transient `(·.2.specInfo.find?)`: its Lean values arrive as arguments.
        let find_in_state = lean_obj::closure::Closure::from_fn_with(vec![], 2, |_, mut args| {
            let n = Name::from_obj(args.pop().expect("a name"));
            let st = lean_types::Prod::<Obj, SpecState>::from_obj(args.pop().expect("a state"));
            let m = SpecMap::cast_ref(st.snd().spec_info());
            lean_types::Option::from_option(m.find(&n).cloned()).into_obj()
        });
        crate::compiler::lcnf::basic_ports::entries::find_ext_entry_q_as::<
            Obj,
            Obj,
            SpecEntry,
            SpecEntry,
        >(
            inst,
            env,
            ext,
            decl_name,
            paps::find_at_sorted().into_obj(),
            find_in_state.into_obj(),
        )
    }

    /// `getSpecEntry? declName`: `return getSpecEntryCore? (← getEnv) declName` through the
    /// caller's `Monad` and `MonadEnv`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getSpecEntry?", erased = [0], red_arg(x1, x2, x3))]
    pub fn get_spec_entry_q(
        mon: lean_types::init::prelude::Monad<Obj>,
        menv: lean_types::lean::environment::MonadEnv<Obj>,
        decl_name: Name,
    ) -> Obj {
        bind_env(mon, menv, |pure| {
            paps::get_spec_entry_k(decl_name.into_obj(), pure)
        })
    }

    /// `isSpecCandidate declName`: `return (getSpecEntryCore? (← getEnv) declName).isSome`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isSpecCandidate", erased = [0], red_arg(x1, x2, x3))]
    pub fn is_spec_candidate(
        mon: lean_types::init::prelude::Monad<Obj>,
        menv: lean_types::lean::environment::MonadEnv<Obj>,
        decl_name: Name,
    ) -> Obj {
        bind_env(mon, menv, |pure| {
            paps::is_spec_candidate_k(decl_name.into_obj(), pure)
        })
    }

    /// `do let env ← getEnv; k env` through the dictionaries, `k` built over `pure`.
    fn bind_env(
        mon: lean_types::init::prelude::Monad<Obj>,
        menv: lean_types::lean::environment::MonadEnv<Obj>,
        k: impl FnOnce(Obj) -> lean_obj::closure::Closure,
    ) -> Obj {
        use lean_types::init::prelude::{ApplicativeApi, BindApi, MonadApi, PureApi};
        use lean_types::lean::environment::MonadEnvApi;
        let pure = mon.to_applicative().to_pure().pure().clone();
        let bind = mon.to_bind().bind().clone();
        let get_env = menv.get_env().clone();
        lean_obj::closure::Closure::from_obj(bind).apply(vec![
            Obj::boxed(0),
            Obj::boxed(0),
            get_env,
            k(pure).into_obj(),
        ])
    }

    /// `getSpecEntry?._lam_0 declName pure env`: `pure (getSpecEntryCore? env declName)`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.getSpecEntry?._redArg._lam_0")]
    pub fn get_spec_entry_lam_0(decl_name: Obj, pure: Obj, env: Obj) -> Obj {
        let r = get_spec_entry_core_q(LeanEnvironment::from_obj(env), Name::from_obj(decl_name));
        lean_obj::closure::Closure::from_obj(pure).apply(vec![Obj::boxed(0), r.into_obj()])
    }

    /// `isSpecCandidate._lam_0 declName pure env`: `pure (getSpecEntryCore? env declName).isSome`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.isSpecCandidate._redArg._lam_0")]
    pub fn is_spec_candidate_lam_0(decl_name: Obj, pure: Obj, env: Obj) -> Obj {
        let r = get_spec_entry_core_q(LeanEnvironment::from_obj(env), Name::from_obj(decl_name));
        let b = Obj::boxed(r.get().is_some() as usize);
        lean_obj::closure::Closure::from_obj(pure).apply(vec![Obj::boxed(0), b])
    }

    /// `instToMessageDataSpecParamInfo` (a closed term: its function).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instToMessageDataSpecParamInfo",
        module = "Lean.Compiler.LCNF.SpecInfo"
    )]
    pub fn inst_to_message_data_spec_param_info() -> Obj {
        crate::compiler::closed!(Obj, paps::spec_param_info_msg().into_obj())
    }

    /// `instToMessageDataSpecParamInfo._lam_0 info` (the export: untyped).
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instToMessageDataSpecParamInfo._lam_0", boxed)]
    pub fn spec_param_info_msg_lam(i: &Obj) -> Obj {
        spec_param_info_msg(SpecParamInfo::cast_ref(i)).into_obj()
    }

    /// `instToMessageDataSpecParamInfo._lam_0 info`: one letter per kind.
    pub fn spec_param_info_msg(i: &SpecParamInfo) -> MessageData {
        use crate::core::rt::message::of_str;
        match info_of(i) {
            Info::FixedInst(false) => crate::compiler::closed!(MessageData, of_str("I")),
            Info::FixedInst(true) => crate::compiler::closed!(MessageData, of_str("W")),
            Info::FixedHO => crate::compiler::closed!(MessageData, of_str("H")),
            Info::FixedNeutral => crate::compiler::closed!(MessageData, of_str("N")),
            Info::User => crate::compiler::closed!(MessageData, of_str("U")),
            Info::Other => crate::compiler::closed!(MessageData, of_str("O")),
        }
    }

    /// `instToMessageDataSpecEntry` (a closed term: its function over the parameters' instance).
    #[lean_obj::lean_export(
        "Lean.Compiler.LCNF.instToMessageDataSpecEntry",
        module = "Lean.Compiler.LCNF.SpecInfo"
    )]
    pub fn inst_to_message_data_spec_entry() -> Obj {
        crate::compiler::closed!(
            Obj,
            paps::spec_entry_msg(inst_to_message_data_spec_param_info()).into_obj()
        )
    }

    /// `instToMessageDataSpecEntry._lam_1 inst e`:
    /// `m!"{declName}, alreadySpecialized? {alreadySpecialized}, info: {paramsInfo}"`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.instToMessageDataSpecEntry._lam_1")]
    pub fn spec_entry_msg_lam(inst: Obj, e: Obj) -> Obj {
        spec_entry_msg(inst, SpecEntry::from_obj(e)).into_obj()
    }

    /// `instToMessageDataSpecEntry._lam_1 inst e`, typed.
    pub fn spec_entry_msg(inst: Obj, e: SpecEntry) -> MessageData {
        use crate::core::rt::message::{of_name, of_str, of_text};
        let flag = if e.already_specialized() {
            "true"
        } else {
            "false"
        };
        let f = lean_obj::closure::Closure::from_obj(inst);
        let msgs: Vec<MessageData> = e
            .params_info()
            .iter()
            .map(|i| MessageData::from_obj(f.apply(vec![i.clone().into_obj()])))
            .collect();
        let list = msgs
            .into_iter()
            .rev()
            .fold(List::nil(), |t, h| List::cons(h, t));
        let c = MessageData::compose;
        let m = c(
            of_name(e.decl_name()),
            crate::compiler::closed!(MessageData, of_str(", alreadySpecialized? ")),
        );
        let m = c(m, of_text(flag));
        let m = c(m, crate::compiler::closed!(MessageData, of_str(", info: ")));
        c(m, crate::core::rt::message::of_list(list))
    }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "spec_info/derived.rs"]
pub mod derived;
