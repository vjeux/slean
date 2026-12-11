//! Lean/Util/CollectAxioms.lean: the axioms a constant depends on (`CollectAxioms.collect`,
//! `collectAndGet`), with the pre-computed entries of imported declarations
//! (`ExportedAxiomsState.find?`). The state (`seen`, `axioms`) is Lean's maps, updated as Lean's
//! code updates them; `collectAxioms` itself (generic over the monad) and the extension's export
//! function stay Lean's and call these.

use crate::environment::get_module_idx_for_q;
use lean_containers::name::quick_cmp;
use lean_containers::{TreeMapExt, TreeSetExt};
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView, InductiveValApi};
use lean_types::lean::environment::{KernelEnvironment, LeanEnvironment, LeanEnvironmentApi};
use lean_types::lean::util::collect_axioms::{
    ExportedAxiomsState, ExportedAxiomsStateApi, State, StateApi,
};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use slean_data::vocab::declaration as decl;

type LOption<T> = lean_types::Option<T>;
type Seen = TreeMap<Name, LArray<Name>>;
type NameSet = TreeSet<Name>;

/// `CollectAxioms.insertArray s axs`.
fn insert_array(s: NameSet, axs: &LArray<Name>) -> NameSet {
    axs.iter()
        .fold(s, |acc, ax| acc.insert(quick_cmp, ax.clone()))
}

struct M<'a> {
    ext_find: &'a Closure,
    env: &'a LeanEnvironment,
    kenv: &'a KernelEnvironment,
    seen: Seen,
    axioms: NameSet,
}

impl M<'_> {
    fn collect_expr(&mut self, e: &lean_types::lean::expr::Expr) {
        for c in slean_data::util::fold_consts::get_used_constants(e.clone()).iter() {
            self.collect(c);
        }
    }
    /// `CollectAxioms.collect extFind? c`.
    fn collect(&mut self, c: &Name) {
        let found: LOption<LArray<Name>> = LOption::from_obj(
            self.ext_find
                .apply2(self.env.clone().into_obj(), c.clone().into_obj()),
        );
        if let Some(axs) = found.get() {
            self.axioms = insert_array(std::mem::replace(&mut self.axioms, NameSet::empty()), axs);
            self.seen = std::mem::replace(&mut self.seen, Seen::empty()).insert(
                quick_cmp,
                c.clone(),
                axs.clone(),
            );
            return;
        }
        if let Some(axs) = self.seen.get(quick_cmp, c).cloned() {
            self.axioms = insert_array(std::mem::replace(&mut self.axioms, NameSet::empty()), &axs);
            return;
        }
        let saved = std::mem::replace(&mut self.axioms, NameSet::empty());
        self.seen = std::mem::replace(&mut self.seen, Seen::empty()).insert(
            quick_cmp,
            c.clone(),
            LArray::from_vec(Vec::new()),
        );
        let info: Option<ConstantInfo> =
            crate::environment::kernel_find_q(self.kenv.clone(), c.clone())
                .get()
                .cloned();
        if let Some(info) = info {
            match info.view() {
                ConstantInfoView::AxiomInfo { .. } => {
                    self.axioms = std::mem::replace(&mut self.axioms, NameSet::empty())
                        .insert(quick_cmp, c.clone());
                    self.collect_expr(&decl::ci_type(&info));
                }
                ConstantInfoView::DefnInfo { .. }
                | ConstantInfoView::ThmInfo { .. }
                | ConstantInfoView::OpaqueInfo { .. } => {
                    self.collect_expr(&decl::ci_type(&info));
                    if let Some(v) = decl::value_q(info.clone(), true).get() {
                        self.collect_expr(v);
                    }
                }
                ConstantInfoView::QuotInfo { .. } => {}
                ConstantInfoView::CtorInfo { .. } | ConstantInfoView::RecInfo { .. } => {
                    self.collect_expr(&decl::ci_type(&info));
                }
                ConstantInfoView::InductInfo { val } => {
                    self.collect_expr(&decl::ci_type(&info));
                    for ctor in val.ctors().iter() {
                        self.collect(ctor);
                    }
                }
                _ => {}
            }
        }
        let mut result: Vec<Name> = self.axioms.foldl(Vec::new(), |mut v, n| {
            v.push(n.clone());
            v
        });
        result.sort_by(|a, b| {
            if slean_data::data::name::lt(a, b) {
                std::cmp::Ordering::Less
            } else if slean_data::data::name::lt(b, a) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
        let result = LArray::from_vec(result);
        self.seen = std::mem::replace(&mut self.seen, Seen::empty()).insert(
            quick_cmp,
            c.clone(),
            result.clone(),
        );
        self.axioms = insert_array(saved, &result);
    }
}

fn run<R>(
    ext_find: Obj,
    env: &LeanEnvironment,
    s: State,
    f: impl FnOnce(&mut M<'_>) -> R,
) -> (R, State) {
    let ext_find = Closure::from_obj(ext_find);
    let kenv = env.checked().get().clone();
    let mut m = M {
        ext_find: &ext_find,
        env,
        kenv: &kenv,
        seen: Seen::from_obj(s.seen().clone()),
        axioms: s.axioms().clone(),
    };
    drop(s);
    let r = f(&mut m);
    (r, State::mk(m.seen.into_obj(), m.axioms))
}

/// `CollectAxioms.collect extFind? c` (in `ReaderT Environment (StateM State)`).
pub fn collect(ext_find: Obj, c: Name, env: &LeanEnvironment, s: State) -> Obj {
    let ((), s) = run(ext_find, env, s, |m| m.collect(&c));
    Prod::new(Obj::boxed(0), s).into_obj()
}
/// `CollectAxioms.collectAndGet extFind? c`; a name missing from `seen` afterwards panics as the
/// original does.
pub fn collect_and_get(ext_find: Obj, c: Name, env: &LeanEnvironment, s: State) -> Obj {
    let (axs, s) = run(ext_find.clone(), env, s, |m| {
        m.collect(&c);
        m.seen.get(quick_cmp, &c).cloned()
    });
    match axs {
        Some(axs) => Prod::new(axs, s).into_obj(),
        None => {
            crate::exports::lean_util_collectaxioms::originals::collect_and_get(ext_find, c, env, s)
        }
    }
}
/// `ExportedAxiomsState.find? s env c`: a binary search in the module's sorted entries.
pub fn exported_find_q(
    s: &ExportedAxiomsState,
    env: &LeanEnvironment,
    c: Name,
) -> LOption<LArray<Name>> {
    let c = &c;
    let Some(idx) = get_module_idx_for_q(env, c)
        .get()
        .and_then(|i| i.to_u64())
        .map(|i| i as usize)
    else {
        return LOption::none();
    };
    let Some(entries) = s.imported_module_entries().get(idx) else {
        return LOption::none();
    };
    // `binSearch (c, #[]) (Name.quickLt ·.1 ·.1)`.
    let entries: &LArray<Prod<Name, LArray<Name>>> = LArray::cast_ref(entries.as_obj());
    let (mut lo, mut hi) = (0usize, entries.len());
    while lo < hi {
        let mid = (lo + hi) / 2;
        let e = entries.get(mid).expect("in bounds");
        match quick_cmp(e.fst(), c) {
            std::cmp::Ordering::Less => lo = mid + 1,
            std::cmp::Ordering::Greater => hi = mid,
            std::cmp::Ordering::Equal => return LOption::some(e.snd().clone()),
        }
    }
    LOption::none()
}

/// `runM env x` (private): `x` run with the environment and an empty state, its value.
pub fn run_m(env: LeanEnvironment, x: Obj) -> Obj {
    use lean_types::lean::util::collect_axioms::{State as CState, StateApi as CStateApi};
    use lean_types::{Prod, ProdApi};
    let init = CState::mk(
        TreeMap::<Name, Obj>::empty().into_obj(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::empty(),
    );
    let r = Closure::cast_ref(&x).apply2(env.into_obj(), init.into_obj());
    Prod::<Obj, Obj>::from_obj(r).fst().clone()
}

/// `collectAxioms constName` (over the caller's `Monad`/`MonadEnv`), as the compiled code builds
/// it: `getEnv >>= fun env => pure (runM (env.setExporting false) (collectAndGet find? c))` with
/// `find?` the imported entries of `exportedAxiomsExt`.
pub mod generic {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Inhabited, Monad, MonadApi, PureApi};
    use lean_types::lean::environment::{AsyncMode, AsyncModeApi, MonadEnv, MonadEnvApi};

    lean_obj::global! {
        /// `exportedAxiomsExt` (private).
        pub static EXPORTED_AXIOMS_EXT: Obj = "l___private_Lean_Util_CollectAxioms_0__Lean_exportedAxiomsExt";
        /// `instInhabitedExportedAxiomsState` (private).
        pub static INST_INHABITED_STATE: Obj = "l___private_Lean_Util_CollectAxioms_0__Lean_instInhabitedExportedAxiomsState";
    }
    lean_obj::import! {
        pap fn find_q_pap(s: Obj) -> Closure = "l___private_Lean_Util_CollectAxioms_0__Lean_ExportedAxiomsState_find_x3f___boxed" / 3;
        pap fn collect_and_get_pap(find: Obj, c: Obj) -> Closure = "l___private_Lean_Util_CollectAxioms_0__Lean_CollectAxioms_collectAndGet___boxed" / 4;
        pap fn collect_lam_0_pap(inh: Obj, c: Obj, pure: Obj) -> Closure = "l_Lean_collectAxioms___redArg___lam__0" / 4;
    }

    /// `collectAxioms constName`.
    pub fn collect_axioms(inst_monad: Monad<Obj>, inst_env: MonadEnv<Obj>, c: Name) -> Obj {
        let pure = inst_monad.to_applicative().to_pure().pure().clone();
        let k = collect_lam_0_pap(INST_INHABITED_STATE.get().clone(), c.into_obj(), pure);
        Closure::cast_ref(inst_monad.to_bind().bind()).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_env.get_env().clone(),
            k.into_obj(),
        )
    }

    /// `collectAxioms`' continuation over the environment.
    pub fn collect_lam_0(inh: Obj, c: Obj, pure: Obj, env: Obj) -> Obj {
        let env = LeanEnvironment::from_obj(env);
        let env2 = crate::environment::set_exporting(env.clone(), false);
        let ext = lean_types::lean::environment::PersistentEnvExtension::<Obj, Obj, Obj>::cast_ref(
            EXPORTED_AXIOMS_EXT.get(),
        );
        let st = crate::environment::persistent_get_state(
            Inhabited::<Obj>::from_obj(inh),
            ext,
            env,
            &AsyncMode::main_only(),
            Name::anonymous(),
            false,
        );
        let find = find_q_pap(st);
        let act = collect_and_get_pap(find.into_obj(), c);
        let r = run_m(env2, act.into_obj());
        Closure::cast_ref(&pure).apply2(Obj::boxed(0), r)
    }
}

/// `CollectAxioms.insertArray s axs` (private): the compiled entry.
pub fn insert_array_e(s: NameSet, axs: &LArray<Name>) -> NameSet {
    insert_array(s, axs)
}
