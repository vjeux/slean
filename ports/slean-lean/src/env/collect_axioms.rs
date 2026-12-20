//! Lean/Util/CollectAxioms.lean: the axioms a constant depends on (`CollectAxioms.collect`,
//! `collectAndGet`), with the pre-computed entries of imported declarations
//! (`ExportedAxiomsState.find?`). The state (`seen`, `axioms`) is Lean's maps, updated as Lean's
//! code updates them; `collectAxioms` itself (generic over the monad) and the extension's export
//! function stay Lean's and call these.

use crate::data::vocab::declaration as decl;
use crate::env::environment::get_module_idx_for_q;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView, InductiveValApi};
use lean_types::lean::environment::PersistentEnvExtensionDescrCoreApi as _;
use lean_types::lean::environment::{KernelEnvironment, LeanEnvironment, LeanEnvironmentApi};
use lean_types::lean::util::collect_axioms::{State, StateApi};
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{Prod, ProdApi};
use slean_rt::containers::name::quick_cmp;
use slean_rt::containers::{TreeMapExt, TreeSetExt};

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
        for c in crate::data::util::fold_consts::get_used_constants(e.clone()).iter() {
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
            crate::env::environment::kernel_find_q(self.kenv.clone(), c.clone())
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
            if crate::data::data::name::lt(a, b) {
                std::cmp::Ordering::Less
            } else if crate::data::data::name::lt(b, a) {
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
    let unresolved = s.unresolved().clone();
    let index = s.index().clone();
    let stack = s.stack().clone();
    let lowlink = s.lowlink().clone();
    drop(s);
    let r = f(&mut m);
    (
        r,
        State::mk(
            m.seen.into_obj(),
            m.axioms,
            unresolved,
            index,
            stack,
            lowlink,
        ),
    )
}

/// Collect all axioms transitively used by `c` in `env` (with `setExporting false`).
pub fn collect_axioms_in_env(env: &LeanEnvironment, c: &Name) -> LArray<Name> {
    let env2 = crate::env::environment::set_exporting(env.clone(), false);
    let init = State::mk(
        Seen::empty().into_obj(),
        NameSet::empty(),
        NameSet::empty(),
        TreeMap::<Name, lean_obj::Nat>::empty().into_obj(),
        LArray::new(),
        lean_obj::Nat::small(0),
    );
    let none_find = Closure::from_fn(2, |_| LOption::<LArray<Name>>::none().into_obj());
    let (axs, _) = run(none_find.into_obj(), &env2, init, |m| {
        m.collect(c);
        m.seen.get(quick_cmp, c).cloned()
    });
    axs.unwrap_or_else(LArray::new)
}

/// `CollectAxioms.collect c` (v4.38: `ReaderT Context (StateM State)`).
#[lean_obj::lean_export("_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.collect", boxed)]
pub fn collect(c: Name, ctx: &Obj, s: State) -> Obj {
    let env = LeanEnvironment::cast_ref(ctx.ctor().expect("CollectAxioms.Context").field(0));
    let none_find = Closure::from_fn(2, |_| LOption::<LArray<Name>>::none().into_obj());
    let ((), s) = run(none_find.into_obj(), env, s, |m| m.collect(&c));
    Prod::new(Obj::boxed(0), s).into_obj()
}

/// `CollectAxioms.collectAndGet c` (v4.38: `ReaderT Context (StateM State) CollectedAxioms`).
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.collectAndGet",
    boxed
)]
pub fn collect_and_get(c: Name, ctx: &Obj, s: State) -> Obj {
    use lean_types::lean::util::collect_axioms::{CollectedAxioms, CollectedAxiomsApi as _};
    let env = LeanEnvironment::cast_ref(ctx.ctor().expect("CollectAxioms.Context").field(0));
    let none_find = Closure::from_fn(2, |_| LOption::<LArray<Name>>::none().into_obj());
    let (axs, s) = run(none_find.into_obj(), env, s, |m| {
        m.collect(&c);
        m.seen.get(quick_cmp, &c).cloned()
    });
    let axs = axs.unwrap_or_else(|| {
        crate::data::panic::panic_with_pos(
            LArray::<Name>::new(),
            "Lean.Util.CollectAxioms",
            "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.collectAndGet",
            141,
            41,
            &format!(
                "collectAndGet: '{}' not in seen after collect",
                crate::data::panic::name_str(&c)
            ),
        )
    });
    Prod::new(CollectedAxioms::mk(axs, LArray::new()), s).into_obj()
}

/// `runM env x localOnly` (private, v4.38).
#[lean_obj::lean_export("_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.runM", erased = [0], boxed, red_arg(x1, x2, x3), red_arg_boxed)]
pub fn run_m(env: LeanEnvironment, x: Obj, local_only: bool) -> Obj {
    use lean_types::lean::util::collect_axioms::{State as CState, StateApi as CStateApi};
    use lean_types::{Prod, ProdApi};
    let mut ctx = Obj::new_ctor(0, [env.into_obj()], 1).finish();
    ctx.make_mut()
        .expect("new ctor")
        .set_u8(0, u8::from(local_only));
    let init = CState::mk(
        TreeMap::<Name, Obj>::empty().into_obj(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::empty(),
        lean_types::lean_std::data::tree_set::basic::TreeSet::<Name>::empty(),
        TreeMap::<Name, lean_obj::Nat>::empty().into_obj(),
        LArray::new(),
        lean_obj::Nat::small(0),
    );
    let r = Closure::cast_ref(&x).apply2(ctx, init.into_obj());
    Prod::<Obj, Obj>::from_obj(r).fst().clone()
}

/// `collectAxioms constName onUnresolved` (v4.38).
pub mod generic {
    use super::*;
    use lean_types::init::prelude::{ApplicativeApi, BindApi, Monad, MonadApi, PureApi};
    use lean_types::lean::environment::{MonadEnv, MonadEnvApi};

    /// `collectAxioms constName onUnresolved`.
    #[allow(clippy::too_many_arguments)]
    #[lean_obj::lean_export("Lean.collectAxioms", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6, x7), red_arg_boxed, repr(x7 = u8))]
    pub fn collect_axioms(
        inst_monad: Monad<Obj>,
        inst_env: MonadEnv<Obj>,
        _inst_log: lean_types::lean::log::MonadLog<Obj>,
        _inst_opts: lean_types::lean::data::options::MonadOptions<Obj>,
        _inst_lift: Obj,
        c: Name,
        _on_unresolved: lean_types::lean::util::collect_axioms::OnUnresolved,
    ) -> Obj {
        let pure = inst_monad.to_applicative().to_pure().pure().clone();
        let k = Closure::from_fn_local(1, move |mut args| {
            let env = LeanEnvironment::from_obj(args.pop().expect("env"));
            let axs = collect_axioms_in_env(&env, &c);
            Closure::cast_ref(&pure).apply2(Obj::boxed(0), axs.into_obj())
        });
        Closure::cast_ref(inst_monad.to_bind().bind()).apply4(
            Obj::boxed(0),
            Obj::boxed(0),
            inst_env.get_env().clone(),
            k.into_obj(),
        )
    }
}

/// `CollectAxioms.insertArray s axs` (private): the compiled entry.
#[lean_obj::lean_export(
    "_private.Lean.Util.CollectAxioms.0.Lean.CollectAxioms.insertArray",
    boxed
)]
pub fn insert_array_e(s: NameSet, axs: &LArray<Name>) -> NameSet {
    insert_array(s, axs)
}

/// This module's closed constants (spec 016).
pub mod lean_consts {
    #[lean_obj::lean_export(
        "Lean.CollectAxioms.instInhabitedOnUnresolved",
        module = "Lean.Util.CollectAxioms"
    )]
    pub fn c_l_lean_collectaxioms_instinhabitedonunresolved() -> u8 {
        0u8
    }
    #[lean_obj::lean_export(
        "Lean.CollectAxioms.instInhabitedOnUnresolved.default",
        module = "Lean.Util.CollectAxioms"
    )]
    pub fn c_l_lean_collectaxioms_instinhabitedonunresolved_default() -> u8 {
        0u8
    }
}
