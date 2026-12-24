//! Port of Lean v4.37.0's `src/Lean/Util/OccursCheck.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: `occursCheck`, whether an expression mentions a metavariable
//! directly or through assignments and delayed assignments.
use crate::data::monad::Dict;
use crate::data::vocab::metavar_context::{
    get_delayed_mvar_assignment_q, get_expr_mvar_assignment_q,
};
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::Prod;
use lean_types::expr_data::ExprDataApi as _;
use lean_types::init::prelude::{Except, Monad};
use lean_types::lean::expr::{Expr, ExprView, MVarId};
use lean_types::lean::metavar_context::{MetavarContext, MonadMCtx};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;
use slean_init::core_data::init::control::{except, state};
use slean_rt::containers::PersistentHashMapExt as _;
use slean_rt::containers::hash_set::HashSetExt as _;

/// `occursCheck.visit`/`visitMVar`'s walk: `Err(())` once `mvar_id` is found (`throw ()`), the
/// visited expressions an `ExprSet` (structural equality, as Lean's).
struct Walk<'a> {
    mctx: &'a MetavarContext,
    target: &'a MVarId,
    visited: HashSet<Expr>,
}

impl Walk<'_> {
    fn visit_mvar(&mut self, m: &MVarId) -> Result<(), ()> {
        if m == self.target {
            return Err(());
        }
        if let Some(v) = self.mctx.e_assignment().find(m).cloned() {
            return self.visit(&v);
        }
        match self.mctx.d_assignment().find(m).cloned() {
            Some(d) => self.visit_mvar(d.mvar_id_pending()),
            None => Ok(()),
        }
    }

    fn visit(&mut self, e: &Expr) -> Result<(), ()> {
        if !e.has_expr_mvar() || self.visited.contains(e) {
            return Ok(());
        }
        self.visited = std::mem::replace(&mut self.visited, HashSet::empty()).insert(e.clone());
        match e.view() {
            ExprView::Proj { r#struct, .. } => self.visit(r#struct),
            ExprView::ForallE {
                binder_type, body, ..
            }
            | ExprView::Lam {
                binder_type, body, ..
            } => {
                self.visit(binder_type)?;
                self.visit(body)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                self.visit(r#type)?;
                self.visit(value)?;
                self.visit(body)
            }
            ExprView::Mdata { expr, .. } => self.visit(expr),
            ExprView::App { r#fn, arg } => {
                self.visit(r#fn)?;
                self.visit(arg)
            }
            ExprView::Mvar { mvar_id } => self.visit_mvar(mvar_id),
            _ => Ok(()),
        }
    }
}

/// `occursCheck` on the metavariable context it reads: `true` when `e` does not contain `mvarId`.
pub fn occurs_check_core(mctx: &MetavarContext, mvar_id: &MVarId, e: &Expr) -> bool {
    let mut w = Walk {
        mctx,
        target: mvar_id,
        visited: HashSet::empty(),
    };
    w.visit(e).is_ok()
}

/// `occursCheck mvarId e` in a program's monad: `visit e` in `ExceptT Unit (StateT ExprSet m)`, each assignment read when the
/// walk comes to it. (slean's own code asks [`occurs_check_core`].)
#[lean_obj::lean_export("Lean.occursCheck", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn occurs_check(inst: Monad<Obj>, mctx_inst: MonadMCtx<Obj>, mvar_id: MVarId, e: Expr) -> Obj {
    if !e.has_expr_mvar() {
        return Dict::new(&inst).pure(Obj::boxed(1));
    }
    let caps = vec![
        inst.as_obj().clone(),
        mctx_inst.into_obj(),
        mvar_id.into_obj(),
    ];
    let walk = Closure::from_obj(visit(&caps, e.into_obj()));
    let x = walk.into_apply1(HashSet::<Expr>::empty().into_obj());
    Dict::new(&inst).bind_with(x, vec![inst.as_obj().clone()], |c, r| {
        let r = Prod::<Obj, Obj>::cast_ref(&r)
            .fst()
            .ctor()
            .expect("Except")
            .tag();
        // (`Except.error` is constructor 0: `throw ()` where the metavariable is found)
        Dict::of(&c[0]).pure(Obj::boxed(r as usize))
    })
}

/// `Monad (ExceptT Unit (StateT ExprSet m))`, and its dictionary.
fn walk_instance(inst: &Obj) -> Monad<Obj> {
    except::inst_monad(state::inst_monad(Monad::from_obj(inst.clone())))
}
fn walk_monad(inst: &Obj) -> Dict {
    Dict::new(&walk_instance(inst))
}

/// `x : StateT ExprSet m α` in `ExceptT Unit (StateT ExprSet m)`.
fn in_state(inst: &Obj, x: Obj) -> Obj {
    except::lift(state::inst_monad(Monad::from_obj(inst.clone())), x)
}

/// `x : m α` in `ExceptT Unit (StateT ExprSet m)`.
fn lifted(inst: &Obj, x: Obj) -> Obj {
    let x = Closure::from_fn_with([inst.clone(), x], 1, |c, mut s| {
        slean_init::system::init::control::state::lift(
            Monad::from_obj(c[0].take()),
            c[1].take(),
            s[0].take(),
        )
    });
    in_state(inst, x.into_obj())
}

/// The state's operations: `get` and `modify f`.
fn state_ops(inst: &Obj) -> lean_types::init::prelude::MonadStateOf<Obj> {
    state::inst_monad_state_of_state_t_of_monad(Monad::from_obj(inst.clone()))
}

/// `visit e` (`caps`: the monad's and `MonadMCtx`'s instances and the metavariable that is looked for).
fn visit(caps: &[Obj], e: Obj) -> Obj {
    let d = walk_monad(&caps[0]);
    if !Expr::cast_ref(&e).has_expr_mvar() {
        return d.pure(Obj::boxed(0));
    }
    let get = in_state(&caps[0], state_ops(&caps[0]).get().clone());
    let with = [caps.to_vec(), vec![e]].concat();
    d.bind_with(get, with, |c, seen| {
        let d = walk_monad(&c[0]);
        if HashSet::<Expr>::cast_ref(&seen).contains(Expr::cast_ref(&c[3])) {
            return d.pure(Obj::boxed(0));
        }
        let insert = Closure::from_fn_with([c[3].clone()], 1, |c, mut args| {
            let seen = HashSet::<Expr>::from_obj(args[0].take());
            let seen = seen.insert(Expr::from_obj(c[0].take()));
            Prod::<Obj, Obj>::new(Obj::boxed(0), seen.into_obj()).into_obj()
        });
        let modify = state_ops(&c[0]).modify_get().clone();
        let modify = Closure::from_obj(modify).into_apply2(Obj::boxed(0), insert.into_obj());
        d.bind_with(in_state(&c[0], modify), c.to_vec(), |c, _| {
            let e = Expr::cast_ref(&c[3]);
            match e.view() {
                ExprView::Mvar { mvar_id } => visit_mvar(&c[..3], mvar_id.clone().into_obj()),
                _ => super::for_each_expr::each_child(&walk_monad(&c[0]), e, &c[..3], visit),
            }
        })
    })
}

/// `visitMVar mvarId'`.
fn visit_mvar(caps: &[Obj], m: Obj) -> Obj {
    if MVarId::cast_ref(&m) == MVarId::cast_ref(&caps[2]) {
        // `throw ()`: `pure (.error ())` in the monad below
        let error = Except::<Obj, Obj>::error(Obj::boxed(0)).into_obj();
        return Dict::new(&state::inst_monad(Monad::from_obj(caps[0].clone()))).pure(error);
    }
    // (`ExceptT Unit (StateT ExprSet m)` has the context by lifting `m`'s: the context itself passes through its `bind`)
    let read = |ask: fn(Monad<Obj>, MonadMCtx<Obj>, MVarId) -> Obj, c: &[Obj], m: &Obj| {
        let get = lifted(&c[0], MonadMCtx::<Obj>::cast_ref(&c[1]).get_m_ctx().clone());
        let mctx = MonadMCtx::mk(get, Obj::boxed(0));
        ask(walk_instance(&c[0]), mctx, MVarId::from_obj(m.clone()))
    };
    let assigned = read(get_expr_mvar_assignment_q, caps, &m);
    let with = [caps.to_vec(), vec![m]].concat();
    walk_monad(&caps[0]).bind_with(assigned, with, move |c, v| {
        if let Some(v) = lean_types::Option::<Obj>::cast_ref(&v).get() {
            return visit(&c[..3], v.clone());
        }
        let delayed = read(get_delayed_mvar_assignment_q, c, &c[3]);
        walk_monad(&c[0]).bind_with(delayed, c[..3].to_vec(), |c, d| {
            type Delayed = lean_types::lean::metavar_context::DelayedMetavarAssignment;
            match lean_types::Option::<Delayed>::cast_ref(&d).get() {
                Some(d) => visit_mvar(c, d.mvar_id_pending().clone().into_obj()),
                None => walk_monad(&c[0]).pure(Obj::boxed(0)),
            }
        })
    })
}
