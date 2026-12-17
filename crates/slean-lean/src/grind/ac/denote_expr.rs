//! Port of Lean v4.36.0's `Lean.Meta.Tactic.Grind.AC.DenoteExpr`
//! (Lean/Meta/Tactic/Grind/AC/DenoteExpr.lean): the expressions an AC sequence, expression or
//! (dis)equality constraint denotes, at any monad with `MonadGetStruct` (its `getStruct` action is
//! the dictionary), with the binds compiled Lean runs: each `(← getStruct)` a bind of its own.

use lean_obj::closure::Closure;
use lean_obj::{Nat, Obj, Value};
use lean_types::init::grind::ac::{Expr as AcExpr, ExprView as AcExprView, Seq, SeqView};
use lean_types::init::prelude::{Monad, Name};
use lean_types::lean::expr::Expr;
use lean_types::lean::meta::tactic::grind::ac::types::{
    DiseqCnstr, DiseqCnstrApi, EqCnstr, EqCnstrApi, Struct, StructApi,
};
use lean_types::lean::meta::tactic::grind::ac::util::MonadGetStruct;
use lean_types::prelude::*;

lean_obj::import! {
    // `outOfBounds` and `PersistentArray.get!` (`vars[x]!` with `instInhabitedExpr`).
    fn out_of_bounds(inh: &Obj) -> Expr = "l_outOfBounds___redArg"(inh);
    fn pa_get_bang(inh: &Obj, pa: &Obj, i: &Obj) -> Expr = "l_Lean_PersistentArray_get_x21___redArg"(inh, pa, i);
}

lean_obj::global! {
    /// `instInhabitedExpr`.
    pub static INST_INHABITED_EXPR: Obj = "l_Lean_instInhabitedExpr";
}

crate::name! {
    N_EQ = "Eq",
    N_NE = "Ne",
}

/// `s.vars[x]!`.
fn var(s: &Struct, x: &Nat) -> Expr {
    vars_get_bang(s.vars(), x)
}

/// `vars[x]!` over a `PersistentArray Expr` (`instInhabitedExpr`; `outOfBounds`' panic past the
/// end), shared by the solvers' variable lookups.
pub(crate) fn vars_get_bang(vars: &Obj, x: &Nat) -> Expr {
    use lean_types::lean::data::persistent_array::{PersistentArray, PersistentArrayApi};
    let size = PersistentArray::<Obj>::cast_ref(vars).size();
    if x < size {
        pa_get_bang(INST_INHABITED_EXPR.get(), vars, &x.clone().into_obj())
    } else {
        out_of_bounds(INST_INHABITED_EXPR.get())
    }
}

fn pure(m: &Monad<Obj>, a: Obj) -> Obj {
    Closure::from_obj(m.to_applicative().to_pure().pure().clone()).apply(vec![Obj::boxed(0), a])
}

fn bind(m: &Monad<Obj>, x: Obj, k: Closure) -> Obj {
    Closure::from_obj(m.to_bind().bind().clone()).apply(vec![
        Obj::boxed(0),
        Obj::boxed(0),
        x,
        k.into_obj(),
    ])
}

fn monad(o: &Obj) -> Monad<Obj> {
    Monad::from_obj(o.clone())
}

/// `pure (← getStruct).vars[x]!`.
fn denote_var(m: &Monad<Obj>, get_struct: &Obj, x: &Nat) -> Obj {
    let k = Closure::from_fn_with(
        vec![m.clone().into_obj(), x.clone().into_obj()],
        1,
        |c, mut args| {
            let s = Struct::from_obj(args.pop().expect("one argument"));
            pure(&monad(&c[0]), var(&s, Nat::cast_ref(&c[1])).into_obj())
        },
    );
    bind(m, get_struct.clone(), k)
}

/// `AC.Seq.denoteExpr s`: `vars[x]` for `.var x`, `op vars[x] (denoteExpr s)` for `.cons x s`.
#[lean_obj::lean_export("Lean.Grind.AC.Seq.denoteExpr", erased = [0], red_arg(x1, x2, x3))]
pub fn seq_denote_expr(m: Monad<Obj>, get_struct: MonadGetStruct<Obj>, s: Seq) -> Obj {
    seq_denote(m, get_struct.into_obj(), s)
}

fn seq_denote(m: Monad<Obj>, get_struct: Obj, s: Seq) -> Obj {
    match s.view() {
        SeqView::Var { x } => denote_var(&m, &get_struct, x),
        SeqView::Cons { x, s } => {
            let caps = vec![
                m.clone().into_obj(),
                get_struct.clone(),
                x.clone().into_obj(),
                s.clone().into_obj(),
            ];
            let k1 = Closure::from_fn_with(caps, 1, |c, mut args| {
                let s1 = args.pop().expect("one argument");
                let caps = vec![c[0].clone(), c[1].clone(), c[2].clone(), c[3].clone(), s1];
                let k2 = Closure::from_fn_with(caps, 1, |c, mut args| {
                    let s2 = args.pop().expect("one argument");
                    let caps = vec![c[0].clone(), c[4].clone(), s2, c[2].clone()];
                    let k3 = Closure::from_fn_with(caps, 1, |c, mut args| {
                        let d = Expr::from_obj(args.pop().expect("one argument"));
                        let (s1, s2) = (Struct::cast_ref(&c[1]), Struct::cast_ref(&c[2]));
                        let v = var(s2, Nat::cast_ref(&c[3]));
                        let e = crate::data::vocab::expr::mk_app_b(s1.op().clone(), v, d);
                        pure(&monad(&c[0]), e.into_obj())
                    });
                    let rest = seq_denote(monad(&c[0]), c[1].clone(), Seq::from_obj(c[3].clone()));
                    bind(&monad(&c[0]), rest, k3)
                });
                bind(&monad(&c[0]), c[1].clone(), k2)
            });
            bind(&m, get_struct, k1)
        }
    }
}

/// `AC.Expr.denoteExpr e`: `vars[x]` for `.var x`, `op (denoteExpr lhs) (denoteExpr rhs)`.
#[lean_obj::lean_export("Lean.Grind.AC.Expr.denoteExpr", erased = [0], red_arg(x1, x2, x3))]
pub fn expr_denote_expr(m: Monad<Obj>, get_struct: MonadGetStruct<Obj>, e: AcExpr) -> Obj {
    expr_denote(m, get_struct.into_obj(), e)
}

fn expr_denote(m: Monad<Obj>, get_struct: Obj, e: AcExpr) -> Obj {
    match e.view() {
        AcExprView::Var { x } => denote_var(&m, &get_struct, x),
        AcExprView::Op { lhs, rhs } => {
            let caps = vec![
                m.clone().into_obj(),
                get_struct.clone(),
                lhs.clone().into_obj(),
                rhs.clone().into_obj(),
            ];
            let k1 = Closure::from_fn_with(caps, 1, |c, mut args| {
                let st = args.pop().expect("one argument");
                let caps = vec![c[0].clone(), c[1].clone(), c[3].clone(), st];
                let k2 = Closure::from_fn_with(caps, 1, |c, mut args| {
                    let l = args.pop().expect("one argument");
                    let caps = vec![c[0].clone(), c[3].clone(), l];
                    let k3 = Closure::from_fn_with(caps, 1, |c, mut args| {
                        let r = Expr::from_obj(args.pop().expect("one argument"));
                        let st = Struct::cast_ref(&c[1]);
                        let e = crate::data::vocab::expr::mk_app_b(
                            st.op().clone(),
                            Expr::cast_ref(&c[2]).clone(),
                            r,
                        );
                        pure(&monad(&c[0]), e.into_obj())
                    });
                    let rhs =
                        expr_denote(monad(&c[0]), c[1].clone(), AcExpr::from_obj(c[2].clone()));
                    bind(&monad(&c[0]), rhs, k3)
                });
                let lhs = expr_denote(monad(&c[0]), c[1].clone(), AcExpr::from_obj(c[2].clone()));
                bind(&monad(&c[0]), lhs, k2)
            });
            bind(&m, get_struct, k1)
        }
    }
}

/// `mkApp3 (mkConst rel [s.u]) s.type (← lhs.denoteExpr) (← rhs.denoteExpr)` after
/// `let s ← getStruct`.
fn denote_rel(
    m: Monad<Obj>,
    get_struct: Obj,
    rel: &'static lean_obj::LeanLazy<Name>,
    lhs: &Seq,
    rhs: &Seq,
) -> Obj {
    let caps = vec![
        m.clone().into_obj(),
        get_struct.clone(),
        lhs.clone().into_obj(),
        rhs.clone().into_obj(),
    ];
    let k1 = Closure::from_fn_with(caps, 1, move |c, mut args| {
        let s = args.pop().expect("one argument");
        let caps = vec![c[0].clone(), c[1].clone(), c[3].clone(), s];
        let k2 = Closure::from_fn_with(caps, 1, move |c, mut args| {
            let l = args.pop().expect("one argument");
            let caps = vec![c[0].clone(), c[3].clone(), l];
            let k3 = Closure::from_fn_with(caps, 1, move |c, mut args| {
                let r = Expr::from_obj(args.pop().expect("one argument"));
                let s = Struct::cast_ref(&c[1]);
                let f = crate::data::vocab::expr::mk_const(
                    rel.get().clone(),
                    lean_types::List::cons(s.u().clone(), lean_types::List::nil()),
                );
                let e = crate::data::vocab::expr::mk_app3(
                    f,
                    s.r#type().clone(),
                    Expr::cast_ref(&c[2]).clone(),
                    r,
                );
                pure(&monad(&c[0]), e.into_obj())
            });
            let r = seq_denote(monad(&c[0]), c[1].clone(), Seq::from_obj(c[2].clone()));
            bind(&monad(&c[0]), r, k3)
        });
        let l = seq_denote(monad(&c[0]), c[1].clone(), Seq::from_obj(c[2].clone()));
        bind(&monad(&c[0]), l, k2)
    });
    bind(&m, get_struct, k1)
}

/// `EqCnstr.denoteExpr c`: `lhs = rhs` at the structure's type.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.EqCnstr.denoteExpr", erased = [0], red_arg(x1, x2, x3))]
pub fn eq_cnstr_denote_expr(m: Monad<Obj>, get_struct: MonadGetStruct<Obj>, c: EqCnstr) -> Obj {
    denote_rel(m, get_struct.into_obj(), &N_EQ, c.lhs(), c.rhs())
}

/// `DiseqCnstr.denoteExpr c`: `lhs ≠ rhs` at the structure's type.
#[lean_obj::lean_export("Lean.Meta.Grind.AC.DiseqCnstr.denoteExpr", erased = [0], red_arg(x1, x2, x3))]
pub fn diseq_cnstr_denote_expr(
    m: Monad<Obj>,
    get_struct: MonadGetStruct<Obj>,
    c: DiseqCnstr,
) -> Obj {
    denote_rel(m, get_struct.into_obj(), &N_NE, c.lhs(), c.rhs())
}
