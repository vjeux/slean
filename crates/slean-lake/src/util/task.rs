//! Port of Lake's `Lake.Util.Task` (`src/lake/Lake/Util/Task.lean`, Copyright Mac Malone,
//! Apache 2.0): `Task`'s and `BaseIOTask`'s `Monad` instances (`map`/`pure`/`bind` over the
//! runtime's tasks, at the default priority, not synchronous) and the `Inhabited` instances of
//! `BaseIOTask` and `OptionIOTask`. Each instance is built as the compiled one is, from closures
//! over this module's exported lambdas.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};

lean_obj::import! {
    /// `Task.map f t prio sync` (lean.h's `lean_task_map`: not kept alive).
    fn task_map_core(f: Obj, t: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_map_core";
    /// `Task.bind x f prio sync` (lean.h's `lean_task_bind`: not kept alive).
    fn task_bind_core(x: Obj, f: Obj, prio: u32, sync: u8, keep_alive: u8) -> Obj = "lean_task_bind_core";
    pap fn function_const_pap(a: Obj, b: Obj, x: Obj) -> Closure = "l_Function_const___boxed" / 4;
    pap fn lam_0_pap() -> Closure = "l_Lake_instMonadTask__lake___lam__0" / 4;
    pap fn lam_1_pap(map: Obj) -> Closure = "l_Lake_instMonadTask__lake___lam__1" / 5;
    pap fn lam_2_pap() -> Closure = "l_Lake_instMonadTask__lake___lam__2" / 2;
    pap fn lam_3_pap(tx: Obj, map: Obj) -> Closure = "l_Lake_instMonadTask__lake___lam__3" / 3;
    pap fn lam_4_pap(map: Obj) -> Closure = "l_Lake_instMonadTask__lake___lam__4" / 5;
    pap fn lam_5_pap() -> Closure = "l_Lake_instMonadTask__lake___lam__5" / 4;
    pap fn lam_6_pap(a: Obj) -> Closure = "l_Lake_instMonadTask__lake___lam__6___boxed" / 2;
    pap fn lam_7_pap(y: Obj, bind: Obj) -> Closure = "l_Lake_instMonadTask__lake___lam__7" / 3;
    pap fn lam_8_pap(bind: Obj) -> Closure = "l_Lake_instMonadTask__lake___lam__8" / 5;
    pap fn lam_9_pap(y: Obj) -> Closure = "l_Lake_instMonadTask__lake___lam__9___boxed" / 2;
    pap fn lam_10_pap() -> Closure = "l_Lake_instMonadTask__lake___lam__10" / 4;
    pap fn aux_1_pap() -> Closure = "l_Lake_instMonadBaseIOTask___aux__1" / 4;
    pap fn aux_3_pap() -> Closure = "l_Lake_instMonadBaseIOTask___aux__3" / 4;
    pap fn aux_5_pap() -> Closure = "l_Lake_instMonadBaseIOTask___aux__5" / 2;
    pap fn aux_7_pap() -> Closure = "l_Lake_instMonadBaseIOTask___aux__7" / 4;
    pap fn aux_7_lam_0_pap(tx: Obj) -> Closure = "l_Lake_instMonadBaseIOTask___aux__7___redArg___lam__0" / 2;
    pap fn aux_9_pap() -> Closure = "l_Lake_instMonadBaseIOTask___aux__9" / 4;
    pap fn aux_11_pap() -> Closure = "l_Lake_instMonadBaseIOTask___aux__11" / 4;
    pap fn aux_13_pap() -> Closure = "l_Lake_instMonadBaseIOTask___aux__13" / 4;
}

fn map(f: Obj, t: Obj) -> Obj {
    task_map_core(f, t, 0, 0, 0)
}

fn bind(x: Obj, f: Obj) -> Obj {
    task_bind_core(x, f, 0, 0, 0)
}

fn pure(a: Obj) -> Obj {
    lean_obj::LTask::pure(a).into_obj()
}

fn app(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

fn e() -> Obj {
    Obj::boxed(0)
}

fn unit() -> Obj {
    Obj::boxed(0)
}

/// `Monad.mk (Applicative.mk (Functor.mk map mapConst) pure seq seqLeft seqRight) bind`.
fn monad(fields: [Obj; 7]) -> Obj {
    let [map, map_const, pure, seq, seq_left, seq_right, bind] = fields;
    let functor = Obj::new_ctor(0, [map, map_const], 0).finish();
    let app = Obj::new_ctor(0, [functor, pure, seq, seq_left, seq_right], 0).finish();
    Obj::new_ctor(0, [app, bind], 0).finish()
}

/// `Lake.instMonadTask` (`map := Task.map`, `pure := Task.pure`, `bind := Task.bind`, the rest
/// `Monad`'s defaults).
#[lean_obj::lean_export("Lake.instMonadTask_lake", module = "Lake.Util.Task")]
pub fn inst_monad_task() -> Obj {
    let m = || lam_0_pap().into_obj();
    monad([
        m(),
        lam_1_pap(m()).into_obj(),
        lam_2_pap().into_obj(),
        lam_4_pap(m()).into_obj(),
        lam_8_pap(lam_5_pap().into_obj()).into_obj(),
        lam_10_pap().into_obj(),
        lam_5_pap().into_obj(),
    ])
}

/// `instMonadTask._lam_0 f t`: `Task.map f t`.
#[lean_obj::lean_export("Lake.instMonadTask_lake._lam_0", erased = [0, 1])]
pub fn lam_0(f: Obj, t: Obj) -> Obj {
    map(f, t)
}

/// `instMonadTask._lam_1 map a t`: `mapConst a t` (`map (Function.const _ a) t`).
#[lean_obj::lean_export("Lake.instMonadTask_lake._lam_1", erased = [1, 2])]
pub fn lam_1(map: Obj, a: Obj, t: Obj) -> Obj {
    app(
        &map,
        vec![e(), e(), function_const_pap(e(), e(), a).into_obj(), t],
    )
}

/// `instMonadTask._lam_2 a`: `Task.pure a`.
#[lean_obj::lean_export("Lake.instMonadTask_lake._lam_2", erased = [0])]
pub fn lam_2(a: Obj) -> Obj {
    pure(a)
}

/// `instMonadTask._lam_3 tx map f`: `map f (tx ())`.
#[lean_obj::lean_export("Lake.instMonadTask_lake._lam_3")]
pub fn lam_3(tx: Obj, map: Obj, f: Obj) -> Obj {
    let x = app(&tx, vec![unit()]);
    app(&map, vec![e(), e(), f, x])
}

/// `instMonadTask._lam_4 map tf tx`: `seq` (`tf.bind fun f => map f (tx ())`).
#[lean_obj::lean_export("Lake.instMonadTask_lake._lam_4", erased = [1, 2])]
pub fn lam_4(map: Obj, tf: Obj, tx: Obj) -> Obj {
    bind(tf, lam_3_pap(tx, map).into_obj())
}

/// `instMonadTask._lam_5 x f`: `Task.bind x f`.
#[lean_obj::lean_export("Lake.instMonadTask_lake._lam_5", erased = [0, 1])]
pub fn lam_5(x: Obj, f: Obj) -> Obj {
    bind(x, f)
}

/// `instMonadTask._lam_6 a _`: `Task.pure a`.
#[lean_obj::lean_export("Lake.instMonadTask_lake._lam_6", boxed)]
pub fn lam_6(a: Obj, _b: &Obj) -> Obj {
    pure(a)
}

/// `instMonadTask._lam_7 y bind a`: `bind (y ()) fun _ => pure a`.
#[lean_obj::lean_export("Lake.instMonadTask_lake._lam_7")]
pub fn lam_7(y: Obj, bind: Obj, a: Obj) -> Obj {
    let k = lam_6_pap(a).into_obj();
    let x = app(&y, vec![unit()]);
    app(&bind, vec![e(), e(), x, k])
}

/// `instMonadTask._lam_8 bind x y`: `seqLeft` (`bind x fun a => bind (y ()) fun _ => pure a`).
#[lean_obj::lean_export("Lake.instMonadTask_lake._lam_8", erased = [1, 2])]
pub fn lam_8(bind: Obj, x: Obj, y: Obj) -> Obj {
    let k = lam_7_pap(y, bind.clone()).into_obj();
    app(&bind, vec![e(), e(), x, k])
}

/// `instMonadTask._lam_9 y _`: `y ()`.
#[lean_obj::lean_export("Lake.instMonadTask_lake._lam_9", boxed)]
pub fn lam_9(y: Obj, _a: &Obj) -> Obj {
    app(&y, vec![unit()])
}

/// `instMonadTask._lam_10 x y`: `seqRight` (`x.bind fun _ => y ()`).
#[lean_obj::lean_export("Lake.instMonadTask_lake._lam_10", erased = [0, 1])]
pub fn lam_10(x: Obj, y: Obj) -> Obj {
    bind(x, lam_9_pap(y).into_obj())
}

/// `Lake.instMonadBaseIOTask` (`inferInstanceAs (Monad Task)`, its fields unfolded).
#[lean_obj::lean_export("Lake.instMonadBaseIOTask", module = "Lake.Util.Task")]
pub fn inst_monad_base_io_task() -> Obj {
    monad([
        aux_1_pap().into_obj(),
        aux_3_pap().into_obj(),
        aux_5_pap().into_obj(),
        aux_7_pap().into_obj(),
        aux_9_pap().into_obj(),
        aux_11_pap().into_obj(),
        aux_13_pap().into_obj(),
    ])
}

/// `instMonadBaseIOTask._aux_1 f t`: `Task.map f t`.
#[lean_obj::lean_export("Lake.instMonadBaseIOTask._aux_1", erased = [0, 1], red_arg(x2, x3))]
pub fn aux_1(f: Obj, t: Obj) -> Obj {
    map(f, t)
}

/// `instMonadBaseIOTask._aux_3 a t`: `Task.map (Function.const _ a) t`.
#[lean_obj::lean_export("Lake.instMonadBaseIOTask._aux_3", erased = [0, 1], red_arg(x2, x3))]
pub fn aux_3(a: Obj, t: Obj) -> Obj {
    map(function_const_pap(e(), e(), a).into_obj(), t)
}

/// `instMonadBaseIOTask._aux_5 a`: `Task.pure a`.
#[lean_obj::lean_export("Lake.instMonadBaseIOTask._aux_5", erased = [0], red_arg(x1))]
pub fn aux_5(a: Obj) -> Obj {
    pure(a)
}

/// `instMonadBaseIOTask._aux_7 tf tx`: `seq` (`tf.bind fun f => (tx ()).map f`).
#[lean_obj::lean_export("Lake.instMonadBaseIOTask._aux_7", erased = [0, 1], red_arg(x2, x3))]
pub fn aux_7(tf: Obj, tx: Obj) -> Obj {
    bind(tf, aux_7_lam_0_pap(tx).into_obj())
}

/// `instMonadBaseIOTask._aux_7._redArg._lam_0 tx f`: `Task.map f (tx ())`.
#[lean_obj::lean_export("Lake.instMonadBaseIOTask._aux_7._redArg._lam_0")]
pub fn aux_7_lam_0(tx: Obj, f: Obj) -> Obj {
    let x = app(&tx, vec![unit()]);
    map(f, x)
}

/// `instMonadBaseIOTask._aux_9 x y`: `seqLeft` (as `instMonadTask`'s).
#[lean_obj::lean_export("Lake.instMonadBaseIOTask._aux_9", erased = [0, 1], red_arg(x2, x3))]
pub fn aux_9(x: Obj, y: Obj) -> Obj {
    let k = lam_7_pap(y, lam_5_pap().into_obj()).into_obj();
    bind(x, k)
}

/// `instMonadBaseIOTask._aux_11 x y`: `seqRight` (`x.bind fun _ => y ()`).
#[lean_obj::lean_export("Lake.instMonadBaseIOTask._aux_11", erased = [0, 1], red_arg(x2, x3))]
pub fn aux_11(x: Obj, y: Obj) -> Obj {
    bind(x, lam_9_pap(y).into_obj())
}

/// `instMonadBaseIOTask._aux_13 x f`: `Task.bind x f`.
#[lean_obj::lean_export("Lake.instMonadBaseIOTask._aux_13", erased = [0, 1], red_arg(x2, x3))]
pub fn aux_13(x: Obj, f: Obj) -> Obj {
    bind(x, f)
}

/// `Lake.instInhabitedBaseIOTask`: `⟨pure default⟩` (`instInhabitedOfMonad`).
#[lean_obj::lean_export("Lake.instInhabitedBaseIOTask", erased = [0], red_arg(x1))]
pub fn inst_inhabited_base_io_task(a: lean_types::init::prelude::Inhabited<Obj>) -> Obj {
    pure(a.into_obj())
}

/// `Lake.instInhabitedOptionIOTask`: `⟨failure⟩`, a finished task of `none`.
#[lean_obj::lean_export("Lake.instInhabitedOptionIOTask", erased = [0], red_arg(void), red_arg_boxed)]
pub fn inst_inhabited_option_io_task() -> Obj {
    pure(Obj::boxed(0))
}
