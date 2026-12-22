//! Port of Lake's `Lake.Util.Lift` (`src/lake/Lake/Util/Lift.lean`): Lake's low-priority
//! `Alternative` and `MonadLiftT` instances. Each instance is built as compiled code builds it:
//! paps of its exported lambdas over the given instances.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::control::basic::Alternative;
use lean_types::init::prelude::{
    Monad, MonadExceptOf, MonadLift, MonadLiftT, MonadReaderOf, MonadStateOf, Pure,
};

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

fn app(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

fn e() -> Obj {
    Obj::boxed(0)
}

lean_obj::import! {
    pap fn alt_failure_pap(exc: Obj) -> Closure = "l_Lake_instAlternativeOfMonadOfMonadExceptOfPUnit__lake___redArg___lam__0" / 2;
    pap fn alt_or_else_pap(exc: Obj) -> Closure = "l_Lake_instAlternativeOfMonadOfMonadExceptOfPUnit__lake___redArg___lam__1" / 4;
    pap fn lift_lift_pap(lift: Obj) -> Closure = "l_Lake_instMonadLiftTOfMonadLift__lake___redArg___lam__0" / 3;
    pap fn lift_id_pap(pure: Obj) -> Closure = "l_Lake_instMonadLiftTIdOfPure__lake___redArg___lam__0" / 3;
    pap fn lift_option_pap(failure: Obj, pure: Obj) -> Closure = "l_Lake_instMonadLiftTOptionOfAlternative__lake___redArg___lam__0" / 4;
    pap fn lift_except_pap(exc: Obj, pure: Obj) -> Closure = "l_Lake_instMonadLiftTExceptOfPureOfMonadExceptOf__lake___redArg___lam__0" / 4;
    pap fn lift_reader_k_pap(act: Obj, lift: Obj) -> Closure = "l_Lake_instMonadLiftTReaderTOfMonadOfMonadReaderOf__lake___redArg___lam__0" / 3;
    pap fn lift_reader_pap(lift: Obj, bind: Obj, read: Obj) -> Closure = "l_Lake_instMonadLiftTReaderTOfMonadOfMonadReaderOf__lake___redArg___lam__1" / 5;
    pap fn lift_state_k0_pap(pure: Obj, a: Obj) -> Closure = "l_Lake_instMonadLiftTStateTOfMonadOfMonadStateOf__lake___redArg___lam__0" / 3;
    pap fn lift_state_k1_pap(state: Obj, pure: Obj, bind: Obj) -> Closure = "l_Lake_instMonadLiftTStateTOfMonadOfMonadStateOf__lake___redArg___lam__1" / 4;
    pap fn lift_state_k2_pap(act: Obj, lift: Obj, bind: Obj, k1: Obj) -> Closure = "l_Lake_instMonadLiftTStateTOfMonadOfMonadStateOf__lake___redArg___lam__2" / 5;
    pap fn lift_state_pap(state: Obj, lift: Obj, bind: Obj, k1: Obj) -> Closure = "l_Lake_instMonadLiftTStateTOfMonadOfMonadStateOf__lake___redArg___lam__3" / 6;
    pap fn lift_option_t_pap(lift: Obj, opt_lift: Obj, bind: Obj) -> Closure = "l_Lake_instMonadLiftTOptionTOfMonadOfAlternative__lake___redArg___lam__0" / 5;
    pap fn lift_except_t_pap(lift: Obj, exc_lift: Obj, bind: Obj) -> Closure = "l_Lake_instMonadLiftTExceptTOfMonadOfMonadExceptOf__lake___redArg___lam__0" / 5;
    pap fn lift_eio_pap(lift: Obj, exc_lift: Obj, bind: Obj) -> Closure = "l_Lake_instMonadLiftTEIOOfMonadOfMonadExceptOfOfBaseIO__lake___redArg___lam__0" / 5;
    pap fn lift_m_pap(e1: Obj, e2: Obj, inst: Obj, e3: Obj) -> Closure = "l_liftM" / 5;
    pap fn eio_to_base_io_pap(e1: Obj, e2: Obj, act: Obj) -> Closure = "l_EIO_toBaseIO___boxed" / 4;
}

/// `instance [Monad m] [MonadExceptOf PUnit m] : Alternative m` (`failure := throw ()`,
/// `orElse := tryCatch`).
#[lean_obj::lean_export("Lake.instAlternativeOfMonadOfMonadExceptOfPUnit_lake", erased = [0], boxed, red_arg(x1 borrowed, x2), red_arg_boxed)]
pub fn inst_alternative(monad: &Monad<Obj>, exc: MonadExceptOf<Obj>) -> Alternative<Obj> {
    let (monad, exc) = (monad.as_obj(), exc.into_obj());
    let applicative = field(monad, 0);
    let failure = alt_failure_pap(exc.clone()).into_obj();
    let or_else = alt_or_else_pap(exc).into_obj();
    Value::from_obj(Obj::new_ctor(0, [applicative, failure, or_else], 0).finish())
}

/// Its `failure`: `throw ()`.
#[lean_obj::lean_export("Lake.instAlternativeOfMonadOfMonadExceptOfPUnit_lake._redArg._lam_0", erased = [1])]
pub fn inst_alternative_lam_0(exc: Obj) -> Obj {
    app(&field(&exc, 0), vec![e(), Obj::boxed(0)])
}

/// Its `orElse`: `tryCatch x y`.
#[lean_obj::lean_export("Lake.instAlternativeOfMonadOfMonadExceptOfPUnit_lake._redArg._lam_1", erased = [1])]
pub fn inst_alternative_lam_1(exc: Obj, x: Obj, y: Obj) -> Obj {
    app(&field(&exc, 1), vec![e(), x, y])
}

/// `instance [MonadLift α β] : MonadLiftT α β := ⟨MonadLift.monadLift⟩`.
#[lean_obj::lean_export("Lake.instMonadLiftTOfMonadLift_lake", erased = [0, 1], red_arg(x2))]
pub fn inst_lift_of_lift(lift: MonadLift<Obj>) -> MonadLiftT<Obj, Obj> {
    Value::from_obj(lift_lift_pap(lift.into_obj()).into_obj())
}

/// Its lift: `MonadLift.monadLift x`.
#[lean_obj::lean_export("Lake.instMonadLiftTOfMonadLift_lake._redArg._lam_0", erased = [1])]
pub fn inst_lift_of_lift_lam_0(lift: Obj, x: Obj) -> Obj {
    app(&lift, vec![e(), x])
}

/// `instance [Pure m] : MonadLiftT Id m` (`pure act.run`).
#[lean_obj::lean_export("Lake.instMonadLiftTIdOfPure_lake", erased = [0], red_arg(x1))]
pub fn inst_lift_id(pure: Pure<Obj>) -> MonadLiftT<Obj, Obj> {
    Value::from_obj(lift_id_pap(pure.into_obj()).into_obj())
}

/// Its lift: `pure x`.
#[lean_obj::lean_export("Lake.instMonadLiftTIdOfPure_lake._redArg._lam_0", erased = [1])]
pub fn inst_lift_id_lam_0(pure: Obj, x: Obj) -> Obj {
    app(&pure, vec![e(), x])
}

/// `instance [Alternative m] : MonadLiftT Option m` (`pure a` or `failure`).
#[lean_obj::lean_export("Lake.instMonadLiftTOptionOfAlternative_lake", erased = [0], red_arg(x1))]
pub fn inst_lift_option(alt: Alternative<Obj>) -> MonadLiftT<lean_types::Option<Obj>, Obj> {
    Value::from_obj(lift_option_obj(alt.as_obj()))
}

fn lift_option_obj(alt: &Obj) -> Obj {
    let pure = field(&field(alt, 0), 1);
    lift_option_pap(field(alt, 1), pure).into_obj()
}

/// Its lift.
#[lean_obj::lean_export("Lake.instMonadLiftTOptionOfAlternative_lake._redArg._lam_0", erased = [2])]
pub fn inst_lift_option_lam_0(failure: Obj, pure: Obj, o: Obj) -> Obj {
    match o.ctor() {
        Some(c) => app(&pure, vec![e(), c.field(0).clone()]),
        None => app(&failure, vec![e()]),
    }
}

/// `instance [Pure m] [MonadExceptOf ε m] : MonadLiftT (Except ε) m` (`pure a` or `throw e`).
#[lean_obj::lean_export("Lake.instMonadLiftTExceptOfPureOfMonadExceptOf_lake", erased = [0, 1], red_arg(x2, x3))]
pub fn inst_lift_except(
    pure: Pure<Obj>,
    exc: MonadExceptOf<Obj>,
) -> MonadLiftT<lean_types::init::prelude::Except<Obj, Obj>, Obj> {
    Value::from_obj(lift_except_pap(exc.into_obj(), pure.into_obj()).into_obj())
}

/// Its lift.
#[lean_obj::lean_export("Lake.instMonadLiftTExceptOfPureOfMonadExceptOf_lake._redArg._lam_0", erased = [2])]
pub fn inst_lift_except_lam_0(exc: Obj, pure: Obj, x: Obj) -> Obj {
    let c = x.ctor().expect("an Except");
    if c.tag() == 0 {
        app(&field(&exc, 0), vec![e(), c.field(0).clone()])
    } else {
        app(&pure, vec![e(), c.field(0).clone()])
    }
}

/// `instance [Monad m] [MonadReaderOf ρ m] [MonadLiftT n m] : MonadLiftT (ReaderT ρ n) m`
/// (`act.run (← read)` lifted).
#[lean_obj::lean_export("Lake.instMonadLiftTReaderTOfMonadOfMonadReaderOf_lake", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn inst_lift_reader_t(
    monad: Monad<Obj>,
    read: MonadReaderOf<Obj>,
    lift: MonadLiftT<Obj, Obj>,
) -> MonadLiftT<Obj, Obj> {
    Value::from_obj(
        lift_reader_pap(lift.into_obj(), field(monad.as_obj(), 1), read.into_obj()).into_obj(),
    )
}

/// Its continuation: `liftM (act r)`.
#[lean_obj::lean_export("Lake.instMonadLiftTReaderTOfMonadOfMonadReaderOf_lake._redArg._lam_0")]
pub fn inst_lift_reader_t_lam_0(act: Obj, lift: Obj, r: Obj) -> Obj {
    let x = app(&act, vec![r]);
    app(&lift, vec![e(), x])
}

/// Its lift: `read >>= fun r => monadLift (act r)`.
#[lean_obj::lean_export("Lake.instMonadLiftTReaderTOfMonadOfMonadReaderOf_lake._redArg._lam_1", erased = [3])]
pub fn inst_lift_reader_t_lam_1(lift: Obj, bind: Obj, read: Obj, act: Obj) -> Obj {
    let k = lift_reader_k_pap(act, lift).into_obj();
    app(&bind, vec![e(), e(), read, k])
}

/// `instance [Monad m] [MonadStateOf σ m] [MonadLiftT n m] : MonadLiftT (StateT σ n) m`
/// (`let (a, s) ← act.run (← get); set s; pure a`).
#[lean_obj::lean_export("Lake.instMonadLiftTStateTOfMonadOfMonadStateOf_lake", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn inst_lift_state_t(
    monad: Monad<Obj>,
    state: MonadStateOf<Obj>,
    lift: MonadLiftT<Obj, Obj>,
) -> MonadLiftT<Obj, Obj> {
    let (monad, state, lift) = (monad.into_obj(), state.into_obj(), lift.into_obj());
    let bind = field(&monad, 1);
    let pure = field(&field(&monad, 0), 1);
    let k1 = lift_state_k1_pap(state.clone(), pure, bind.clone()).into_obj();
    Value::from_obj(lift_state_pap(state, lift, bind, k1).into_obj())
}

/// `fun _ => pure a`.
#[lean_obj::lean_export("Lake.instMonadLiftTStateTOfMonadOfMonadStateOf_lake._redArg._lam_0")]
pub fn inst_lift_state_t_lam_0(pure: Obj, a: Obj, _u: Obj) -> Obj {
    app(&pure, vec![e(), a])
}

/// `fun (a, s) => set s >>= fun _ => pure a`.
#[lean_obj::lean_export("Lake.instMonadLiftTStateTOfMonadOfMonadStateOf_lake._redArg._lam_1")]
pub fn inst_lift_state_t_lam_1(state: Obj, pure: Obj, bind: Obj, p: Obj) -> Obj {
    let c = p.ctor().expect("a pair");
    let (a, s) = (c.field(0).clone(), c.field(1).clone());
    let k0 = lift_state_k0_pap(pure, a).into_obj();
    let set = app(&field(&state, 1), vec![s]);
    app(&bind, vec![e(), e(), set, k0])
}

/// `fun s => monadLift (act s) >>= k1`.
#[lean_obj::lean_export("Lake.instMonadLiftTStateTOfMonadOfMonadStateOf_lake._redArg._lam_2")]
pub fn inst_lift_state_t_lam_2(act: Obj, lift: Obj, bind: Obj, k1: Obj, s: Obj) -> Obj {
    let x = app(&act, vec![s]);
    let lifted = app(&lift, vec![e(), x]);
    app(&bind, vec![e(), e(), lifted, k1])
}

/// Its lift: `get >>= fun s => …`.
#[lean_obj::lean_export("Lake.instMonadLiftTStateTOfMonadOfMonadStateOf_lake._redArg._lam_3", erased = [4])]
pub fn inst_lift_state_t_lam_3(state: Obj, lift: Obj, bind: Obj, k1: Obj, act: Obj) -> Obj {
    let k2 = lift_state_k2_pap(act, lift, bind.clone(), k1).into_obj();
    app(&bind, vec![e(), e(), field(&state, 0), k2])
}

/// `monadLift act >>= liftM` (the `liftM` of `inner`).
fn lift_then_lift_m(lift: &Obj, inner: Obj, bind: &Obj, act: Obj) -> Obj {
    let x = app(lift, vec![e(), act]);
    let k = lift_m_pap(e(), e(), inner, e()).into_obj();
    app(bind, vec![e(), e(), x, k])
}

/// `instance [Monad m] [Alternative m] [MonadLiftT n m] : MonadLiftT (OptionT n) m`
/// (`act.run >>= liftM`).
#[lean_obj::lean_export("Lake.instMonadLiftTOptionTOfMonadOfAlternative_lake", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn inst_lift_option_t(
    monad: Monad<Obj>,
    alt: Alternative<Obj>,
    lift: MonadLiftT<Obj, Obj>,
) -> MonadLiftT<Obj, Obj> {
    Value::from_obj(
        lift_option_t_pap(
            lift.into_obj(),
            lift_option_obj(alt.as_obj()),
            field(monad.as_obj(), 1),
        )
        .into_obj(),
    )
}

/// Its lift.
#[lean_obj::lean_export("Lake.instMonadLiftTOptionTOfMonadOfAlternative_lake._redArg._lam_0", erased = [3])]
pub fn inst_lift_option_t_lam_0(lift: Obj, opt_lift: Obj, bind: Obj, act: Obj) -> Obj {
    lift_then_lift_m(&lift, opt_lift, &bind, act)
}

/// `instance [Monad m] [MonadExceptOf ε m] [MonadLiftT n m] : MonadLiftT (ExceptT ε n) m`
/// (`act.run >>= liftM`).
#[lean_obj::lean_export("Lake.instMonadLiftTExceptTOfMonadOfMonadExceptOf_lake", erased = [0, 1, 2], red_arg(x3, x4, x5))]
pub fn inst_lift_except_t(
    monad: Monad<Obj>,
    exc: MonadExceptOf<Obj>,
    lift: MonadLiftT<Obj, Obj>,
) -> MonadLiftT<Obj, Obj> {
    let monad = monad.into_obj();
    let pure = field(&field(&monad, 0), 1);
    let exc_lift = lift_except_pap(exc.into_obj(), pure).into_obj();
    Value::from_obj(lift_except_t_pap(lift.into_obj(), exc_lift, field(&monad, 1)).into_obj())
}

/// Its lift.
#[lean_obj::lean_export("Lake.instMonadLiftTExceptTOfMonadOfMonadExceptOf_lake._redArg._lam_0", erased = [3])]
pub fn inst_lift_except_t_lam_0(lift: Obj, exc_lift: Obj, bind: Obj, act: Obj) -> Obj {
    lift_then_lift_m(&lift, exc_lift, &bind, act)
}

/// `instance [Monad m] [MonadExceptOf ε m] [MonadLiftT BaseIO m] : MonadLiftT (EIO ε) m`
/// (`act.toBaseIO >>= liftM`).
#[lean_obj::lean_export("Lake.instMonadLiftTEIOOfMonadOfMonadExceptOfOfBaseIO_lake", erased = [0, 1], red_arg(x2, x3, x4))]
pub fn inst_lift_eio(
    monad: Monad<Obj>,
    exc: MonadExceptOf<Obj>,
    lift: MonadLiftT<Obj, Obj>,
) -> MonadLiftT<Obj, Obj> {
    let monad = monad.into_obj();
    let pure = field(&field(&monad, 0), 1);
    let exc_lift = lift_except_pap(exc.into_obj(), pure).into_obj();
    Value::from_obj(lift_eio_pap(lift.into_obj(), exc_lift, field(&monad, 1)).into_obj())
}

/// Its lift.
#[lean_obj::lean_export("Lake.instMonadLiftTEIOOfMonadOfMonadExceptOfOfBaseIO_lake._redArg._lam_0", erased = [3])]
pub fn inst_lift_eio_lam_0(lift: Obj, exc_lift: Obj, bind: Obj, act: Obj) -> Obj {
    let base = eio_to_base_io_pap(e(), e(), act).into_obj();
    lift_then_lift_m(&lift, exc_lift, &bind, base)
}
