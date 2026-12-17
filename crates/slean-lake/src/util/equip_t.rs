//! Port of Lake's `Lake.Util.EquipT` (`src/lake/Lake/Util/EquipT.lean`): `EquipT ρ m α := ρ → m α`,
//! a monad transformer that equips a monad with a value.
//!
//! Every operation is generic in the base monad: it takes the base's instance (its fields are
//! closures over the erased type arguments first) and the equipped value `r` last, and runs
//! the base's operation on the actions applied to `r`. The continuations handed to the base are
//! paps of the exported lambdas, as in the compiled closed terms.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::control::basic::Alternative;
use lean_types::init::control::except::MonadFinally;
use lean_types::init::prelude::{
    Applicative, Bind, Functor, Inhabited, Monad, MonadExceptOf, MonadFunctor, MonadLift, Pure, Seq,
};

fn field(o: &Obj, i: usize) -> Obj {
    o.ctor().expect("an instance").field(i).clone()
}

fn app(f: &Obj, args: Vec<Obj>) -> Obj {
    Closure::cast_ref(f).apply(args)
}

/// The erased type argument.
fn erased() -> Obj {
    Obj::boxed(0)
}

lean_obj::import! {
    pap fn compose_k_pap(x2: Obj, r: Obj) -> Closure = "l_Lake_EquipT_compose___redArg___lam__0" / 3;
    pap fn seq_k_pap(y: Obj, r: Obj) -> Closure = "l_Lake_EquipT_seq___redArg___lam__0" / 3;
    pap fn bind_k_pap(f: Obj, r: Obj) -> Closure = "l_Lake_EquipT_bind___redArg___lam__0" / 3;
    pap fn try_catch_k_pap(c: Obj, r: Obj) -> Closure = "l_Lake_EquipT_tryCatch___redArg___lam__0" / 3;
    pap fn try_finally_k_pap(f: Obj, r: Obj) -> Closure = "l_Lake_EquipT_tryFinally_x27___redArg___lam__0" / 3;
    pap fn mk_pap(e1: Obj, e2: Obj, e3: Obj, x: Obj) -> Closure = "l_Lake_EquipT_mk" / 5;
    pap fn inhabited_k_pap(default: Obj) -> Closure = "l_Lake_EquipT_instInhabited___redArg___lam__0___boxed" / 2;
    pap fn functor_map_pap(functor: Obj) -> Closure = "l_Lake_EquipT_instFunctor___redArg___lam__0" / 6;
    pap fn functor_map_const_pap(map: Obj) -> Closure = "l_Lake_EquipT_instFunctor___redArg___lam__1" / 6;
    pap fn const_pap(e1: Obj, e2: Obj, a: Obj) -> Closure = "l_Function_const___boxed" / 4;
    pap fn const2_pap(e1: Obj, e2: Obj) -> Closure = "l_Function_const___boxed" / 4;
    pap fn id_pap(e: Obj) -> Closure = "l_id___boxed" / 2;
    pap fn pure_pap(pure: Obj) -> Closure = "l_Lake_EquipT_instPure___redArg___lam__0___boxed" / 4;
    pap fn seq_pap(seq: Obj) -> Closure = "l_Lake_EquipT_instSeq___redArg___lam__1" / 6;
    pap fn inst_seq_k_pap(y: Obj, r: Obj) -> Closure = "l_Lake_EquipT_instSeq___redArg___lam__0" / 3;
    pap fn seq_left_pap(functor: Obj, seq: Obj) -> Closure = "l_Lake_EquipT_instApplicative___redArg___lam__1" / 7;
    pap fn seq_right_pap(functor: Obj, seq: Obj) -> Closure = "l_Lake_EquipT_instApplicative___redArg___lam__3" / 7;
    pap fn applicative_k_pap(y: Obj, r: Obj) -> Closure = "l_Lake_EquipT_instApplicative___redArg___lam__0" / 3;
    pap fn bind_pap(bind: Obj) -> Closure = "l_Lake_EquipT_instBind___redArg___lam__1" / 6;
    pap fn inst_bind_k_pap(f: Obj, r: Obj) -> Closure = "l_Lake_EquipT_instBind___redArg___lam__0" / 3;
    pap fn lift_pap(e1: Obj, e2: Obj) -> Closure = "l_Lake_EquipT_lift___boxed" / 5;
    pap fn monad_map_pap() -> Closure = "l_Lake_EquipT_instMonadFunctor___redArg___lam__0" / 4;
    pap fn failure_pap(failure: Obj) -> Closure = "l_Lake_EquipT_instAlternative___redArg___lam__0___boxed" / 3;
    pap fn or_else_pap(or_else: Obj) -> Closure = "l_Lake_EquipT_instAlternative___redArg___lam__2" / 5;
    pap fn throw_pap(exc: Obj) -> Closure = "l_Lake_EquipT_instMonadExceptOf___redArg___lam__0___boxed" / 4;
    pap fn try_catch_pap(exc: Obj) -> Closure = "l_Lake_EquipT_instMonadExceptOf___redArg___lam__2" / 5;
    pap fn exc_k_pap(c: Obj, r: Obj) -> Closure = "l_Lake_EquipT_instMonadExceptOf___redArg___lam__1" / 3;
    pap fn finally_pap(fin: Obj) -> Closure = "l_Lake_EquipT_instMonadFinallyOfMonad___redArg___lam__1" / 6;
    pap fn finally_k_pap(f: Obj, r: Obj) -> Closure = "l_Lake_EquipT_instMonadFinallyOfMonad___redArg___lam__0" / 3;
}

// ----- The operations

/// `Lake.EquipT.mk x`: `x` itself (applied to `r`).
#[lean_obj::lean_export("Lake.EquipT.mk", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn mk(x: Obj, r: Obj) -> Obj {
    app(&x, vec![r])
}

/// `Lake.EquipT.run self r`: `self r`.
#[lean_obj::lean_export("Lake.EquipT.run", erased = [0, 1, 2], red_arg(x3, x4))]
pub fn run(x: Obj, r: Obj) -> Obj {
    app(&x, vec![r])
}

/// `Lake.EquipT.map f self`: `fun r => f <$> self r`.
#[lean_obj::lean_export("Lake.EquipT.map", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn map(functor: Functor<Obj>, f: Obj, x: Obj, r: Obj) -> Obj {
    let functor = functor.into_obj();
    let xr = app(&x, vec![r]);
    app(&field(&functor, 0), vec![erased(), erased(), f, xr])
}

/// `Lake.EquipT.pure a`: `fun _ => pure a`.
#[lean_obj::lean_export("Lake.EquipT.pure", erased = [0, 1, 2], boxed, red_arg(x3, x4))]
pub fn pure(pure: Pure<Obj>, a: Obj, _r: &Obj) -> Obj {
    let pure = pure.into_obj();
    app(&pure, vec![erased(), a])
}

/// `Lake.EquipT.compose f x₁ x₂`: `fun r => f (x₁ r) (fun _ => x₂ () r)`.
#[lean_obj::lean_export("Lake.EquipT.compose", erased = [0, 1, 2, 3, 4], red_arg(x5, x6, x7, x8))]
pub fn compose(f: Obj, x1: Obj, x2: Obj, r: Obj) -> Obj {
    let k = compose_k_pap(x2, r.clone()).into_obj();
    let x1r = app(&x1, vec![r]);
    app(&f, vec![x1r, k])
}

/// `Lake.EquipT.compose._redArg._lam_0`: `fun _ => x₂ () r`.
#[lean_obj::lean_export("Lake.EquipT.compose._redArg._lam_0")]
pub fn compose_lam_0(x2: Obj, r: Obj, _u: Obj) -> Obj {
    app(&x2, vec![Obj::boxed(0), r])
}

/// `Lake.EquipT.seq`: `compose Seq.seq`.
#[lean_obj::lean_export("Lake.EquipT.seq", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn seq(seq: Seq<Obj>, x: Obj, y: Obj, r: Obj) -> Obj {
    let seq = seq.into_obj();
    let k = seq_k_pap(y, r.clone()).into_obj();
    let xr = app(&x, vec![r]);
    app(&seq, vec![erased(), erased(), xr, k])
}

/// `Lake.EquipT.seq._redArg._lam_0`: `fun _ => y () r` (also `orElse`'s).
#[lean_obj::lean_export("Lake.EquipT.seq._redArg._lam_0")]
pub fn seq_lam_0(y: Obj, r: Obj, _u: Obj) -> Obj {
    app(&y, vec![Obj::boxed(0), r])
}

/// `Lake.EquipT.bind self f`: `fun r => self r >>= fun a => f a r`.
#[lean_obj::lean_export("Lake.EquipT.bind", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn bind(bind: Bind<Obj>, x: Obj, f: Obj, r: Obj) -> Obj {
    let bind = bind.into_obj();
    let k = bind_k_pap(f, r.clone()).into_obj();
    let xr = app(&x, vec![r]);
    app(&bind, vec![erased(), erased(), xr, k])
}

/// `Lake.EquipT.bind._redArg._lam_0`: `fun a => f a r`.
#[lean_obj::lean_export("Lake.EquipT.bind._redArg._lam_0")]
pub fn bind_lam_0(f: Obj, r: Obj, a: Obj) -> Obj {
    app(&f, vec![a, r])
}

/// `Lake.EquipT.lift t`: `fun _ => t`.
#[lean_obj::lean_export("Lake.EquipT.lift", erased = [0, 1, 2], boxed, red_arg(x3 borrowed), red_arg_boxed)]
pub fn lift(t: &Obj, _r: &Obj) -> Obj {
    t.clone()
}

/// `Lake.EquipT.failure`: `fun _ => failure`.
#[lean_obj::lean_export("Lake.EquipT.failure", erased = [0, 1, 2], boxed, red_arg(x3))]
pub fn failure(alt: Alternative<Obj>, _r: &Obj) -> Obj {
    let alt = alt.into_obj();
    app(&field(&alt, 1), vec![erased()])
}

/// `Lake.EquipT.orElse`: `compose Alternative.orElse`.
#[lean_obj::lean_export("Lake.EquipT.orElse", erased = [0, 1, 2], red_arg(x3, x4, x5, x6))]
pub fn or_else(alt: Alternative<Obj>, x: Obj, y: Obj, r: Obj) -> Obj {
    let alt = alt.into_obj();
    let k = seq_k_pap(y, r.clone()).into_obj();
    let xr = app(&x, vec![r]);
    app(&field(&alt, 2), vec![erased(), xr, k])
}

/// `Lake.EquipT.throw e`: `fun _ => throw e`.
#[lean_obj::lean_export("Lake.EquipT.throw", erased = [0, 1, 2, 3], boxed, red_arg(x4, x5))]
pub fn throw(exc: MonadExceptOf<Obj>, e: Obj, _r: &Obj) -> Obj {
    let exc = exc.into_obj();
    app(&field(&exc, 0), vec![erased(), e])
}

/// `Lake.EquipT.tryCatch self c`: `fun r => tryCatchThe ε (self r) fun e => c e r`.
#[lean_obj::lean_export("Lake.EquipT.tryCatch", erased = [0, 1, 2, 3], red_arg(x4, x5, x6, x7))]
pub fn try_catch(exc: MonadExceptOf<Obj>, x: Obj, c: Obj, r: Obj) -> Obj {
    let exc = exc.into_obj();
    let k = try_catch_k_pap(c, r.clone()).into_obj();
    let xr = app(&x, vec![r]);
    app(&field(&exc, 1), vec![erased(), xr, k])
}

/// `Lake.EquipT.tryCatch._redArg._lam_0`: `fun e => c e r`.
#[lean_obj::lean_export("Lake.EquipT.tryCatch._redArg._lam_0")]
pub fn try_catch_lam_0(c: Obj, r: Obj, e: Obj) -> Obj {
    app(&c, vec![e, r])
}

/// `Lake.EquipT.tryFinally' x f`: `fun r => tryFinally' (x r) fun a? => f a? r` (`MonadFinally`
/// has one field: the instance is its `tryFinally'`).
#[lean_obj::lean_export("Lake.EquipT.tryFinally'", erased = [0, 1, 2, 3], boxed, red_arg(x4, x6, x7, x8))]
pub fn try_finally_prime(
    fin: MonadFinally<Obj>,
    _monad: &Monad<Obj>,
    x: Obj,
    f: Obj,
    r: Obj,
) -> Obj {
    let fin = fin.into_obj();
    let k = try_finally_k_pap(f, r.clone()).into_obj();
    let xr = app(&x, vec![r]);
    app(&fin, vec![erased(), erased(), xr, k])
}

/// `Lake.EquipT.tryFinally'._redArg._lam_0`: `fun a? => f a? r`.
#[lean_obj::lean_export("Lake.EquipT.tryFinally'._redArg._lam_0")]
pub fn try_finally_prime_lam_0(f: Obj, r: Obj, a: Obj) -> Obj {
    app(&f, vec![a, r])
}

// ----- The instances

/// `Lake.EquipT.instInhabited`: `⟨.mk fun _ => default⟩`.
#[lean_obj::lean_export("Lake.EquipT.instInhabited", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_inhabited(default: Inhabited<Obj>) -> Inhabited<Obj> {
    let k = inhabited_k_pap(default.into_obj()).into_obj();
    Inhabited::from_obj(mk_pap(erased(), erased(), erased(), k).into_obj())
}

/// `Lake.EquipT.instInhabited._redArg._lam_0`: `fun _ => default`.
#[lean_obj::lean_export("Lake.EquipT.instInhabited._redArg._lam_0", boxed)]
pub fn inst_inhabited_lam_0(default: &Obj, _r: &Obj) -> Obj {
    default.clone()
}

/// `Lake.EquipT.instFunctor`: `⟨EquipT.map⟩` and its `mapConst`.
fn functor_of(functor: Obj) -> Obj {
    let map = functor_map_pap(functor).into_obj();
    let map_const = functor_map_const_pap(map.clone()).into_obj();
    Obj::new_ctor(0, [map, map_const], 0).finish()
}

/// `Lake.EquipT.instFunctor`: `⟨EquipT.map⟩` and its `mapConst`.
#[lean_obj::lean_export("Lake.EquipT.instFunctor", erased = [0, 1], red_arg(x2))]
pub fn inst_functor(functor: Functor<Obj>) -> Functor<Obj> {
    Functor::from_obj(functor_of(functor.into_obj()))
}

/// `Lake.EquipT.instFunctor._redArg._lam_0`: `EquipT.map`.
#[lean_obj::lean_export("Lake.EquipT.instFunctor._redArg._lam_0", erased = [1, 2])]
pub fn inst_functor_lam_0(functor: Obj, f: Obj, x: Obj, r: Obj) -> Obj {
    map(Functor::from_obj(functor), f, x, r)
}

/// `Lake.EquipT.instFunctor._redArg._lam_1`: `mapConst a x := map (Function.const _ a) x`.
#[lean_obj::lean_export("Lake.EquipT.instFunctor._redArg._lam_1", erased = [1, 2])]
pub fn inst_functor_lam_1(map: Obj, a: Obj, x: Obj, r: Obj) -> Obj {
    let k = const_pap(erased(), erased(), a).into_obj();
    app(&map, vec![erased(), erased(), k, x, r])
}

/// `Lake.EquipT.instPure`: `⟨EquipT.pure⟩`.
#[lean_obj::lean_export("Lake.EquipT.instPure", erased = [0, 1], red_arg(x2))]
pub fn inst_pure(pure: Pure<Obj>) -> Pure<Obj> {
    Pure::from_obj(pure_pap(pure.into_obj()).into_obj())
}

/// `Lake.EquipT.instPure._redArg._lam_0`: `EquipT.pure`.
#[lean_obj::lean_export("Lake.EquipT.instPure._redArg._lam_0", erased = [1], boxed)]
pub fn inst_pure_lam_0(pure: Obj, a: Obj, _r: &Obj) -> Obj {
    app(&pure, vec![erased(), a])
}

/// `Lake.EquipT.instSeq`: `⟨EquipT.seq⟩`.
#[lean_obj::lean_export("Lake.EquipT.instSeq", erased = [0, 1], red_arg(x2))]
pub fn inst_seq(seq: Seq<Obj>) -> Seq<Obj> {
    Seq::from_obj(seq_pap(seq.into_obj()).into_obj())
}

/// `Lake.EquipT.instSeq._redArg._lam_1`: `EquipT.seq`.
#[lean_obj::lean_export("Lake.EquipT.instSeq._redArg._lam_1", erased = [1, 2])]
pub fn inst_seq_lam_1(seq: Obj, x: Obj, y: Obj, r: Obj) -> Obj {
    let k = inst_seq_k_pap(y, r.clone()).into_obj();
    let xr = app(&x, vec![r]);
    app(&seq, vec![erased(), erased(), xr, k])
}

/// `Lake.EquipT.instSeq._redArg._lam_0`: `fun _ => y () r` (also `instAlternative`'s).
#[lean_obj::lean_export("Lake.EquipT.instSeq._redArg._lam_0")]
pub fn inst_seq_lam_0(y: Obj, r: Obj, _u: Obj) -> Obj {
    app(&y, vec![Obj::boxed(0), r])
}

/// The default `seqLeft`/`seqRight` of an applicative over `EquipT`: `seq (k <$> x r) fun _ =>
/// y () r` with `k` `Function.const _` (`seqLeft`) or `Function.const _ id` (`seqRight`).
fn seq_through(functor: &Obj, seq: &Obj, k: Obj, x: Obj, y: Obj, r: Obj) -> Obj {
    let cont = applicative_k_pap(y, r.clone()).into_obj();
    let xr = app(&x, vec![r]);
    let mapped = app(&field(functor, 0), vec![erased(), erased(), k, xr]);
    app(seq, vec![erased(), erased(), mapped, cont])
}

/// `Lake.EquipT.instApplicative._redArg._lam_1` (`seqLeft`).
#[lean_obj::lean_export("Lake.EquipT.instApplicative._redArg._lam_1", erased = [2, 3])]
pub fn inst_applicative_lam_1(functor: Obj, seq: Obj, x: Obj, y: Obj, r: Obj) -> Obj {
    let k = const2_pap(erased(), erased()).into_obj();
    seq_through(&functor, &seq, k, x, y, r)
}

/// `Lake.EquipT.instApplicative._redArg._lam_3` (`seqRight`).
#[lean_obj::lean_export("Lake.EquipT.instApplicative._redArg._lam_3", erased = [2, 3])]
pub fn inst_applicative_lam_3(functor: Obj, seq: Obj, x: Obj, y: Obj, r: Obj) -> Obj {
    let k = const_pap(erased(), erased(), id_pap(erased()).into_obj()).into_obj();
    seq_through(&functor, &seq, k, x, y, r)
}

/// `Lake.EquipT.instApplicative._redArg._lam_0`: `fun _ => y () r`.
#[lean_obj::lean_export("Lake.EquipT.instApplicative._redArg._lam_0")]
pub fn inst_applicative_lam_0(y: Obj, r: Obj, _u: Obj) -> Obj {
    app(&y, vec![Obj::boxed(0), r])
}

/// `Lake.EquipT.instApplicative`: from the base's `Applicative` (`functor`, `pure`, `seq`,
/// `seqLeft`, `seqRight`).
fn applicative_of(applicative: Obj) -> Obj {
    let functor = field(&applicative, 0);
    let pure = field(&applicative, 1);
    let seq = field(&applicative, 2);
    let fields = [
        functor_of(functor.clone()),
        pure_pap(pure).into_obj(),
        seq_pap(seq.clone()).into_obj(),
        seq_left_pap(functor.clone(), seq.clone()).into_obj(),
        seq_right_pap(functor, seq).into_obj(),
    ];
    Obj::new_ctor(0, fields, 0).finish()
}

/// `Lake.EquipT.instBind`: `⟨EquipT.bind⟩`.
#[lean_obj::lean_export("Lake.EquipT.instBind", erased = [0, 1], red_arg(x2))]
pub fn inst_bind(bind: Bind<Obj>) -> Bind<Obj> {
    Bind::from_obj(bind_pap(bind.into_obj()).into_obj())
}

/// `Lake.EquipT.instBind._redArg._lam_1`: `EquipT.bind`.
#[lean_obj::lean_export("Lake.EquipT.instBind._redArg._lam_1", erased = [1, 2])]
pub fn inst_bind_lam_1(bind: Obj, x: Obj, f: Obj, r: Obj) -> Obj {
    let k = inst_bind_k_pap(f, r.clone()).into_obj();
    let xr = app(&x, vec![r]);
    app(&bind, vec![erased(), erased(), xr, k])
}

/// `Lake.EquipT.instBind._redArg._lam_0`: `fun a => f a r`.
#[lean_obj::lean_export("Lake.EquipT.instBind._redArg._lam_0")]
pub fn inst_bind_lam_0(f: Obj, r: Obj, a: Obj) -> Obj {
    app(&f, vec![a, r])
}

/// `Lake.EquipT.instMonad`: the applicative and the bind over the base's.
#[lean_obj::lean_export("Lake.EquipT.instMonad", erased = [0, 1], red_arg(x2))]
pub fn inst_monad(monad: Monad<Obj>) -> Monad<Obj> {
    let monad = monad.into_obj();
    let applicative = applicative_of(field(&monad, 0));
    let bind = bind_pap(field(&monad, 1)).into_obj();
    Monad::from_obj(Obj::new_ctor(0, [applicative, bind], 0).finish())
}

/// `Lake.EquipT.instMonadLift`: `⟨EquipT.lift⟩`.
#[lean_obj::lean_export("Lake.EquipT.instMonadLift", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn inst_monad_lift() -> MonadLift<Obj> {
    MonadLift::from_obj(lift_pap(erased(), erased()).into_obj())
}

/// `Lake.EquipT.instMonadFunctor`: `monadMap f x := .mk fun ctx => f (x.run ctx)`.
#[lean_obj::lean_export("Lake.EquipT.instMonadFunctor", erased = [0, 1], red_arg(void), red_arg_boxed)]
pub fn inst_monad_functor() -> MonadFunctor<Obj> {
    MonadFunctor::from_obj(monad_map_pap().into_obj())
}

/// `Lake.EquipT.instMonadFunctor._redArg._lam_0`.
#[lean_obj::lean_export("Lake.EquipT.instMonadFunctor._redArg._lam_0", erased = [0])]
pub fn inst_monad_functor_lam_0(f: Obj, x: Obj, r: Obj) -> Obj {
    let xr = app(&x, vec![r]);
    app(&f, vec![erased(), xr])
}

/// `Lake.EquipT.instAlternative`: `⟨EquipT.failure, EquipT.orElse⟩` over the base's.
#[lean_obj::lean_export("Lake.EquipT.instAlternative", erased = [0, 1], red_arg(x2))]
pub fn inst_alternative(alt: Alternative<Obj>) -> Alternative<Obj> {
    let alt = alt.into_obj();
    let applicative = applicative_of(field(&alt, 0));
    let failure = failure_pap(field(&alt, 1)).into_obj();
    let or_else = or_else_pap(field(&alt, 2)).into_obj();
    Alternative::from_obj(Obj::new_ctor(0, [applicative, failure, or_else], 0).finish())
}

/// `Lake.EquipT.instAlternative._redArg._lam_0`: `EquipT.failure`.
#[lean_obj::lean_export("Lake.EquipT.instAlternative._redArg._lam_0", erased = [1], boxed)]
pub fn inst_alternative_lam_0(failure: Obj, _r: &Obj) -> Obj {
    app(&failure, vec![erased()])
}

/// `Lake.EquipT.instAlternative._redArg._lam_2`: `EquipT.orElse`.
#[lean_obj::lean_export("Lake.EquipT.instAlternative._redArg._lam_2", erased = [1])]
pub fn inst_alternative_lam_2(or_else: Obj, x: Obj, y: Obj, r: Obj) -> Obj {
    let k = inst_seq_k_pap(y, r.clone()).into_obj();
    let xr = app(&x, vec![r]);
    app(&or_else, vec![erased(), xr, k])
}

/// `Lake.EquipT.instMonadExceptOf`: `⟨EquipT.throw, EquipT.tryCatch⟩`.
#[lean_obj::lean_export("Lake.EquipT.instMonadExceptOf", erased = [0, 1, 2], red_arg(x3))]
pub fn inst_monad_except_of(exc: MonadExceptOf<Obj>) -> MonadExceptOf<Obj> {
    let exc = exc.into_obj();
    let throw = throw_pap(exc.clone()).into_obj();
    let try_catch = try_catch_pap(exc).into_obj();
    MonadExceptOf::from_obj(Obj::new_ctor(0, [throw, try_catch], 0).finish())
}

/// `Lake.EquipT.instMonadExceptOf._redArg._lam_0`: `EquipT.throw`.
#[lean_obj::lean_export("Lake.EquipT.instMonadExceptOf._redArg._lam_0", erased = [1], boxed)]
pub fn inst_monad_except_of_lam_0(exc: Obj, e: Obj, _r: &Obj) -> Obj {
    app(&field(&exc, 0), vec![erased(), e])
}

/// `Lake.EquipT.instMonadExceptOf._redArg._lam_2`: `EquipT.tryCatch`.
#[lean_obj::lean_export("Lake.EquipT.instMonadExceptOf._redArg._lam_2", erased = [1])]
pub fn inst_monad_except_of_lam_2(exc: Obj, x: Obj, c: Obj, r: Obj) -> Obj {
    let k = exc_k_pap(c, r.clone()).into_obj();
    let xr = app(&x, vec![r]);
    app(&field(&exc, 1), vec![erased(), xr, k])
}

/// `Lake.EquipT.instMonadExceptOf._redArg._lam_1`: `fun e => c e r`.
#[lean_obj::lean_export("Lake.EquipT.instMonadExceptOf._redArg._lam_1")]
pub fn inst_monad_except_of_lam_1(c: Obj, r: Obj, e: Obj) -> Obj {
    app(&c, vec![e, r])
}

/// `Lake.EquipT.instMonadFinallyOfMonad`: `⟨EquipT.tryFinally'⟩`.
#[lean_obj::lean_export("Lake.EquipT.instMonadFinallyOfMonad", erased = [0, 1], boxed, red_arg(x2))]
pub fn inst_monad_finally_of_monad(
    fin: MonadFinally<Obj>,
    _monad: &Monad<Obj>,
) -> MonadFinally<Obj> {
    MonadFinally::from_obj(finally_pap(fin.into_obj()).into_obj())
}

/// `Lake.EquipT.instMonadFinallyOfMonad._redArg._lam_1`: `EquipT.tryFinally'`.
#[lean_obj::lean_export("Lake.EquipT.instMonadFinallyOfMonad._redArg._lam_1", erased = [1, 2])]
pub fn inst_monad_finally_of_monad_lam_1(fin: Obj, x: Obj, f: Obj, r: Obj) -> Obj {
    let k = finally_k_pap(f, r.clone()).into_obj();
    let xr = app(&x, vec![r]);
    app(&fin, vec![erased(), erased(), xr, k])
}

/// `Lake.EquipT.instMonadFinallyOfMonad._redArg._lam_0`: `fun a? => f a? r`.
#[lean_obj::lean_export("Lake.EquipT.instMonadFinallyOfMonad._redArg._lam_0")]
pub fn inst_monad_finally_of_monad_lam_0(f: Obj, r: Obj, a: Obj) -> Obj {
    app(&f, vec![a, r])
}

/// `Lake.EquipT.instApplicative`: from the base's `Applicative` (`functor`, `pure`, `seq`,
/// `seqLeft`, `seqRight`).
#[lean_obj::lean_export("Lake.EquipT.instApplicative", erased = [0, 1], red_arg(x2))]
pub fn inst_applicative(applicative: Applicative<Obj>) -> Applicative<Obj> {
    Applicative::from_obj(applicative_of(applicative.into_obj()))
}
