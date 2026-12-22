//! `Init.Data.Random` (`src/Init/Data/Random.lean`): the standard generator `StdGen` (Haskell's),
//! `randNat` and `randBool` over any `RandomGen`, and `IO.rand`'s saved generator. Core_data lane,
//! ported by perf-meta as agreed with frontend (spec 002 FR29).

use lean_obj::closure::Closure;
use lean_obj::{Int, LString, Nat, Obj, Value as _};
use lean_types::init::data::format::basic::{FlattenBehavior, Format, FormatApi as _};
use lean_types::init::data::random::{RandomGen, RandomGenApi as _, StdGen, StdGenApi as _};
use lean_types::init::system::io_error::Error as IoError;
use lean_types::{Boxed, BoxedApi as _, Prod, ProdApi as _};

fn nat(n: u64) -> Nat {
    Nat::from_u64(n)
}

fn int(n: i64) -> Int {
    Int::from_i64(n)
}

/// `mkStdGen s` (Random.lean:40): `⟨s % 2147483562 + 1, s / 2147483562 % 2147483398 + 1⟩`.
#[lean_obj::lean_export("mkStdGen", boxed)]
pub fn mk_std_gen(s: &Nat) -> StdGen {
    let q = s.div(&nat(2147483562));
    let s1 = s.modulo(&nat(2147483562));
    let s2 = q.modulo(&nat(2147483398));
    StdGen::mk(s1.add(&nat(1)), s2.add(&nat(1)))
}

/// `if x < 0 then (x + m).toNat else x.toNat`.
fn wrap(x: &Int, m: i64) -> Nat {
    if *x < int(0) {
        x.add(&int(m)).to_nat()
    } else {
        x.to_nat()
    }
}

/// `stdNext ⟨s1, s2⟩` (Random.lean:58): L'Ecuyer's combined generator, one step.
#[lean_obj::lean_export("stdNext")]
pub fn std_next(g: StdGen) -> Prod<Nat, StdGen> {
    let (s1, s2) = (g.s1().clone(), g.s2().clone());
    let k = s1.div(&nat(53668)).to_int();
    let s1p = int(40014)
        .mul(&s1.to_int().sub(&k.mul(&int(53668))))
        .sub(&k.mul(&int(12211)));
    let s1pp = wrap(&s1p, 2147483563);
    let kp = s2.div(&nat(52774)).to_int();
    let s2p = int(40692)
        .mul(&s2.to_int().sub(&kp.mul(&int(52774))))
        .sub(&kp.mul(&int(3791)));
    let s2pp = wrap(&s2p, 2147483399);
    let z = s1pp.to_int().sub(&s2pp.to_int());
    let zp = if z < int(1) {
        z.add(&int(2147483562)).to_nat()
    } else {
        z.to_nat().modulo(&nat(2147483562))
    };
    Prod::new(zp, StdGen::mk(s1pp, s2pp))
}

/// `stdSplit g@⟨s1, s2⟩` (Random.lean:73).
#[lean_obj::lean_export("stdSplit")]
pub fn std_split(g: StdGen) -> Prod<StdGen, StdGen> {
    let (s1, s2) = (g.s1().clone(), g.s2().clone());
    let new_s1 = if s1 == nat(2147483562) {
        nat(1)
    } else {
        s1.add(&nat(1))
    };
    let new_s2 = if s2 == nat(1) {
        nat(2147483398)
    } else {
        s2.sub(&nat(1))
    };
    let new_g = std_next(g).snd().clone();
    let left = StdGen::mk(new_s1, new_g.s2().clone());
    let right = StdGen::mk(new_g.s1().clone(), new_s2);
    Prod::new(left, right)
}

/// `randNatAux genLo genMag r (v, g)` (Random.lean:94, private, partial) over a generator's `next`:
/// draws until the remaining magnitude is 0.
fn rand_nat_aux_with(
    next: &dyn Fn(Obj) -> (Nat, Obj),
    gen_lo: &Nat,
    gen_mag: &Nat,
    mut r: Nat,
    mut v: Nat,
    mut g: Obj,
) -> (Nat, Obj) {
    while !r.is_zero() {
        let (x, g2) = next(g);
        v = v.mul(gen_mag).add(&x.sub(gen_lo));
        g = g2;
        r = r.div(gen_mag).sub(&nat(1));
        lean_obj::charge(1);
    }
    (v, g)
}

/// `randNat g lo hi` (Random.lean:102) over a generator's `range` and `next`.
fn rand_nat_with(
    range: &dyn Fn(&Obj) -> (Nat, Nat),
    next: &dyn Fn(Obj) -> (Nat, Obj),
    g: Obj,
    lo: &Nat,
    hi: &Nat,
) -> (Nat, Obj) {
    let (lo2, hi2) = if lo > hi {
        (hi.clone(), lo.clone())
    } else {
        (lo.clone(), hi.clone())
    };
    let (gen_lo, gen_hi) = range(&g);
    let gen_mag = gen_hi.sub(&gen_lo).add(&nat(1));
    let k = hi2.sub(&lo2).add(&nat(1));
    let tgt_mag = k.mul(&nat(1000));
    let (v, g2) = rand_nat_aux_with(next, &gen_lo, &gen_mag, tgt_mag, nat(0), g);
    (lo2.add(&v.modulo(&k)), g2)
}

fn pair_nat_obj(p: Obj) -> (Nat, Obj) {
    let p = Prod::<Nat, Obj>::from_obj(p);
    (p.fst().clone(), p.snd().clone())
}

fn pair_nat_nat(p: Obj) -> (Nat, Nat) {
    let p = Prod::<Nat, Nat>::from_obj(p);
    (p.fst().clone(), p.snd().clone())
}

/// `RandomGen.next` of the instance `inst`, as a Rust function.
fn inst_next(inst: &RandomGen<Obj>) -> impl Fn(Obj) -> (Nat, Obj) {
    let next = Closure::cast_ref(inst.next()).clone();
    move |g: Obj| pair_nat_obj(next.apply1(g))
}

/// `RandomGen.range` of the instance `inst`, as a Rust function.
fn inst_range(inst: &RandomGen<Obj>) -> impl Fn(&Obj) -> (Nat, Nat) {
    let range = Closure::cast_ref(inst.range()).clone();
    move |g: &Obj| pair_nat_nat(range.apply1(g.clone()))
}

/// `randNatAux genLo genMag r (v, g)` over the instance `inst` (`[RandomGen gen]`).
#[lean_obj::lean_export("_private.Init.Data.Random.0.randNatAux", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, x4, x5), red_arg_boxed)]
pub fn rand_nat_aux(
    inst: RandomGen<Obj>,
    gen_lo: &Nat,
    gen_mag: &Nat,
    r: Nat,
    vg: Prod<Nat, Obj>,
) -> Prod<Nat, Obj> {
    let next = inst_next(&inst);
    let (v, g) = (vg.fst().clone(), vg.snd().clone());
    let (v, g) = rand_nat_aux_with(&next, gen_lo, gen_mag, r, v, g);
    Prod::new(v, g)
}

/// `randNat g lo hi` over the instance `inst`.
#[lean_obj::lean_export("randNat", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed), red_arg_boxed)]
pub fn rand_nat(inst: RandomGen<Obj>, g: Obj, lo: &Nat, hi: &Nat) -> Prod<Nat, Obj> {
    let (range, next) = (inst_range(&inst), inst_next(&inst));
    let (v, g) = rand_nat_with(&range, &next, g, lo, hi);
    Prod::new(v, g)
}

/// `randBool g` (Random.lean:120): `randNat g 0 1`, true for 1.
#[lean_obj::lean_export("randBool", erased = [0], red_arg(x1, x2))]
pub fn rand_bool(inst: RandomGen<Obj>, g: Obj) -> Prod<Boxed<bool>, Obj> {
    let p = rand_nat(inst, g, &nat(0), &nat(1));
    Prod::new(Boxed::new(*p.fst() == nat(1)), p.snd().clone())
}

/// `randNat` over `StdGen`: what `IO.rand`'s specialization (`randNat._at_.IO.rand.spec_0`)
/// computes.
fn rand_nat_std(g: StdGen, lo: &Nat, hi: &Nat) -> (Nat, StdGen) {
    let range = |_: &Obj| (nat(1), nat(2147483562));
    let next = |g: Obj| {
        let p = std_next(StdGen::from_obj(g));
        (p.fst().clone(), p.snd().clone().into_obj())
    };
    let (v, g) = rand_nat_with(&range, &next, g.into_obj(), lo, hi);
    (v, StdGen::from_obj(g))
}

/// `instRandomGenStdGen`'s `range := fun _ => stdRange`.
#[lean_obj::lean_export("instRandomGenStdGen._lam_0", boxed)]
pub fn inst_random_gen_std_gen_lam_0(_g: &Obj) -> Obj {
    crate::core_data::init::data::random::lean_consts::c_l_stdrange()
}

/// `instReprStdGen`'s `reprPrec | ⟨s1, s2⟩, _ => Std.Format.bracket "⟨" (repr s1 ++ ", " ++ repr
/// s2) "⟩"` (Random.lean:52); `bracket l f r` is `group (nest l.length (l ++ f ++ r))`.
#[lean_obj::lean_export("instReprStdGen._lam_0", boxed)]
pub fn inst_repr_std_gen_lam_0(g: Obj, _prec: &Obj) -> Obj {
    let g = StdGen::from_obj(g);
    let text = |s: &str| Format::text(LString::new(s));
    let repr = |n: &Nat| Format::text(crate::core_data::init::data::repr::nat_repr_fast(n.clone()));
    let inner = Format::append(Format::append(repr(g.s1()), text(", ")), repr(g.s2()));
    let body = Format::append(Format::append(text("⟨"), inner), text("⟩"));
    Format::group(Format::nest(int(1), body), FlattenBehavior::AllOrNone).into_obj()
}

/// `initialize IO.stdGenRef : IO.Ref StdGen ← let seed := UInt64.toNat (ByteArray.toUInt64LE!
/// (← IO.getRandomBytes 8)); IO.mkRef (mkStdGen seed)` (Random.lean:124): its `initFn`.
#[lean_obj::lean_export(
    "_private.Init.Data.Random.0.initFn._@.Init.Data.Random.2456098205._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_std_gen_ref() -> Result<Obj, IoError> {
    let bytes = lean_types::externs::init::system::io::get_random_bytes(8)?;
    let seed =
        crate::core_data::init::data::byte_array::extra::byte_array_to_uint64_le_bang(&bytes);
    let state = mk_std_gen(&Nat::from_u64(seed));
    let r = lean_obj::monad::LeanRef::<Obj>::alloc(state.into_obj())
        .as_obj()
        .clone();
    // spec 044 FR11: a session's generator is seeded as a fresh `lean` seeds it, never copied from
    // the process's (every session would draw the same numbers)
    slean_rt_core::session::fresh_per_session(lean_obj::ffi::as_raw(&r), fresh_std_gen);
    Ok(r)
}

/// spec 044 FR11: a generator seeded as `IO.stdGenRef`'s initializer seeds it, from 8 random
/// bytes (owned; seed 0 if the system has no randomness to give).
fn fresh_std_gen() -> *mut lean_obj::ffi::lean_object {
    let seed = lean_types::externs::init::system::io::get_random_bytes(8)
        .map(|b| crate::core_data::init::data::byte_array::extra::byte_array_to_uint64_le_bang(&b))
        .unwrap_or(0);
    lean_obj::ffi::into_raw(mk_std_gen(&Nat::from_u64(seed)))
}

/// `IO.stdGenRef`'s reference.
fn std_gen_ref() -> lean_obj::monad::LeanRef<Obj> {
    lean_obj::monad::LeanRef::<Obj>::new(
        crate::lean_globals::init::data::random::STD_GEN_REF
            .get()
            .clone(),
    )
    .expect("IO.stdGenRef holds an IO.Ref")
}

/// `IO.setRandSeed n` (Random.lean:131): `IO.stdGenRef.set (mkStdGen n)`.
#[lean_obj::lean_export("IO.setRandSeed", world, boxed)]
pub fn io_set_rand_seed(n: &Nat) {
    // what `IO.rand` draws next, in whichever command
    slean_rt::observe::outside();
    std_gen_ref().set(mk_std_gen(n).into_obj());
}

/// `IO.rand lo hi` (Random.lean:140): a number in `[lo, hi]` from the saved generator, which it
/// advances.
#[lean_obj::lean_export("IO.rand", world, boxed)]
pub fn io_rand(lo: &Nat, hi: &Nat) -> Nat {
    slean_rt::observe::outside();
    // spec 031 FR106: the generator's seed is random (`IO.stdGenRef`'s initializer): a number
    // drawn from it is an input no plan observes.
    if slean_base::observe::on() {
        slean_base::observe::emit(&slean_base::observe::Event::Volatile { what: "randomness" });
    }
    let r = std_gen_ref();
    let state = StdGen::from_obj(r.get());
    let (v, state) = rand_nat_std(state, lo, hi);
    r.set(state.into_obj());
    v
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj};
    lean_obj::import! {
        fn f_l_mkstdgen(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_mkStdGen";
        pap fn p_l_instrandomgenstdgen_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instRandomGenStdGen___lam__0___boxed" / 1;
        pap fn p_l_instreprstdgen_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_instReprStdGen___lam__0___boxed" / 2;
        pap fn p_l_stdnext_0() -> lean_obj::closure::Closure = "l_stdNext" / 1;
        pap fn p_l_stdsplit_0() -> lean_obj::closure::Closure = "l_stdSplit" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("instInhabitedStdGen", module = "Init.Data.Random")] pub c_l_instinhabitedstdgen "instInhabitedStdGen" = { let v399_x_1 = nat(0); f_l_mkstdgen(&v399_x_1) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instRandomGenStdGen", module = "Init.Data.Random")] pub c_l_instrandomgenstdgen "instRandomGenStdGen" = {
        let v509_x_1 = obj(p_l_stdsplit_0());
        let v509_x_2 = obj(p_l_stdnext_0());
        let v509_x_3 = obj(p_l_instrandomgenstdgen_lam_0_boxed_0());
        ctor(0, [v509_x_3.clone(), v509_x_2.clone(), v509_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("instReprStdGen", module = "Init.Data.Random")] pub c_l_instreprstdgen "instReprStdGen" = { obj(p_l_instreprstdgen_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("stdRange", module = "Init.Data.Random")] pub c_l_stdrange "stdRange" = { let v7993_x_1 = nat(2147483562); let v7993_x_2 = nat(1); ctor(0, [v7993_x_2.clone(), v7993_x_1.clone()], 0).finish() } }
}
