//! `MatcherApp.transform` over the caller's monad `n` (`[MonadLiftT MetaM n] [MonadControlT MetaM n] [Monad n] [MonadError n]
//! [MonadEnv n] …`): each step of Lean's a step of `n`, as a monad that keeps no law sees them all. The continuations hold their
//! Lean values as captures (spec 003 FR13): the [`Ctx`] first, then what their step needs.

use super::transform::generic::with_user_names;
use super::transform::*;
use crate::core::rt::message::{indent_expr, of_name};
use crate::data::monad::{Dict, done, go_on};
use crate::m;
use crate::meta::basic::{MetaM, TransparencyMode};
use crate::meta_match::match_::matcher_info::exports as matcher_info;
use crate::meta_match::util::*;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Value};
use lean_types::init::control::basic::MonadControlT;
use lean_types::init::prelude::{Monad, MonadExceptOfApi, MonadLiftT, Name};
use lean_types::lean::environment::{LeanEnvironment, MonadEnv, MonadEnvApi};
use lean_types::lean::exception::{MonadError, MonadErrorApi};
use lean_types::lean::expr::Expr;
use lean_types::lean::level::Level;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::r#match::match_eqs_ext::{MatchEqns, MatchEqnsApi};
use lean_types::lean::meta::r#match::matcher_app::basic::{MatcherApp, MatcherAppApi};
use lean_types::lean::meta::r#match::matcher_app::transform::{
    TransformAltFVars, TransformAltFVarsApi,
};
use lean_types::lean::meta::r#match::matcher_info::{
    AltParamInfo, AltParamInfoApi, DiscrInfo, DiscrInfoApi, MatcherInfo, MatcherInfoApi,
};
use lean_types::monad::MetaFamily;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use std::sync::Arc;

/// What every step has: the instances, the callbacks, the matcher application and the flags; then what the steps before it found.
type Ctx = LArray<Obj>;

const LIFT: usize = 0;
const CTL: usize = 1;
const MONAD: usize = 2;
const MERR: usize = 3;
const MENV: usize = 4;
const ON_PARAMS: usize = 5;
const ON_MOTIVE: usize = 6;
const ON_ALT: usize = 7;
const ON_REMAINING: usize = 8;
const MA: usize = 9;
const USE_SPLITTER: usize = 10;
const ADD_EQUALITIES: usize = 11;
const NUM_DISCR_EQS: usize = 12;
const PARAMS2: usize = 13;
const DISCRS2: usize = 14;
const MOTIVE2: usize = 15;
const INFOS2: usize = 16;
const LEVELS: usize = 17;
const REMAINING2: usize = 18;
const EXTRA_EQUALITIES: usize = 19;
const MATCH_EQNS: usize = 20;

fn at(c: &Ctx, i: usize) -> &Obj {
    c.get(i).unwrap_or_else(|| unreachable!())
}
fn with(c: &Ctx, more: impl IntoIterator<Item = Obj>) -> Ctx {
    more.into_iter().fold(c.clone(), LArray::push)
}
fn dict(c: &Ctx) -> Dict {
    Dict::of(at(c, MONAD))
}
fn ma(c: &Ctx) -> &MatcherApp {
    MatcherApp::cast_ref(at(c, MA))
}
fn expr(o: &Obj) -> Expr {
    Expr::cast_ref(o).clone()
}
fn exprs(o: &Obj) -> Vec<Expr> {
    vec_of_array(LArray::<Expr>::cast_ref(o))
}
/// The elements of the arrays, one after the other, as `xs ++ ys`.
fn joined(arrays: &[&Obj]) -> Obj {
    LArray::from_vec(arrays.iter().flat_map(|a| exprs(a)).collect()).into_obj()
}

/// `x >>= f`: `f` gets the context, what's `held` and the result.
fn bind(
    c: &Ctx,
    x: Obj,
    held: impl IntoIterator<Item = Obj>,
    f: impl Fn(&Ctx, &mut [Obj], Obj) -> Obj + Send + Sync + 'static,
) -> Obj {
    let all = std::iter::once(c.clone().into_obj()).chain(held).collect();
    dict(c).bind_with(x, all, move |h, r| {
        let c = Ctx::from_obj(h[0].take());
        f(&c, &mut h[1..], r)
    })
}
/// A continuation of a telescope: it gets the variables and the body too.
fn under(
    c: &Ctx,
    held: Vec<Obj>,
    f: impl Fn(&Ctx, &mut [Obj], Obj, Obj) -> Obj + Send + Sync + 'static,
) -> Obj {
    let all = [vec![c.clone().into_obj()], held].concat();
    Closure::from_fn_with(all, 2, move |h, mut args| {
        let c = Ctx::from_obj(h[0].take());
        f(&c, &mut h[1..], args[0].take(), args[1].take())
    })
    .into_obj()
}
/// The `MetaM` action `f` on `held`, lifted.
fn lift(
    c: &Ctx,
    held: Vec<Obj>,
    f: impl Fn(&mut MetaM<'_>, &[Obj]) -> R<Obj> + Send + Sync + 'static,
) -> Obj {
    let act = Closure::from_monadic_fn_with::<MetaFamily>(held, 0, move |m, h, _| {
        f(m, h).map_err(Value::into_obj)
    });
    let lift = MonadLiftT::from_obj(at(c, LIFT).clone());
    slean_init::core_data::init::prelude::lift_m(lift, act.into_obj())
}
fn throw(c: &Ctx, msg: MessageData) -> Obj {
    let (monad, err) = (at(c, MONAD).clone(), at(c, MERR).clone());
    crate::env::exception::throw_error(Value::from_obj(monad), Value::from_obj(err), msg)
}
/// `forallBoundedTelescope ty (some max) k`.
fn forall_up_to(c: &Ctx, ty: &Obj, max: Nat, k: Obj) -> Obj {
    let (ctl, monad) = (at(c, CTL).clone(), at(c, MONAD).clone());
    let max = LOption::some(max);
    crate::meta::generic::forall_bounded_telescope(
        Value::from_obj(ctl),
        Value::from_obj(monad),
        expr(ty),
        max,
        k,
        false,
        false,
    )
}
/// `lambdaTelescope e k`.
fn lambda(c: &Ctx, e: &Expr, k: Obj) -> Obj {
    let (ctl, monad) = (at(c, CTL).clone(), at(c, MONAD).clone());
    let (ctl, monad) = (Value::from_obj(ctl), Value::from_obj(monad));
    crate::meta::generic::lambda_telescope(ctl, monad, e.clone(), k, false)
}
/// `prependError msg (check e)`.
fn checked(c: &Ctx, msg: MessageData, e: &Expr) -> Obj {
    let check = lift(c, vec![e.clone().into_obj()], |m, h| {
        crate::meta::check::check(m, &expr(&h[0]), TransparencyMode::All)?;
        Ok(Obj::boxed(0))
    });
    crate::meta::generic::map_meta_m(
        MonadControlT::cast_ref(at(c, CTL)),
        Monad::cast_ref(at(c, MONAD)),
        check,
        vec![msg.into_obj()],
        Arc::new(|m, h, check| {
            let msg = MessageData::cast_ref(&h[0]).clone();
            crate::meta_match::constructions::ctor_idx::prepend_error(m, msg, check)
        }),
    )
}

/// A loop's state, as the pairs that Lean's `do` makes of its parts.
fn tuple(parts: Vec<Obj>) -> Obj {
    let pair = |rest, first| Prod::<Obj, Obj>::new(first, rest).into_obj();
    parts.into_iter().rev().reduce(pair).expect("a state")
}
fn parts(mut s: Obj, n: usize) -> Vec<Obj> {
    let mut v = Vec::with_capacity(n);
    for _ in 1..n {
        let (first, rest) = Prod::<Obj, Obj>::from_obj(s).into_pair();
        v.push(first);
        s = rest;
    }
    v.push(s);
    v
}
fn pushed(xs: &mut Obj, x: Obj) -> Obj {
    LArray::<Obj>::from_obj(xs.take()).push(x).into_obj()
}
/// `Std.toStream xs`: the subarray of all of `xs`.
fn stream(xs: &Obj) -> Obj {
    let n = LArray::<Obj>::cast_ref(xs).len();
    let (start, stop) = (Nat::small(0).into_obj(), Nat::small(n).into_obj());
    slean_init::core_data::init::data::array::subarray::array_to_subarray_red_arg(
        xs.clone(),
        start,
        stop,
    )
}
/// The next element of each stream, the last one asked first: where one has none, those before it stay as they are.
fn next(streams: &mut [Obj]) -> Option<Vec<Obj>> {
    use slean_init::core_data::init::data::array::subarray::split::subarray_drop_red_arg;
    let mut found = Vec::with_capacity(streams.len());
    for s in streams.iter_mut().rev() {
        let c = s.ctor().expect("a Subarray");
        let [start, stop] = [1, 2].map(|i| small(Nat::cast_ref(c.field(i))));
        if stop <= start {
            return None;
        }
        found.push(LArray::<Obj>::cast_ref(c.field(0)).get(start)?.clone());
        *s = subarray_drop_red_arg(s.take(), &Nat::small(1).into_obj());
    }
    found.reverse();
    Some(found)
}

/// `matcherApp.transform useSplitter addEqualities onParams onMotive onAlt onRemaining`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export("Lean.Meta.MatcherApp.transform", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x9, x10, x11, x12, x13, x14, x15), red_arg_boxed)]
pub fn transform(
    inst_lift: MonadLiftT<Obj, Obj>,
    inst_ctl: MonadControlT<Obj, Obj>,
    inst_monad: Monad<Obj>,
    inst_error: MonadError<Obj>,
    inst_env: MonadEnv<Obj>,
    _inst_log: &lean_types::lean::log::MonadLog<Obj>,
    _inst_ctx: &lean_types::lean::message::AddMessageContext<Obj>,
    _inst_opts: &lean_types::lean::data::options::MonadOptions<Obj>,
    matcher_app: MatcherApp,
    use_splitter: bool,
    add_equalities: bool,
    on_params: Obj,
    on_motive: Obj,
    on_alt: Obj,
    on_remaining: Obj,
) -> Obj {
    let get_env = inst_env.get_env().clone();
    let c = LArray::from_vec(vec![
        inst_lift.into_obj(),
        inst_ctl.into_obj(),
        inst_monad.into_obj(),
        inst_error.into_obj(),
        inst_env.into_obj(),
        on_params,
        on_motive,
        on_alt,
        on_remaining,
        matcher_app.into_obj(),
    ]);
    // `let isCasesOn := isCasesOnRecursor (← getEnv) matcherApp.matcherName`
    bind(&c, get_env, [], move |c, _, env| {
        let name = ma(c).matcher_name().clone();
        let env = LeanEnvironment::from_obj(env);
        let cases_on = crate::core::aux_recursor::is_cases_on_recursor(env, name.clone());
        let flags = [use_splitter && !cases_on, add_equalities];
        let c = &with(c, flags.map(|f| Obj::boxed(f.into())));
        if cases_on {
            return bind(c, dict(c).pure(Nat::small(0).into_obj()), [], with_eqs);
        }
        let info = crate::meta_match::match_::matcher_info::generic::get_matcher_info_q(
            Value::from_obj(at(c, MONAD).clone()),
            Value::from_obj(at(c, MENV).clone()),
            name,
        );
        bind(c, info, [], |c, _, info| {
            let n = match LOption::<MatcherInfo>::cast_ref(&info).get() {
                Some(info) => dict(c).pure(matcher_info::get_num_discr_eqs(info).into_obj()),
                None => {
                    let name = of_name(ma(c).matcher_name());
                    throw(c, m!("matcher ", name, " has no MatchInfo found"))
                }
            };
            bind(c, n, [], with_eqs)
        })
    })
}

/// `xs.mapM f`.
fn map_m(c: &Ctx, f: Obj, xs: &Obj) -> Obj {
    slean_init::core_data::init::data::array::basic::array_map_m_unsafe(
        Value::from_obj(at(c, MONAD).clone()),
        f,
        LArray::from_obj(xs.clone()),
    )
}

/// What comes after `numDiscrEqs`: the parameters, the discriminants and the motive.
fn with_eqs(c: &Ctx, _: &mut [Obj], n: Obj) -> Obj {
    let on_params = at(c, ON_PARAMS).clone();
    let params = map_m(c, on_params, ma(c).params().as_obj());
    bind(&with(c, [n]), params, [], |c, _, params2| {
        let on_params = at(c, ON_PARAMS).clone();
        let discrs = map_m(c, on_params, ma(c).discrs().as_obj());
        bind(&with(c, [params2]), discrs, [], |c, _, discrs2| {
            let c = &with(c, [discrs2]);
            let motive = lambda(c, ma(c).motive(), under(c, Vec::new(), motive_body));
            bind(c, motive, [], with_motive)
        })
    })
}

/// The motive's body: a binder for each discriminant, or an error.
fn motive_body(c: &Ctx, _: &mut [Obj], args: Obj, body: Obj) -> Obj {
    let n = ma(c).discrs().len();
    let mut held = [args, body];
    if LArray::<Expr>::cast_ref(&held[0]).len() == n {
        return new_motive(c, &mut held, Obj::boxed(0));
    }
    let what = "unexpected matcher application, motive must be lambda expression with #";
    let error = throw(c, m!(what, n.to_string(), " arguments"));
    bind(c, error, held, new_motive)
}
/// `(motive', uElim, addHEqualities, discrInfos')` of the motive's variables and body.
fn new_motive(c: &Ctx, h: &mut [Obj], _: Obj) -> Obj {
    let args = h[0].take();
    let body = Closure::cast_ref(at(c, ON_MOTIVE)).apply2(args.clone(), h[1].take());
    bind(c, body, [args], |c, h, body| {
        let infos = ma(c).to_matcher_info().discr_infos().as_obj();
        let none = LArray::<Obj>::new().into_obj();
        let (discrs, infos) = (stream(at(c, DISCRS2)), stream(infos));
        let s = tuple(vec![body, none.clone(), none, discrs, infos]);
        let args = LArray::from_obj(h[0].clone());
        let all = dict(c).for_with(args, s, vec![c.clone().into_obj()], motive_round);
        bind(c, all, [h[0].take()], |c, h, s| {
            let s = parts(s, 5);
            let motive = lift(c, vec![h[0].take(), s[0].clone()], |m, h| {
                mk_lambda_fvars(m, &exprs(&h[0]), expr(&h[1])).map(Value::into_obj)
            });
            bind(c, motive, s, |c, s, motive| {
                let level = lift(c, vec![s[0].take()], |m, h| {
                    get_level(m, &expr(&h[0])).map(Value::into_obj)
                });
                let held = [motive, s[1].take(), s[2].take()];
                bind(c, level, held, |c, h, level| {
                    let [motive, eqs, infos] = [0, 1, 2].map(|i| h[i].take());
                    dict(c).pure(tuple(vec![motive, level, eqs, infos]))
                })
            })
        })
    })
}
/// A binder of the motive: before the body the equation with its discriminant, where one is asked for and there's none.
fn motive_round(d: &Dict, c: &[Obj], arg: Obj, s: Obj) -> Obj {
    let c = Ctx::cast_ref(&c[0]);
    let mut s = parts(s, 5);
    let Some(item) = next(&mut s[3..]) else {
        return d.pure(done(tuple(s)));
    };
    let named = DiscrInfo::cast_ref(&item[1]).h_name_q().get().is_some();
    if named || at(c, ADD_EQUALITIES).unbox() != Some(1) {
        return d.pure(go_on(as_it_is(s, &item[1])));
    }
    let proof = lift(c, vec![arg.clone()], |m, h| {
        crate::meta::infer_type::is_proof(m, &expr(&h[0])).map(|b| Obj::boxed(b.into()))
    });
    s.extend(item);
    s.push(arg);
    bind(c, proof, s, |c, s, proof| {
        if proof.unbox() == Some(1) {
            return dict(c).pure(go_on(as_it_is(s[..5].to_vec(), &s[6])));
        }
        let state = s[..5].to_vec();
        let heq = lift(c, vec![s[5].take(), s[7].take()], |m, h| {
            mk_eq_heq(m, expr(&h[0]), expr(&h[1])).map(Value::into_obj)
        });
        bind(c, heq, state, |c, s, heq| {
            let held = [vec![heq.clone()], s[1..].to_vec()].concat();
            let body = lift(c, vec![heq, s[0].take()], |m, h| {
                mk_arrow(m, expr(&h[0]), expr(&h[1])).map(Value::into_obj)
            });
            bind(c, body, held, |c, h, body| {
                let [heq, mut eqs, mut infos, discrs, given] = [0, 1, 2, 3, 4].map(|i| h[i].take());
                let is_heq = crate::data::util::recognizers::is_heq(Expr::cast_ref(&heq));
                let is_heq = LOption::some(lean_types::Boxed::new(is_heq)).into_obj();
                let named = DiscrInfo::mk(LOption::some(Name::from_obj(Obj::boxed(0))));
                let eqs = pushed(&mut eqs, is_heq);
                let infos = pushed(&mut infos, named.into_obj());
                dict(c).pure(go_on(tuple(vec![body, eqs, infos, discrs, given])))
            })
        })
    })
}
/// The state after a binder without a new equation.
fn as_it_is(mut s: Vec<Obj>, info: &Obj) -> Obj {
    s[1] = pushed(&mut s[1], LOption::<Obj>::none().into_obj());
    s[2] = pushed(&mut s[2], info.clone());
    tuple(s)
}

/// What comes after the motive: the levels, a proof by reflexivity for each new equation, and the alternatives.
fn with_motive(c: &Ctx, _: &mut [Obj], r: Obj) -> Obj {
    let mut r = parts(r, 4);
    let levels = ma(c).matcher_levels();
    let levels = match ma(c).to_matcher_info().u_elim_pos_q().get() {
        None => levels.clone(),
        Some(pos) => set_level(levels, pos, Level::from_obj(r[1].take())),
    };
    let levels = dict(c).pure(levels.into_obj());
    let c = &with(c, [r[0].take(), r[3].take()]);
    bind(c, levels, [r[2].take()], |c, h, levels| {
        let backwards = |xs: &Obj| {
            let xs = LArray::<Obj>::cast_ref(xs);
            LArray::<Obj>::from_vec(xs.as_slice().iter().rev().cloned().collect())
        };
        let c = &with(c, [levels]);
        let (none, zero) = (LArray::<Obj>::new().into_obj(), Nat::small(0).into_obj());
        let s = tuple(vec![none, zero, stream(backwards(&h[0]).as_obj())]);
        let discrs = backwards(at(c, DISCRS2));
        let refls = dict(c).for_with(discrs, s, vec![c.clone().into_obj()], refl_round);
        bind(c, refls, [], |c, _, s| {
            let mut s = parts(s, 3);
            let c = &with(c, [s[0].take(), s[1].take()]);
            match at(c, USE_SPLITTER).unbox() {
                Some(1) => by_splitter(c),
                _ => by_matcher(c),
            }
        })
    })
}
fn refl_round(d: &Dict, c: &[Obj], discr: Obj, s: Obj) -> Obj {
    let c = Ctx::cast_ref(&c[0]);
    let mut s = parts(s, 3);
    let Some(is_heq) = next(&mut s[2..]) else {
        return d.pure(done(tuple(s)));
    };
    let Some(is_heq) = LOption::<Obj>::cast_ref(&is_heq[0]).get() else {
        return d.pure(go_on(tuple(s)));
    };
    let is_heq = is_heq.unbox() == Some(1);
    let refl = lift(c, vec![discr], move |m, h| {
        let refl = if is_heq { mk_heq_refl } else { mk_eq_refl };
        refl(m, expr(&h[0])).map(Value::into_obj)
    });
    bind(c, refl, s, |c, s, refl| {
        let [mut refls, n, heqs] = [0, 1, 2].map(|i| s[i].take());
        let n = Nat::from_obj(n).add(&Nat::small(1)).into_obj();
        dict(c).pure(go_on(tuple(vec![pushed(&mut refls, refl), n, heqs])))
    })
}

/// The matcher or its splitter at the new levels, parameters, motive and discriminants.
fn head(c: &Ctx, name: &Name) -> Expr {
    let levels = vec_of_array(LArray::<Level>::cast_ref(at(c, LEVELS)));
    let e = mk_const(name.clone(), lean_types::List::from_vec(levels));
    let e = mk_app_n(e, &exprs(at(c, PARAMS2)));
    mk_app_n(mk_app_n(e, &[expr(at(c, MOTIVE2))]), &exprs(at(c, DISCRS2)))
}
/// `inferArgumentTypesN matcherApp.alts.size e`.
fn alt_types(c: &Ctx, e: Obj) -> Obj {
    let n = ma(c).alts().len();
    lift(c, vec![e], move |m, h| {
        crate::meta::infer_type::infer_argument_types_n(m, n, Expr::cast_ref(&h[0]))
            .map(Value::into_obj)
    })
}
/// `onAlt i ty fvars alt`, and what it gives over the variables `all`.
fn new_alt(c: &Ctx, i: usize, ty: Obj, fvars: TransformAltFVars, alt: Obj, all: Obj) -> Obj {
    let on_alt = Closure::cast_ref(at(c, ON_ALT));
    let alt = on_alt.apply4(Nat::small(i).into_obj(), ty, fvars.into_obj(), alt);
    bind(c, alt, [all], |c, h, alt| {
        lift(c, vec![h[0].take(), alt], |m, h| {
            mk_lambda_fvars(m, &exprs(&h[0]), expr(&h[1])).map(Value::into_obj)
        })
    })
}
/// The state of the next round, with the new alternative.
fn with_alt(c: &Ctx, s: &mut [Obj], alt: Obj) -> Obj {
    s[0] = pushed(&mut s[0], alt);
    dict(c).pure(go_on(tuple(s.iter_mut().map(Obj::take).collect())))
}
/// `remaining' ++ (← onRemaining matcherApp.remaining)`, and the new application.
fn finish(c: &Ctx, alts: Obj, name: Name) -> Obj {
    let remaining = ma(c).remaining().as_obj().clone();
    let remaining = Closure::cast_ref(at(c, ON_REMAINING)).apply1(remaining);
    bind(c, remaining, [alts, name.into_obj()], |c, h, remaining| {
        let all = |i| LArray::<Expr>::from_obj(at(c, i).clone());
        let infos = LArray::from_obj(at(c, INFOS2).clone());
        let info = ma(c).to_matcher_info().clone().with_discr_infos(infos);
        let new = ma(c).clone().with_to_matcher_info(info);
        let new = new
            .with_matcher_name(Name::from_obj(h[1].take()))
            .with_matcher_levels(LArray::from_obj(at(c, LEVELS).clone()))
            .with_params(all(PARAMS2))
            .with_motive(expr(at(c, MOTIVE2)))
            .with_discrs(all(DISCRS2))
            .with_alts(LArray::from_obj(h[0].take()))
            .with_remaining(LArray::from_obj(joined(&[at(c, REMAINING2), &remaining])));
        dict(c).pure(new.into_obj())
    })
}

/// The alternatives by the matcher itself.
fn by_matcher(c: &Ctx) -> Obj {
    let aux = head(c, ma(c).matcher_name());
    let what = "failed to transform matcher, type error when constructing new motive:";
    let right = checked(c, m!(what, indent_expr(&aux)), &aux);
    bind(c, right, [aux.into_obj()], |c, h, _| {
        bind(c, alt_types(c, h[0].take()), [], |c, _, types| {
            let alts = ma(c).alts();
            let counts = matcher_info::alt_num_params(ma(c).to_matcher_info().clone());
            let streams = [alts.as_obj(), counts.as_obj(), &types].map(stream);
            let s = [vec![LArray::<Obj>::new().into_obj()], streams.to_vec()].concat();
            let held = vec![c.clone().into_obj()];
            let all = dict(c).rounds(0, alts.len(), tuple(s), held, matcher_round);
            bind(c, all, [], |c, _, s| {
                finish(c, parts(s, 4)[0].take(), ma(c).matcher_name().clone())
            })
        })
    })
}
fn matcher_round(d: &Dict, c: &[Obj], i: usize, s: Obj) -> Obj {
    let c = Ctx::cast_ref(&c[0]);
    let mut s = parts(s, 4);
    let Some(mut item) = next(&mut s[1..]) else {
        return d.pure(done(tuple(s)));
    };
    let n = Nat::from_obj(item[1].take());
    let k = under(c, vec![item[0].take()], move |c, h, xs, ty| {
        let n = Nat::from_obj(at(c, EXTRA_EQUALITIES).clone());
        let k = under(c, vec![h[0].take(), xs], move |c, h, ys, ty| {
            // `lambdaTelescope alt fun xs _ => xs.mapM (·.fvarId!.getUserName)`
            let names = under(c, Vec::new(), |c, _, xs, _| {
                let name = Closure::from_fn_with([c.clone().into_obj()], 1, |c, x| {
                    lift(Ctx::cast_ref(&c[0]), x, |m, h| {
                        fvar_user_name(m, Expr::cast_ref(&h[0])).map(Value::into_obj)
                    })
                });
                map_m(c, name.into_obj(), &xs)
            });
            let names = lambda(c, Expr::cast_ref(&h[0]), names);
            let held = [h[0].take(), h[1].take(), ys, ty];
            bind(c, names, held, move |c, h, names| {
                let xs = h[1].take();
                let alt = instantiated(c, instantiate_lambda, h[0].take(), xs.clone());
                let held = [xs.clone(), h[2].take(), h[3].take()];
                let alt = bind(c, alt, held, move |c, h, alt| {
                    let all = joined(&[&h[0], &h[1]]);
                    let xs = LArray::<Expr>::from_obj(h[0].take());
                    let (none, ys) = (LArray::new(), LArray::from_obj(h[1].take()));
                    let fvars = TransformAltFVars::mk(xs.clone(), xs, none.clone(), none, ys);
                    new_alt(c, i, h[2].take(), fvars, alt, all)
                });
                let (ctl, monad) = (at(c, CTL).clone(), at(c, MONAD).clone());
                let (ctl, monad) = (Value::from_obj(ctl), Value::from_obj(monad));
                with_user_names(ctl, monad, Value::from_obj(xs), Value::from_obj(names), alt)
            })
        });
        forall_up_to(c, &ty, n, k)
    });
    bind(c, forall_up_to(c, &item[2], n, k), s, with_alt)
}
/// `instantiateForall e xs` or `instantiateLambda e xs`.
fn instantiated(
    c: &Ctx,
    by: fn(&mut MetaM<'_>, &Expr, &[Expr]) -> R<Expr>,
    e: Obj,
    xs: Obj,
) -> Obj {
    lift(c, vec![e, xs], move |m, h| {
        by(m, Expr::cast_ref(&h[0]), &exprs(&h[1])).map(Value::into_obj)
    })
}

fn eqns(c: &Ctx) -> &MatchEqns {
    MatchEqns::cast_ref(at(c, MATCH_EQNS))
}
/// The alternatives by the matcher's splitter.
fn by_splitter(c: &Ctx) -> Obj {
    let aux = head(c, ma(c).matcher_name());
    let what = "failed to transform matcher, type error when constructing new pre-splitter motive:";
    let right = checked(c, m!(what, indent_expr(&aux), "\nfailed with"), &aux);
    bind(c, right, [aux.into_obj()], |c, h, _| {
        bind(c, alt_types(c, h[0].take()), [], |c, _, types| {
            let name = ma(c).matcher_name().clone().into_obj();
            let eqns = lift(c, vec![name], |m, h| {
                let name = Name::cast_ref(&h[0]);
                crate::meta_match::match_::match_eqs::get_equations_for_impl(m, name)
                    .map(Value::into_obj)
            });
            bind(c, eqns, [types], |c, h, eqns| {
                at_splitter(&with(c, [eqns]), h[0].take())
            })
        })
    })
}
fn at_splitter(c: &Ctx, orig_types: Obj) -> Obj {
    let aux = head(c, eqns(c).splitter_name());
    let what = "failed to transform matcher, type error when constructing splitter motive:";
    let right = checked(c, m!(what, indent_expr(&aux), "\nfailed with"), &aux);
    bind(c, right, [orig_types, aux.into_obj()], |c, h, _| {
        bind(
            c,
            alt_types(c, h[1].take()),
            [h[0].take()],
            |c, h, types| {
                let alts = ma(c).alts();
                let infos = ma(c).to_matcher_info().alt_infos().as_obj();
                let splitter_infos = eqns(c).splitter_match_info().alt_infos().as_obj();
                let streams = [alts.as_obj(), infos, splitter_infos, &h[0], &types].map(stream);
                let s = [vec![LArray::<Obj>::new().into_obj()], streams.to_vec()].concat();
                let held = vec![c.clone().into_obj()];
                let all = dict(c).rounds(0, alts.len(), tuple(s), held, splitter_round);
                bind(c, all, [], |c, _, s| {
                    finish(c, parts(s, 6)[0].take(), eqns(c).splitter_name().clone())
                })
            },
        )
    })
}
fn splitter_round(d: &Dict, c: &[Obj], i: usize, s: Obj) -> Obj {
    let c = Ctx::cast_ref(&c[0]);
    let mut s = parts(s, 6);
    let Some(item) = next(&mut s[1..]) else {
        return d.pure(done(tuple(s)));
    };
    let info = AltParamInfo::cast_ref(&item[1]).clone();
    if small(info.num_overlaps()) != 0 {
        let what = "assertion violation: altInfo.numOverlaps = 0\n      ";
        assertion_violation(what, 361, 6);
        // (the default of what a round gives)
        let none = LArray::<Obj>::new().into_obj();
        let s = [vec![none.clone()], vec![stream(&none); 5]].concat();
        return d.pure(done(tuple(s)));
    }
    let held = [0, 1, 2, 4].map(|i| item[i].clone()).to_vec();
    let k = under(c, held, move |c, h, ys, args| {
        splitter_alt(c, i, h, ys, args)
    });
    let (ctl, monad) = (at(c, CTL).clone(), at(c, MONAD).clone());
    let (ctl, monad) = (Value::from_obj(ctl), Value::from_obj(monad));
    let alt = forall_alt_telescope_prime(monad, ctl, expr(&item[3]), info, k);
    bind(c, alt, s, with_alt)
}
/// An alternative by its fields `ys` and its arguments: `h` has it, its shape, the splitter's and its type there.
fn splitter_alt(c: &Ctx, i: usize, h: &mut [Obj], ys: Obj, args: Obj) -> Obj {
    let info = AltParamInfo::cast_ref(&h[2]);
    if LArray::<Expr>::cast_ref(&ys).len() != small(info.num_fields()) {
        let what = "assertion violation: ys.size == splitterAltInfo.numFields\n        ";
        assertion_violation(what, 363, 8);
        return dict(c).pure(default_expr().into_obj());
    }
    // (the splitter can have one where the matcher has none, as when it eliminates the variables of `n@5`)
    let thunk = info.has_unit_thunk();
    let ty = instantiated(c, instantiate_forall, h[3].take(), ys.clone());
    let held = [h[0].take(), h[2].take(), ys, args];
    bind(c, ty, held, move |c, h, ty| {
        let ty = if thunk {
            let unit = arr(vec![mk_const0(UNIT_UNIT.get())]);
            instantiated(c, instantiate_forall, ty, unit)
        } else {
            dict(c).pure(ty)
        };
        let held: Vec<Obj> = h.iter_mut().map(Obj::take).collect();
        bind(c, ty, held, move |c, h, ty| splitter_alt_of(c, i, h, &ty))
    })
}
/// The splitter's own parameters come behind the fields: `ys2` for the overlaps, `ys3` for `numDiscrEqs`, `ys4` for the new equations.
fn splitter_alt_of(c: &Ctx, i: usize, h: &mut [Obj], ty: &Obj) -> Obj {
    let info = AltParamInfo::cast_ref(&h[1]).clone();
    let held = [0, 2, 3].map(|i| h[i].take()).to_vec();
    let k = under(c, held, move |c, h, ys2, ty| {
        let held = [h.to_vec(), vec![ys2]].concat();
        let k = under(c, held, move |c, h, ys3, ty| {
            let held = [h.to_vec(), vec![ys3]].concat();
            let k = under(c, held, move |c, h, ys4, ty| {
                splitter_leaf(c, i, h, ys4, ty)
            });
            forall_up_to(c, &ty, Nat::from_obj(at(c, EXTRA_EQUALITIES).clone()), k)
        });
        forall_up_to(c, &ty, Nat::from_obj(at(c, NUM_DISCR_EQS).clone()), k)
    });
    let alt = forall_up_to(c, ty, info.num_overlaps().clone(), k);
    let thunk = info.has_unit_thunk();
    bind(c, alt, [], move |c, _, alt| {
        if !thunk {
            return dict(c).pure(alt);
        }
        // (`Function.const` keeps the `x : Unit` out of the context)
        lift(c, vec![alt], |m, h| {
            let args = [mk_const0(UNIT.get()), expr(&h[0])];
            mk_app_m(m, FUNCTION_CONST.get(), &args).map(Value::into_obj)
        })
    })
}
/// `h`: the alternative, `ys`, `args`, `ys2` and `ys3`.
fn splitter_leaf(c: &Ctx, i: usize, h: &mut [Obj], ys4: Obj, ty: Obj) -> Obj {
    let given = joined(&[&h[2], &h[4]]);
    let alt = instantiated(c, instantiate_lambda, h[0].take(), given);
    let other = Closure::from_fn_with([c.clone().into_obj()], 1, |c, _| {
        let what =
            "unexpected matcher application, insufficient number of parameters in alternative";
        throw(Ctx::cast_ref(&c[0]), m!(what))
    });
    let merr = MonadError::<Obj>::cast_ref(at(c, MERR));
    let try_catch = Closure::cast_ref(merr.to_monad_except_of().try_catch());
    let alt = try_catch.apply3(Obj::boxed(0), alt, other.into_obj());
    let held = [h[1..].to_vec(), vec![ys4, ty]].concat();
    bind(c, alt, held, move |c, h, alt| {
        let all = joined(&[&h[0], &h[2], &h[3], &h[4]]);
        let [args, ys, ys2, ys3, ys4, ty] = [1, 0, 2, 3, 4, 5].map(|i| h[i].take());
        let [args, ys, ys2, ys3, ys4] = [args, ys, ys2, ys3, ys4].map(LArray::from_obj);
        let fvars = TransformAltFVars::mk(args, ys, ys2, ys3, ys4);
        new_alt(c, i, ty, fvars, alt, all)
    })
}
fn arr(v: Vec<Expr>) -> Obj {
    LArray::from_vec(v).into_obj()
}

/// `forallAltTelescope' origAltType altInfo k`: `Match.forallAltVarsTelescope` lifted to `n`
/// (`map2MetaM`), `k ys args` getting the fields and the alternative's arguments.
#[lean_obj::lean_export("_private.Lean.Meta.Match.MatcherApp.Transform.0.Lean.Meta.MatcherApp.forallAltTelescope'", erased = [0, 3], red_arg(x1, x2, x4, x5, x6))]
pub fn forall_alt_telescope_prime(
    monad: Monad<Obj>,
    ctl: MonadControlT<Obj, Obj>,
    orig_alt_type: Expr,
    alt_info: AltParamInfo,
    k: Obj,
) -> Obj {
    let f = Closure::from_fn_with(
        vec![k, orig_alt_type.into_obj(), alt_info.into_obj()],
        1,
        |fcaps, args| {
            let rib = args.into_iter().next().expect("runInBase");
            let acaps = vec![rib, fcaps[0].take(), fcaps[1].take(), fcaps[2].take()];
            Closure::from_monadic_fn_with::<MetaFamily>(acaps, 0, |m, a, _| {
                let (rib, k) = (&a[0], &a[1]);
                crate::meta_match::match_::alt_telescopes::forall_alt_vars_telescope(
                    m,
                    Expr::cast_ref(&a[2]),
                    AltParamInfo::cast_ref(&a[3]),
                    &mut |m, ys, args, _mask, _body_type| {
                        let kb = Closure::cast_ref(k).apply(vec![arr(ys), arr(args)]);
                        let action = Closure::cast_ref(rib).apply(vec![Obj::boxed(0), kb]);
                        crate::meta::generic::run(m, action)
                    },
                )
                .map_err(Value::into_obj)
            })
            .into_obj()
        },
    );
    crate::meta::generic::control_at(&ctl, &monad, f)
}
