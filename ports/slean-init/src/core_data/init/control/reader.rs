//! Init/Control/Reader.lean (Lean 4, Apache 2.0) (spec 002 FR29).

use crate::core_data::init::prelude::reader_t_inst_applicative_of_monad_red_arg;
use lean_obj::closure::Closure;
use lean_obj::{Obj, Value};
use lean_types::init::control::basic::{Alternative, AlternativeApi as _};
use lean_types::init::prelude::Monad;

/// `instance [Alternative m] [Monad m] : Alternative (ReaderT ρ m)`: `ReaderT`'s applicative over
/// the monad, `failure := fun _ => failure` (`ReaderT.failure`) and `orElse x₁ x₂ := fun r =>
/// x₁ r <|> x₂ () r` (`ReaderT.orElse`).
#[lean_obj::lean_export("ReaderT.instAlternativeOfMonad", erased = [0, 1], red_arg(x2, x3))]
pub fn reader_t_inst_alternative_of_monad(
    alt: Alternative<Obj>,
    monad: Monad<Obj>,
) -> Alternative<Obj> {
    let app = reader_t_inst_applicative_of_monad_red_arg(monad.into_obj());
    let alt = alt.into_obj();
    // `fun α _ => failure`.
    let failure = Closure::from_fn_with(vec![alt.clone()], 2, |c, _| {
        Closure::cast_ref(Alternative::<Obj>::cast_ref(&c[0]).failure()).apply1(Obj::boxed(0))
    });
    // `fun α x₁ x₂ r => x₁ r <|> fun u => x₂ u r`.
    let or_else = Closure::from_fn_with(vec![alt], 4, |c, mut a| {
        let r = a.pop().expect("r");
        let x2 = a.pop().expect("x₂");
        let x1 = a.pop().expect("x₁");
        let x1r = Closure::from_obj(x1).into_apply1(r.clone());
        let k = Closure::from_fn_with(vec![x2, r], 1, |c2, mut u| {
            Closure::from_obj(c2[0].take()).into_apply2(u.pop().expect("u"), c2[1].take())
        });
        Closure::cast_ref(Alternative::<Obj>::cast_ref(&c[0]).or_else()).apply3(
            Obj::boxed(0),
            x1r,
            k.into_obj(),
        )
    });
    Alternative::from_obj(
        Obj::new_ctor(0, [app, failure.into_obj(), or_else.into_obj()], 0).finish(),
    )
}
