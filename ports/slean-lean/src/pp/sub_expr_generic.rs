//! The monad-generic `SubExpr` helpers of Lean v4.36.0's
//! `src/Lean/PrettyPrinter/Delaborator/SubExpr.lean` (Copyright Microsoft Corporation, Apache
//! 2.0): `descend`, the `with*` navigators and `nextExtraPos`, on the caller's dictionaries
//! (`Monad`, `MonadReaderOf SubExpr`, `MonadWithReaderOf SubExpr`, `MonadLiftT MetaM`,
//! `MonadControlT MetaM`, `MonadStateOf HoleIterator`, `Inhabited α`), their continuations native
//! closures (elab-decl: the module whole; `getExpr`/`getPos`/`HoleIterator.toPos` are runtime's
//! ports, called through their symbols).

use lean_obj::closure::Closure;
use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::ProdApi as _;
use lean_types::init::prelude::{
    ApplicativeApi as _, BindApi as _, Monad, MonadApi as _, MonadReaderOf, Name, PureApi as _,
};
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::sub_expr::{SubExpr, SubExprApi as _};

/// `x >>= k` in the caller's monad, `k` a native closure over `caps`.
fn bind(
    monad: &Obj,
    x: Obj,
    caps: Vec<Obj>,
    k: impl Fn(&[Obj], Obj) -> Obj + Send + Sync + 'static,
) -> Obj {
    let monad = Monad::<Obj>::cast_ref(monad);
    let k = Closure::from_fn_with(caps, 1, move |c, mut args| k(c, args.remove(0)));
    Closure::cast_ref(monad.to_bind().bind()).apply4(Obj::boxed(0), Obj::boxed(0), x, k.into_obj())
}

/// `pure a` in the caller's monad.
fn pure(monad: &Obj, a: Obj) -> Obj {
    let monad = Monad::<Obj>::cast_ref(monad);
    Closure::cast_ref(monad.to_applicative().to_pure().pure()).apply2(Obj::boxed(0), a)
}

/// `withTheReader SubExpr f x` (`MonadWithReaderOf.withReader`, a one-method class: the method).
fn with_reader(wr: &Obj, f: Obj, x: Obj) -> Obj {
    Closure::cast_ref(wr).apply3(Obj::boxed(0), f, x)
}

/// `getExpr` (runtime's port, through its symbol).
fn get_expr(monad: &Obj, reader: &Obj) -> Obj {
    crate::pp::delab_consts::sub_expr_get_expr(
        Monad::from_obj(monad.clone()),
        MonadReaderOf::from_obj(reader.clone()),
    )
}

/// `getPos` (runtime's port, through its symbol).
fn get_pos(monad: &Obj, reader: &Obj) -> Obj {
    crate::pp::delab_consts::sub_expr_get_pos(
        Monad::from_obj(monad.clone()),
        MonadReaderOf::from_obj(reader.clone()),
    )
}

/// `fun cfg => { cfg with expr := e, pos := pos }` (`pos` the current one when `None`).
fn set_sub_expr(e: Expr, pos: Option<Nat>) -> Obj {
    let caps = match pos {
        Some(p) => vec![e.into_obj(), p.into_obj()],
        None => vec![e.into_obj()],
    };
    Closure::from_fn_with(caps, 1, |c, mut args| {
        let cfg = SubExpr::from_obj(args.remove(0));
        let pos = match c.get(1) {
            Some(p) => Nat::from_obj(p.clone()),
            None => cfg.pos().clone(),
        };
        SubExpr::mk(Expr::from_obj(c[0].clone()), pos).into_obj()
    })
    .into_obj()
}

/// `panic! "unreachable code has been reached"` at `decl` (`line:col` in this module), its value
/// `instInhabitedOfMonad`'s `pure default`.
fn unreachable(inhabited: &Obj, decl: &str, line: u64, col: u64) -> Obj {
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.PrettyPrinter.Delaborator.SubExpr"),
        &LString::new(decl),
        Nat::from_u64(line),
        Nat::from_u64(col),
        &LString::new("unreachable code has been reached"),
    );
    lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::<Obj>::from_obj(inhabited.clone()),
        msg,
    )
}

/// `instInhabitedOfMonad`: `⟨pure default⟩`.
fn inhabited_of_monad(monad: &Obj, inhabited: &Obj) -> Obj {
    slean_init::core_data::init::prelude::inst_inhabited_of_monad(
        Monad::from_obj(monad.clone()),
        lean_types::init::prelude::Inhabited::from_obj(inhabited.clone()),
    )
    .into_obj()
}

/// `descend child childIdx x`: `x` at `child`, the position pushed by `childIdx`.
fn descend_o(wr: Obj, child: Expr, child_idx: Nat, x: Obj) -> Obj {
    let f = Closure::from_fn_with(
        vec![child.into_obj(), child_idx.into_obj()],
        1,
        |c, mut args| {
            let cfg = SubExpr::from_obj(args.remove(0));
            let pos = crate::data::vocab::sub_expr::push(cfg.pos(), Nat::from_obj(c[1].take()));
            SubExpr::mk(Expr::from_obj(c[0].take()), pos).into_obj()
        },
    );
    with_reader(&wr, f.into_obj(), x)
}

/// `withAppFn x`: `descend (← getExpr).appFn! 0 x`.
fn with_app_fn_o(monad: Obj, reader: Obj, wr: Obj, x: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    bind(&monad, ge, vec![wr, x], |c, e| {
        let e = Expr::from_obj(e);
        descend_o(
            c[0].clone(),
            crate::data::vocab::expr::app_fn_bang(&e),
            Nat::small(0),
            c[1].clone(),
        )
    })
}

/// `withAppArg x`: `descend (← getExpr).appArg! 1 x`.
fn with_app_arg_o(monad: Obj, reader: Obj, wr: Obj, x: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    bind(&monad, ge, vec![wr, x], |c, e| {
        let e = Expr::from_obj(e);
        descend_o(
            c[0].clone(),
            crate::data::vocab::expr::app_arg_bang(&e),
            Nat::small(1),
            c[1].clone(),
        )
    })
}

lean_obj::import! {
    /// `Meta.inferType e` as a `MetaM` action.
    pap fn infer_type_pap(e: Expr) -> Closure = "l_Lean_Meta_inferType___boxed" / 6;
}

/// `withType x`: `descend (← Meta.inferType (← getExpr)) Pos.typeCoord x`, the type computed in
/// `MetaM` (`MonadLiftT MetaM`, a one-method class: the method).
fn with_type_o(monad: Obj, reader: Obj, wr: Obj, lift: Obj, x: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    bind(&monad, ge, vec![monad.clone(), wr, lift, x], |c, e| {
        let infer = infer_type_pap(Expr::from_obj(e)).into_obj();
        let lifted = Closure::cast_ref(&c[2]).apply2(Obj::boxed(0), infer);
        bind(&c[0], lifted, vec![c[1].clone(), c[3].clone()], |c, t| {
            descend_o(
                c[0].clone(),
                Expr::from_obj(t),
                crate::lean_globals::lean::sub_expr::TYPE_COORD
                    .get()
                    .clone(),
                c[1].clone(),
            )
        })
    })
}

/// `withAppFnArgs xf xa`: the fold of `xa` over the application's arguments, `xf` at its head.
fn with_app_fn_args_o(monad: Obj, reader: Obj, wr: Obj, xf: Obj, xa: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    let caps = vec![monad.clone(), reader, wr, xf, xa];
    bind(&monad, ge, caps, |c, e| {
        let e = Expr::from_obj(e);
        if !crate::data::vocab::expr::is_app(&e) {
            return c[3].clone();
        }
        let (monad, reader, wr, xf, xa) = (
            c[0].clone(),
            c[1].clone(),
            c[2].clone(),
            c[3].clone(),
            c[4].clone(),
        );
        let inner = with_app_fn_args_o(monad.clone(), reader.clone(), wr.clone(), xf, xa.clone());
        let acc = with_app_fn_o(monad.clone(), reader.clone(), wr.clone(), inner);
        bind(
            &monad,
            acc,
            vec![monad.clone(), reader, wr, xa],
            |c, acc| {
                let x = Closure::cast_ref(&c[3]).apply1(acc);
                with_app_arg_o(c[0].clone(), c[1].clone(), c[2].clone(), x)
            },
        )
    })
}

/// `withBoundedAppFnArgs maxArgs xf xa`: as `withAppFnArgs` over at most `maxArgs` outermost
/// arguments.
fn with_bounded_app_fn_args_o(
    monad: Obj,
    reader: Obj,
    wr: Obj,
    max_args: Nat,
    xf: Obj,
    xa: Obj,
) -> Obj {
    let ge = get_expr(&monad, &reader);
    let caps = vec![monad.clone(), reader, wr, max_args.into_obj(), xf, xa];
    bind(&monad, ge, caps, |c, e| {
        let e = Expr::from_obj(e);
        let max_args = Nat::from_obj(c[3].clone());
        let is_app = matches!(e.view(), ExprView::App { .. });
        if max_args.is_zero() || !is_app {
            return c[4].clone();
        }
        let (monad, reader, wr, xf, xa) = (
            c[0].clone(),
            c[1].clone(),
            c[2].clone(),
            c[4].clone(),
            c[5].clone(),
        );
        let inner = with_bounded_app_fn_args_o(
            monad.clone(),
            reader.clone(),
            wr.clone(),
            max_args.sub(&Nat::small(1)),
            xf,
            xa.clone(),
        );
        let acc = with_app_fn_o(monad.clone(), reader.clone(), wr.clone(), inner);
        bind(
            &monad,
            acc,
            vec![monad.clone(), reader, wr, xa],
            |c, acc| {
                let x = Closure::cast_ref(&c[3]).apply1(acc);
                with_app_arg_o(c[0].clone(), c[1].clone(), c[2].clone(), x)
            },
        )
    })
}

/// `withBoundedAppFn maxArgs xf`: `xf` at `e.getBoundedAppFn numArgs`, the position
/// `pushNaryFn numArgs` (`numArgs := min maxArgs e.getAppNumArgs`).
fn with_bounded_app_fn_o(monad: Obj, reader: Obj, wr: Obj, max_args: Nat, xf: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    let caps = vec![monad.clone(), reader, wr, max_args.into_obj(), xf];
    bind(&monad, ge, caps, |c, e| {
        let e = Expr::from_obj(e);
        let n = crate::data::vocab::expr::get_app_num_args(&e);
        let max_args = Nat::from_obj(c[3].clone());
        let num_args = if max_args.le(&n) { max_args } else { n };
        let gp = get_pos(&c[0], &c[1]);
        let caps = vec![
            c[2].clone(),
            e.into_obj(),
            num_args.into_obj(),
            c[4].clone(),
        ];
        bind(&c[0], gp, caps, |c, p| {
            let num_args = Nat::from_obj(c[2].clone());
            let new_pos = crate::data::vocab::sub_expr::push_nary_fn(&num_args, &Nat::from_obj(p));
            let e = Expr::from_obj(c[1].clone());
            let f = set_sub_expr(
                crate::data::vocab::expr::get_bounded_app_fn(num_args, &e),
                Some(new_pos),
            );
            with_reader(&c[0], f, c[3].clone())
        })
    })
}

/// `withBindingDomain x`: `descend (← getExpr).bindingDomain! 0 x`.
fn with_binding_domain_o(monad: Obj, reader: Obj, wr: Obj, x: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    bind(&monad, ge, vec![wr, x], |c, e| {
        let e = Expr::from_obj(e);
        descend_o(
            c[0].clone(),
            crate::data::vocab::expr::binding_domain_bang(&e),
            Nat::small(0),
            c[1].clone(),
        )
    })
}

/// `withBindingBody' n v x`: a local declaration `n` for the binder (`Meta.withLocalDecl`, through
/// `MonadControlT MetaM`), `b ← v fvar`, then `x b` in the instantiated body (child 1).
#[allow(clippy::too_many_arguments)]
fn with_binding_body_prime_o(
    monad: Obj,
    reader: Obj,
    wr: Obj,
    control: Obj,
    n: Name,
    v: Obj,
    x: Obj,
) -> Obj {
    let ge = get_expr(&monad, &reader);
    let caps = vec![monad.clone(), wr, control, n.into_obj(), v, x];
    bind(&monad, ge, caps, |c, e| {
        let e = Expr::from_obj(e);
        let k = Closure::from_fn_with(
            vec![
                c[0].clone(),
                c[1].clone(),
                e.clone().into_obj(),
                c[4].clone(),
                c[5].clone(),
            ],
            1,
            |c, mut args| {
                let fvar = args.remove(0);
                let vb = Closure::from_obj(c[3].take()).into_apply1(fvar.clone());
                let caps = vec![c[1].take(), c[2].take(), fvar, c[4].take()];
                bind(&c[0], vb, caps, |c, b| {
                    let e = Expr::from_obj(c[1].clone());
                    let body = slean_leanobj::instantiate::instantiate1(
                        &crate::data::vocab::expr::binding_body_bang(&e),
                        Expr::cast_ref(&c[2]),
                    );
                    let x = Closure::cast_ref(&c[3]).apply1(b);
                    descend_o(c[0].clone(), body, Nat::small(1), x)
                })
            },
        );
        crate::meta::generic::with_local_decl(
            lean_types::init::control::basic::MonadControlT::from_obj(c[2].clone()),
            Monad::from_obj(c[0].clone()),
            Name::from_obj(c[3].clone()),
            lean_types::lean::expr::BinderInfo::from_repr(
                crate::data::vocab::expr::binder_info(&e) as u8,
            ),
            crate::data::vocab::expr::binding_domain_bang(&e),
            k.into_obj(),
            lean_types::lean::local_context::LocalDeclKind::from_repr(0),
        )
    })
}

/// `withBindingBody n x`: `withBindingBody' n (fun _ => pure ()) (fun _ => x)`.
fn with_binding_body_o(monad: Obj, reader: Obj, wr: Obj, control: Obj, n: Name, x: Obj) -> Obj {
    let v = Closure::from_fn_with(vec![monad.clone()], 1, |c, _| pure(&c[0], Obj::boxed(0)));
    let k = Closure::from_fn_with(vec![x], 1, |c, _| c[0].take());
    with_binding_body_prime_o(monad, reader, wr, control, n, v.into_obj(), k.into_obj())
}

/// `withProj x`: `descend e 0 x` for the current `.proj _ _ e`.
fn with_proj_o(inhabited: Obj, monad: Obj, reader: Obj, wr: Obj, x: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    let dflt = inhabited_of_monad(&monad, &inhabited);
    bind(
        &monad,
        ge,
        vec![wr, x, dflt],
        |c, e| match Expr::from_obj(e).view() {
            ExprView::Proj { r#struct, .. } => {
                descend_o(c[0].clone(), r#struct.clone(), Nat::small(0), c[1].clone())
            }
            _ => unreachable(
                &c[2],
                "Lean.PrettyPrinter.Delaborator.SubExpr.withProj",
                110,
                34,
            ),
        },
    )
}

/// `withMDataExpr x`: `x` at the current `.mdata _ e`'s `e`, the position unchanged.
fn with_m_data_expr_o(inhabited: Obj, monad: Obj, reader: Obj, wr: Obj, x: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    let dflt = inhabited_of_monad(&monad, &inhabited);
    bind(
        &monad,
        ge,
        vec![wr, x, dflt],
        |c, e| match Expr::from_obj(e).view() {
            ExprView::Mdata { expr, .. } => {
                with_reader(&c[0], set_sub_expr(expr.clone(), None), c[1].clone())
            }
            _ => unreachable(
                &c[2],
                "Lean.PrettyPrinter.Delaborator.SubExpr.withMDataExpr",
                114,
                33,
            ),
        },
    )
}

/// `withLetVarType x`: `descend t 0 x` for the current `.letE _ t _ _ _`.
fn with_let_var_type_o(inhabited: Obj, monad: Obj, reader: Obj, wr: Obj, x: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    let dflt = inhabited_of_monad(&monad, &inhabited);
    bind(
        &monad,
        ge,
        vec![wr, x, dflt],
        |c, e| match Expr::from_obj(e).view() {
            ExprView::LetE { r#type, .. } => {
                descend_o(c[0].clone(), r#type.clone(), Nat::small(0), c[1].clone())
            }
            _ => unreachable(
                &c[2],
                "Lean.PrettyPrinter.Delaborator.SubExpr.withLetVarType",
                118,
                38,
            ),
        },
    )
}

/// `withLetValue x`: `descend v 1 x` for the current `.letE _ _ v _ _`.
fn with_let_value_o(inhabited: Obj, monad: Obj, reader: Obj, wr: Obj, x: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    let dflt = inhabited_of_monad(&monad, &inhabited);
    bind(
        &monad,
        ge,
        vec![wr, x, dflt],
        |c, e| match Expr::from_obj(e).view() {
            ExprView::LetE { value, .. } => {
                descend_o(c[0].clone(), value.clone(), Nat::small(1), c[1].clone())
            }
            _ => unreachable(
                &c[2],
                "Lean.PrettyPrinter.Delaborator.SubExpr.withLetValue",
                122,
                38,
            ),
        },
    )
}

/// `withLetBody x`: a let declaration for the current `.letE n t v b nondep`
/// (`Meta.withLetDecl`, through `MonadControlT MetaM`), then `descend (b.instantiate1 fvar) 2 x`.
fn with_let_body_o(inhabited: Obj, monad: Obj, reader: Obj, wr: Obj, control: Obj, x: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    let dflt = inhabited_of_monad(&monad, &inhabited);
    bind(
        &monad,
        ge,
        vec![monad.clone(), wr, control, x, dflt],
        |c, e| match Expr::from_obj(e).view() {
            ExprView::LetE {
                decl_name,
                r#type,
                value,
                body,
                nondep,
            } => {
                let k = Closure::from_fn_with(
                    vec![c[1].clone(), body.clone().into_obj(), c[3].clone()],
                    1,
                    |c, mut args| {
                        let fvar = args.remove(0);
                        let b = slean_leanobj::instantiate::instantiate1(
                            Expr::cast_ref(&c[1]),
                            Expr::cast_ref(&fvar),
                        );
                        descend_o(c[0].take(), b, Nat::small(2), c[2].take())
                    },
                );
                crate::meta::generic::with_let_decl(
                    lean_types::init::control::basic::MonadControlT::from_obj(c[2].clone()),
                    Monad::from_obj(c[0].clone()),
                    decl_name.clone(),
                    r#type.clone(),
                    value.clone(),
                    k.into_obj(),
                    nondep,
                    lean_types::lean::local_context::LocalDeclKind::from_repr(0),
                )
            }
            _ => unreachable(
                &c[4],
                "Lean.PrettyPrinter.Delaborator.SubExpr.withLetBody",
                126,
                43,
            ),
        },
    )
}

/// `withNaryFn x`: `x` at the application's head, the position `pushNaryFn e.getAppNumArgs`.
fn with_nary_fn_o(monad: Obj, reader: Obj, wr: Obj, x: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    bind(&monad, ge, vec![monad.clone(), reader, wr, x], |c, e| {
        let e = Expr::from_obj(e);
        let gp = get_pos(&c[0], &c[1]);
        bind(
            &c[0],
            gp,
            vec![c[2].clone(), e.into_obj(), c[3].clone()],
            |c, p| {
                let e = Expr::from_obj(c[1].clone());
                let new_pos = crate::data::vocab::sub_expr::push_nary_fn(
                    &crate::data::vocab::expr::get_app_num_args(&e),
                    &Nat::from_obj(p),
                );
                let f = set_sub_expr(crate::data::vocab::expr::get_app_fn(&e), Some(new_pos));
                with_reader(&c[0], f, c[2].clone())
            },
        )
    })
}

/// `withNaryArg argIdx x`: `x` at the application's argument `argIdx`, the position
/// `pushNaryArg args.size argIdx`.
fn with_nary_arg_o(monad: Obj, reader: Obj, wr: Obj, arg_idx: Nat, x: Obj) -> Obj {
    let ge = get_expr(&monad, &reader);
    let caps = vec![monad.clone(), reader, wr, arg_idx.into_obj(), x];
    bind(&monad, ge, caps, |c, e| {
        let args = crate::data::vocab::expr::get_app_args(Expr::from_obj(e));
        let gp = get_pos(&c[0], &c[1]);
        let caps = vec![c[2].clone(), args.into_obj(), c[3].clone(), c[4].clone()];
        bind(&c[0], gp, caps, |c, p| {
            let args = LArray::<Expr>::cast_ref(&c[1]);
            let arg_idx = Nat::from_obj(c[2].clone());
            let new_pos = crate::data::vocab::sub_expr::push_nary_arg(
                &Nat::from_u64(args.len() as u64),
                &arg_idx,
                &Nat::from_obj(p),
            );
            // `args[argIdx]!`: the default expression (with Lean's panic) out of range
            let arg = match arg_idx.to_small().and_then(|i| args.get(i)) {
                Some(a) => a.clone(),
                None => ::lean_obj::retype(slean_init::core_data::init::prelude::panic(
                    ::lean_obj::retype_ref(
                        crate::lean_globals::lean::expr::INST_INHABITED_EXPR.get(),
                    ),
                    LString::new("Error: index out of bounds"),
                )),
            };
            let f = set_sub_expr(arg, Some(new_pos));
            with_reader(&c[0], f, c[3].clone())
        })
    })
}

/// `nextExtraPos`: the hole iterator's position, the iterator advanced (`HoleIterator.next`).
fn next_extra_pos_o(monad: Obj, state: Obj) -> Obj {
    use lean_types::init::prelude::{MonadStateOf, MonadStateOfApi as _};
    use lean_types::lean::pretty_printer::delaborator::sub_expr::HoleIterator;
    let st = MonadStateOf::<Obj>::cast_ref(&state);
    let get = st.get().clone();
    bind(
        &monad,
        get,
        vec![monad.clone(), state.clone()],
        |c, iter| {
            let iter = HoleIterator::from_obj(iter);
            let pos = crate::pp::delab_consts::hole_iterator_to_pos(&iter);
            let st = MonadStateOf::<Obj>::cast_ref(&c[1]);
            // `modifyThe HoleIterator HoleIterator.next`: `modifyGet fun s => ((), s.next)`
            let f = Closure::from_fn_with(Vec::new(), 1, |_, mut args| {
                let s = HoleIterator::from_obj(args.remove(0));
                let next = crate::pp::delab_basic::entries::hole_iterator_next(s);
                lean_types::Prod::<Obj, HoleIterator>::new(Obj::boxed(0), next).into_obj()
            });
            let modify = Closure::cast_ref(st.modify_get()).apply2(Obj::boxed(0), f.into_obj());
            bind(&c[0], modify, vec![c[0].clone(), pos.into_obj()], |c, _| {
                pure(&c[0], c[1].clone())
            })
        },
    )
}

/// The port entries: the dictionaries typed as the generated signatures pass them.
pub mod entries {
    use super::*;
    use lean_types::init::control::basic::MonadControlT;
    use lean_types::init::prelude::MonadLiftT;
    use lean_types::init::prelude::{Inhabited, MonadStateOf, MonadWithReaderOf};

    type M = Monad<Obj>;
    type Rd = MonadReaderOf<Obj>;
    type Wr = MonadWithReaderOf<Obj>;
    type Ctl = MonadControlT<Obj, Obj>;

    /// `descend child childIdx x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.descend", erased = [0, 1], red_arg(x2, x3, x4, x5))]
    pub fn descend(wr: Wr, child: Expr, child_idx: Nat, x: Obj) -> Obj {
        descend_o(wr.into_obj(), child, child_idx, x)
    }
    /// `withAppFn x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withAppFn", erased = [0, 1], red_arg(x2, x3, x4, x5))]
    pub fn with_app_fn(monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
        with_app_fn_o(monad.into_obj(), reader.into_obj(), wr.into_obj(), x)
    }
    /// `withAppArg x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withAppArg", erased = [0, 1], red_arg(x2, x3, x4, x5))]
    pub fn with_app_arg(monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
        with_app_arg_o(monad.into_obj(), reader.into_obj(), wr.into_obj(), x)
    }
    /// `withType x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withType", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
    pub fn with_type(monad: M, reader: Rd, wr: Wr, lift: MonadLiftT<Obj, Obj>, x: Obj) -> Obj {
        with_type_o(
            monad.into_obj(),
            reader.into_obj(),
            wr.into_obj(),
            lift.into_obj(),
            x,
        )
    }
    /// `withAppFnArgs xf xa`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withAppFnArgs", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
    pub fn with_app_fn_args(monad: M, reader: Rd, wr: Wr, xf: Obj, xa: Obj) -> Obj {
        with_app_fn_args_o(monad.into_obj(), reader.into_obj(), wr.into_obj(), xf, xa)
    }
    /// `withBoundedAppFnArgs maxArgs xf xa`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withBoundedAppFnArgs", erased = [0, 1], red_arg(x2, x3, x4, x5, x6, x7))]
    pub fn with_bounded_app_fn_args(
        monad: M,
        reader: Rd,
        wr: Wr,
        max_args: Nat,
        xf: Obj,
        xa: Obj,
    ) -> Obj {
        with_bounded_app_fn_args_o(
            monad.into_obj(),
            reader.into_obj(),
            wr.into_obj(),
            max_args,
            xf,
            xa,
        )
    }
    /// `withBoundedAppFn maxArgs xf`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withBoundedAppFn", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
    pub fn with_bounded_app_fn(monad: M, reader: Rd, wr: Wr, max_args: Nat, xf: Obj) -> Obj {
        with_bounded_app_fn_o(
            monad.into_obj(),
            reader.into_obj(),
            wr.into_obj(),
            max_args,
            xf,
        )
    }
    /// `withBindingDomain x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withBindingDomain", erased = [0, 1], red_arg(x2, x3, x4, x5))]
    pub fn with_binding_domain(monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
        with_binding_domain_o(monad.into_obj(), reader.into_obj(), wr.into_obj(), x)
    }
    /// `withBindingBody' n v x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withBindingBody'", erased = [0, 1, 6], red_arg(x2, x3, x4, x5, x7, x8, x9))]
    pub fn with_binding_body_prime(
        monad: M,
        reader: Rd,
        wr: Wr,
        control: Ctl,
        n: Name,
        v: Obj,
        x: Obj,
    ) -> Obj {
        with_binding_body_prime_o(
            monad.into_obj(),
            reader.into_obj(),
            wr.into_obj(),
            control.into_obj(),
            n,
            v,
            x,
        )
    }
    /// `withBindingBody n x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withBindingBody", erased = [0, 1], red_arg(x2, x3, x4, x5, x6, x7))]
    pub fn with_binding_body(monad: M, reader: Rd, wr: Wr, control: Ctl, n: Name, x: Obj) -> Obj {
        with_binding_body_o(
            monad.into_obj(),
            reader.into_obj(),
            wr.into_obj(),
            control.into_obj(),
            n,
            x,
        )
    }
    /// `withProj x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withProj", erased = [0, 2], red_arg(x1, x3, x4, x5, x6))]
    pub fn with_proj(inhabited: Inhabited<Obj>, monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
        with_proj_o(
            inhabited.into_obj(),
            monad.into_obj(),
            reader.into_obj(),
            wr.into_obj(),
            x,
        )
    }
    /// `withMDataExpr x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withMDataExpr", erased = [0, 2], red_arg(x1, x3, x4, x5, x6))]
    pub fn with_m_data_expr(
        inhabited: Inhabited<Obj>,
        monad: M,
        reader: Rd,
        wr: Wr,
        x: Obj,
    ) -> Obj {
        with_m_data_expr_o(
            inhabited.into_obj(),
            monad.into_obj(),
            reader.into_obj(),
            wr.into_obj(),
            x,
        )
    }
    /// `withLetVarType x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withLetVarType", erased = [0, 2], red_arg(x1, x3, x4, x5, x6))]
    pub fn with_let_var_type(
        inhabited: Inhabited<Obj>,
        monad: M,
        reader: Rd,
        wr: Wr,
        x: Obj,
    ) -> Obj {
        with_let_var_type_o(
            inhabited.into_obj(),
            monad.into_obj(),
            reader.into_obj(),
            wr.into_obj(),
            x,
        )
    }
    /// `withLetValue x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withLetValue", erased = [0, 2], red_arg(x1, x3, x4, x5, x6))]
    pub fn with_let_value(inhabited: Inhabited<Obj>, monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
        with_let_value_o(
            inhabited.into_obj(),
            monad.into_obj(),
            reader.into_obj(),
            wr.into_obj(),
            x,
        )
    }
    /// `withLetBody x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withLetBody", erased = [0, 2], red_arg(x1, x3, x4, x5, x6, x7))]
    pub fn with_let_body(
        inhabited: Inhabited<Obj>,
        monad: M,
        reader: Rd,
        wr: Wr,
        control: Ctl,
        x: Obj,
    ) -> Obj {
        with_let_body_o(
            inhabited.into_obj(),
            monad.into_obj(),
            reader.into_obj(),
            wr.into_obj(),
            control.into_obj(),
            x,
        )
    }
    /// `withNaryFn x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withNaryFn", erased = [0, 1], red_arg(x2, x3, x4, x5))]
    pub fn with_nary_fn(monad: M, reader: Rd, wr: Wr, x: Obj) -> Obj {
        with_nary_fn_o(monad.into_obj(), reader.into_obj(), wr.into_obj(), x)
    }
    /// `withNaryArg argIdx x`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.withNaryArg", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
    pub fn with_nary_arg(monad: M, reader: Rd, wr: Wr, arg_idx: Nat, x: Obj) -> Obj {
        with_nary_arg_o(
            monad.into_obj(),
            reader.into_obj(),
            wr.into_obj(),
            arg_idx,
            x,
        )
    }
    /// `nextExtraPos`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.SubExpr.nextExtraPos", erased = [0], red_arg(x1, x2))]
    pub fn next_extra_pos(monad: M, state: MonadStateOf<Obj>) -> Obj {
        next_extra_pos_o(monad.into_obj(), state.into_obj())
    }
}
