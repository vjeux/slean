//! spec 014 FR43: Lean v4.34.1's in-kernel native reduction (`reduce_native`,
//! src/kernel/type_checker.cpp). `Lean.reduceBool c` and `Lean.reduceNat c` are the value of
//! `c`'s compiled code, which the loader runs (the kernel on `addDecl` asks Lean's IR
//! interpreter): in `whnf`, in the lazy delta reduction of a comparison and so in `Kernel.isDefEq`,
//! as Lean v4.34.1's tests/elab/kernel1.lean and reduceBool.lean use it.

use slean_kernel::nbe::{Buffers, Query, QueryAnswer, QueryTerms, Worker};
use slean_kernel::{EnvLoader, Failure, Loading, NativeError, NativeValue, NoLoader};
use slean_term::decl::{
    AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal,
    ExportDecl, InductiveVal, ReducibilityHints,
};
use slean_term::{BinderInfo, ExprId, Local, NameId, Terms, TermsMut};

/// Runs no constant's code but answers as the test says: `g`'s code computes `true` (its
/// definition says `false`: the kernel takes the code's value), `f`'s computes 42 (its definition
/// says 41), `bad`'s fails.
struct Compiled;

impl EnvLoader for Compiled {
    fn load(
        &self,
        _: NameId,
        _: &mut Local<'_>,
    ) -> Result<Option<slean_term::decl::ConstantInfo>, String> {
        Ok(None)
    }

    fn eval_native(
        &self,
        name: NameId,
        nat: bool,
        local: &Local<'_>,
    ) -> Result<NativeValue, NativeError> {
        match (local.name_to_string(name).as_str(), nat) {
            ("g", false) => Ok(NativeValue::Bool(true)),
            ("f", true) => Ok(NativeValue::Nat(42u32.into())),
            ("bad", _) => Err(NativeError::Refused("unknown declaration 'bad'".into())),
            (n, _) => panic!("asked for {n}"),
        }
    }
}

struct Fixture {
    store: slean_term::Frozen,
    decls: Vec<ExportDecl>,
    terms: Terms5,
}

/// `Lean.reduceBool g`, `Lean.reduceNat f`, `Bool.true`, `Bool.false`, `42`, `c` (a definition
/// whose value is `Lean.reduceNat f`), `Lean.reduceBool bad`, `Lean.reduceBool (id g)`.
struct Terms5 {
    rb_g: ExprId,
    rn_f: ExprId,
    tt: ExprId,
    ff: ExprId,
    lit42: ExprId,
    c: ExprId,
    rb_bad: ExprId,
    rb_id_g: ExprId,
}

fn fixture() -> Fixture {
    let store = slean_term::Store::new();
    let (decls, terms) = {
        let mut b = store.builder();
        let n = |b: &mut slean_term::Builder<'_>, s: &str| b.mk_name_from_dotted(s);
        let (nat, zero, succ) = (
            n(&mut b, "Nat"),
            n(&mut b, "Nat.zero"),
            n(&mut b, "Nat.succ"),
        );
        let (bool_, bfalse, btrue) = (
            n(&mut b, "Bool"),
            n(&mut b, "Bool.false"),
            n(&mut b, "Bool.true"),
        );
        let (rbool, rnat) = (n(&mut b, "Lean.reduceBool"), n(&mut b, "Lean.reduceNat"));
        let (g, f, c, bad, id, x) = (
            n(&mut b, "g"),
            n(&mut b, "f"),
            n(&mut b, "c"),
            n(&mut b, "bad"),
            n(&mut b, "id"),
            n(&mut b, "x"),
        );
        let ty = {
            let one = b.mk_succ(slean_term::LevelId::ZERO);
            b.mk_sort(one)
        };
        let k =
            |b: &mut slean_term::Builder<'_>, n: NameId| b.mk_const(n, slean_term::LevelsId::EMPTY);
        let (e_nat, e_bool) = (k(&mut b, nat), k(&mut b, bool_));
        let d = BinderInfo::Default;
        let nat_nat = b.mk_pi(x, e_nat, e_nat, d);
        let bool_bool = b.mk_pi(x, e_bool, e_bool, d);
        let cval = |name, ty| ConstantVal {
            name,
            level_params: vec![],
            ty,
        };
        let ind = |name, ctors: Vec<NameId>| InductiveVal {
            cval: cval(name, ty),
            num_params: 0,
            num_indices: 0,
            all: vec![name],
            ctors,
            num_nested: 0,
            is_rec: name == nat,
            is_unsafe: false,
            is_reflexive: false,
        };
        let ctor = |name, ty, induct, cidx, num_fields| ConstructorVal {
            cval: cval(name, ty),
            induct,
            cidx,
            num_params: 0,
            num_fields,
            is_unsafe: false,
        };
        let def = |name, ty, value| {
            ExportDecl::Constant(ConstantInfo::Defn(DefinitionVal {
                cval: cval(name, ty),
                value,
                hints: ReducibilityHints::Regular(1),
                safety: DefinitionSafety::Safe,
                all: vec![name],
            }))
        };
        let axiom = |name, ty| {
            ExportDecl::Constant(ConstantInfo::Axiom(AxiomVal {
                cval: cval(name, ty),
                is_unsafe: false,
            }))
        };
        let (tt, ff) = (k(&mut b, btrue), k(&mut b, bfalse));
        let (e_rbool, e_rnat) = (k(&mut b, rbool), k(&mut b, rnat));
        let (e_g, e_f, e_bad, e_id) = (k(&mut b, g), k(&mut b, f), k(&mut b, bad), k(&mut b, id));
        let lit41 = b.mk_nat_small(41);
        let lit42 = b.mk_nat_small(42);
        let rn_f = b.mk_app(e_rnat, e_f);
        let id_body = {
            let v0 = b.mk_bvar(0);
            b.mk_lam(x, e_bool, v0, d)
        };
        let decls = vec![
            ExportDecl::Inductive {
                types: vec![ind(bool_, vec![bfalse, btrue])],
                ctors: vec![
                    ctor(bfalse, e_bool, bool_, 0, 0),
                    ctor(btrue, e_bool, bool_, 1, 0),
                ],
                recs: vec![],
            },
            ExportDecl::Inductive {
                types: vec![ind(nat, vec![zero, succ])],
                ctors: vec![ctor(zero, e_nat, nat, 0, 0), ctor(succ, nat_nat, nat, 1, 1)],
                recs: vec![],
            },
            axiom(rbool, bool_bool),
            axiom(rnat, nat_nat),
            def(g, e_bool, ff),
            def(f, e_nat, lit41),
            def(bad, e_bool, tt),
            def(c, e_nat, rn_f),
            def(id, bool_bool, id_body),
        ];
        let e_c = k(&mut b, c);
        let rb_g = b.mk_app(e_rbool, e_g);
        let rb_bad = b.mk_app(e_rbool, e_bad);
        let id_g = b.mk_app(e_id, e_g);
        let rb_id_g = b.mk_app(e_rbool, id_g);
        let terms = Terms5 {
            rb_g,
            rn_f,
            tt,
            ff,
            lit42,
            c: e_c,
            rb_bad,
            rb_id_g,
        };
        (decls, terms)
    };
    Fixture {
        store: store.freeze(),
        decls,
        terms,
    }
}

fn query<L: EnvLoader>(
    fx: &Fixture,
    loading: &Loading<L>,
    q: Query,
    args: Vec<ExprId>,
) -> slean_kernel::R<(QueryAnswer, String)> {
    let env = slean_kernel::build_env(&fx.store, &fx.decls).expect("the environment");
    let mut w: Worker<'_, true, false, L> =
        Worker::with_loader(&fx.store, &env, Buffers::small(), loading);
    let a = w.query(q, |_| QueryTerms {
        args,
        ..Default::default()
    })?;
    let shown = match a {
        QueryAnswer::Term(t) => match w.terms().expr_view(t) {
            slean_term::ExprView::Nat(slean_term::NatValue::Small(k)) => k.to_string(),
            v => format!("{v:?}"),
        },
        QueryAnswer::Bool(b) => b.to_string(),
    };
    Ok((a, shown))
}

/// spec 014 FR43: the compiled code's values decide `Kernel.isDefEq` and `Kernel.whnf`, through
/// a definition that unfolds to them too; an argument that is not a constant is no native
/// reduction.
#[test]
fn reduce_bool_and_reduce_nat_take_the_compiled_code_s_value() {
    let fx = fixture();
    let t = &fx.terms;
    let loading = Loading::new(Compiled);
    let is_def_eq = |a, b| match query(&fx, &loading, Query::IsDefEq, vec![a, b]) {
        Ok((QueryAnswer::Bool(r), _)) => r,
        r => panic!("{r:?}"),
    };
    assert!(is_def_eq(t.rb_g, t.tt), "g's code computes true");
    assert!(!is_def_eq(t.rb_g, t.ff));
    assert!(is_def_eq(t.tt, t.rb_g), "either side");
    assert!(is_def_eq(t.rn_f, t.lit42), "f's code computes 42");
    assert!(is_def_eq(t.c, t.lit42), "c unfolds to Lean.reduceNat f");
    assert!(is_def_eq(t.lit42, t.c));
    assert!(
        !is_def_eq(t.rb_id_g, t.tt),
        "Lean.reduceBool (id g) is not a native reduction: it is stuck"
    );
    let (_, whnf) = query(&fx, &loading, Query::Whnf, vec![t.rn_f]).expect("a term");
    assert_eq!(whnf, "42");
}

/// spec 014 FR43: an error of the compiled code refuses with its message (Lean's kernel throws
/// it, `Kernel.Exception.other`); with no compiled code to run (an export's check), the check
/// declines.
#[test]
fn native_reduction_fails_as_the_code_fails_and_declines_without_code() {
    let fx = fixture();
    let t = &fx.terms;
    let e = query(
        &fx,
        &Loading::new(Compiled),
        Query::IsDefEq,
        vec![t.rb_bad, t.tt],
    )
    .expect_err("the code fails");
    assert_eq!(e.failure(), Failure::Reject);
    assert_eq!(e.to_string(), "unknown declaration 'bad'");
    let e =
        query(&fx, &Loading::new(NoLoader), Query::Whnf, vec![t.rb_g]).expect_err("no code to run");
    assert_eq!(e.failure(), Failure::Decline);
}
