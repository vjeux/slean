//! slean_kernel_lean::codec: a term of Lean's that goes into a store and comes back is the same term.

use lean_obj::Nat;
use lean_obj::{LArray, LString, Value as _};
use lean_types::ProdApi as _;
use lean_types::init::prelude::Name;
use lean_types::init::system::file_path::{FilePath, FilePathApi as _};
use lean_types::lean::data::kv_map::{DataValue, KVMap, KVMapApi as _};
use lean_types::lean::declaration::*;
use lean_types::lean::environment::ModuleDataApi as _;
use lean_types::lean::expr::{BinderInfo, LiteralApi};
use lean_types::lean::expr::{Expr, ExprView, Literal, LiteralView};
use lean_types::lean::level::Level;
use lean_types::prelude::*;
use lean_types::{List, Prod};
use slean_kernel_lean::nbe_bridge::there_and_back;
use slean_term::decl;
use slean_term::{
    ExprId, ExprView as TermView, LevelId, LevelView as LevelTermView, NameId, NameView, NatValue,
    Terms,
};
use std::collections::HashSet;
use std::path::Path;

/// Whether `a` and `b` are the same term, names and infos of binders and metadata included, which Lean's `==` leaves out.
fn same_expr(a: &Expr, b: &Expr, seen: &mut HashSet<(usize, usize)>) -> bool {
    let mut todo = vec![(a.clone(), b.clone())];
    while let Some((a, b)) = todo.pop() {
        if !seen.insert((a.as_obj().addr(), b.as_obj().addr())) {
            continue;
        }
        use ExprView::*;
        let same = match (a.view(), b.view()) {
            (Bvar { de_bruijn_index: i }, Bvar { de_bruijn_index: j }) => i == j,
            (Fvar { fvar_id: x }, Fvar { fvar_id: y }) => x == y,
            (Mvar { mvar_id: x }, Mvar { mvar_id: y }) => x == y,
            (Sort { u }, Sort { u: v }) => u == v,
            (
                Const { decl_name, us },
                Const {
                    decl_name: n,
                    us: vs,
                },
            ) => decl_name == n && us.iter().eq(vs.iter()),
            (App { r#fn, arg }, App { r#fn: g, arg: x }) => {
                todo.extend([(r#fn.clone(), g.clone()), (arg.clone(), x.clone())]);
                true
            }
            (
                Lam {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                },
                Lam {
                    binder_name: n,
                    binder_type: t,
                    body: b,
                    binder_info: i,
                },
            )
            | (
                ForallE {
                    binder_name,
                    binder_type,
                    body,
                    binder_info,
                },
                ForallE {
                    binder_name: n,
                    binder_type: t,
                    body: b,
                    binder_info: i,
                },
            ) => {
                todo.extend([(binder_type.clone(), t.clone()), (body.clone(), b.clone())]);
                binder_name == n && binder_info == i
            }
            (
                LetE {
                    decl_name,
                    r#type,
                    value,
                    body,
                    nondep,
                },
                LetE {
                    decl_name: n,
                    r#type: t,
                    value: v,
                    body: b,
                    nondep: nd,
                },
            ) => {
                todo.extend([
                    (r#type.clone(), t.clone()),
                    (value.clone(), v.clone()),
                    (body.clone(), b.clone()),
                ]);
                decl_name == n && nondep == nd
            }
            (Lit { a0 }, Lit { a0: b0 }) => same_literal(a0, b0),
            (Mdata { data_0, expr }, Mdata { data_0: m, expr: x }) => {
                todo.push((expr.clone(), x.clone()));
                same_metadata(data_0, m)
            }
            (
                Proj {
                    type_name,
                    idx,
                    r#struct,
                },
                Proj {
                    type_name: n,
                    idx: i,
                    r#struct: x,
                },
            ) => {
                todo.push((r#struct.clone(), x.clone()));
                type_name == n && idx == i
            }
            _ => false,
        };
        if !same {
            return false;
        }
    }
    true
}

fn same_literal(a: &Literal, b: &Literal) -> bool {
    match (a.view(), b.view()) {
        (LiteralView::NatVal { val: a }, LiteralView::NatVal { val: b }) => a == b,
        (LiteralView::StrVal { val: a }, LiteralView::StrVal { val: b }) => {
            a.as_str() == b.as_str()
        }
        _ => false,
    }
}

fn same_metadata(a: &KVMap, b: &KVMap) -> bool {
    use lean_types::derive::BEq as _;
    let (a, b) = (a.entries(), b.entries());
    let same = |(p, q): (&lean_types::Prod<Name, DataValue>, _)| {
        let q: &lean_types::Prod<Name, DataValue> = q;
        p.fst() == q.fst() && DataValue::beq(p.snd(), q.snd())
    };
    a.iter().count() == b.iter().count() && a.iter().zip(b.iter()).all(same)
}

/// Whether `a` and `b` are the same constant, all its fields.
pub(crate) fn same(a: &ConstantInfo, b: &ConstantInfo, seen: &mut HashSet<(usize, usize)>) -> bool {
    let (a, b) = (
        slean_leanobj::decl::constant(a),
        slean_leanobj::decl::constant(b),
    );
    let terms = a.exprs().count() == b.exprs().count()
        && a.exprs().zip(b.exprs()).all(|(x, y)| same_expr(x, y, seen));
    // the rest: with the terms left out
    struct NoTerms;
    impl<'a> decl::Parts<&'a Name, &'a Expr, &'a lean_obj::Nat> for NoTerms {
        type Name = &'a Name;
        type Expr = ();
        type Count = &'a lean_obj::Nat;
        type Error = std::convert::Infallible;
        fn name(&mut self, n: &'a Name) -> Result<&'a Name, Self::Error> {
            Ok(n)
        }
        fn expr(&mut self, _: &'a Expr) -> Result<(), Self::Error> {
            Ok(())
        }
        fn count(
            &mut self,
            n: &'a lean_obj::Nat,
            _: &'static str,
        ) -> Result<&'a lean_obj::Nat, Self::Error> {
            Ok(n)
        }
    }
    terms && a.map(&mut NoTerms) == b.map(&mut NoTerms)
}

/// The constants of the module's file that aren't the same after they went into a store and back, of how many.
fn changed(olean: &Path) -> (Vec<String>, usize) {
    let path = FilePath::mk(LString::new(&olean.to_string_lossy()));
    // (a module's three files are read one after the other: the later ones point into the ones before)
    let parts = ["olean", "olean.server", "olean.private"].map(|x| olean.with_extension(x));
    let parts: Vec<FilePath> = match parts[1].is_file() {
        true => parts
            .iter()
            .map(|p| FilePath::mk(LString::new(&p.to_string_lossy())))
            .collect(),
        false => vec![path],
    };
    let parts = slean_lean::env::module_data::read_module_data_parts(&LArray::from_vec(parts));
    let parts = parts.unwrap_or_else(|_| panic!("{}", olean.display()));
    let (mut changed, mut all) = (vec![], 0);
    for part in parts.iter() {
        let mut seen = HashSet::new();
        there_and_back(part.fst().constants().iter(), |c, _, back| {
            all += 1;
            let name = || {
                let n = slean_leanobj::decl::constant(c).cval().name.clone();
                slean_init::core_data::init::data::to_string::name::name_to_string(n, true)
            };
            match back {
                Ok((_, Some(b))) if same(c, &b, &mut seen) => {}
                Ok((_, b)) => {
                    let what = if b.is_some() { "another" } else { "no object" };
                    changed.push(format!("{}: {what}", name().as_str()));
                }
                Err(why) => changed.push(format!("{}: {why}", name().as_str())),
            }
        });
    }
    (changed, all)
}

/// The text of a store's term, all its parts in it.
fn text<T: Terms>(st: &T, e: ExprId) -> String {
    let name = |n: NameId| -> String {
        match st.name_view(n) {
            NameView::Anonymous => "anonymous".into(),
            NameView::Str(p, s) => format!("{}.{}", name_text(st, p), st.str(s)),
            NameView::Num(p, k) => format!("{}.{k:?}", name_text(st, p)),
        }
    };
    let t = |e| text(st, e);
    match st.expr_view(e) {
        TermView::BVar(i) => format!("#{i}"),
        TermView::FVar(x) => format!("fvar{}", x.0),
        TermView::MVar(m) => format!("?{}", name(m)),
        TermView::Sort(l) => format!("(sort {})", level_text(st, l)),
        TermView::Const(c, ls) => {
            let ls: Vec<_> = st.levels(ls).iter().map(|&l| level_text(st, l)).collect();
            format!("{}.{{{}}}", name(c), ls.join(", "))
        }
        TermView::App(f, a) => format!("({} {})", t(f), t(a)),
        TermView::Lam(n, ty, b, i) => format!("(fun {}:{} {i:?} => {})", name(n), t(ty), t(b)),
        TermView::Pi(n, ty, b, i) => format!("(all {}:{} {i:?} => {})", name(n), t(ty), t(b)),
        TermView::Let(n, ty, v, b, nondep) => {
            format!(
                "(let {}:{} := {} in {}, {nondep})",
                name(n),
                t(ty),
                t(v),
                t(b)
            )
        }
        TermView::Nat(NatValue::Small(n)) => format!("{n}"),
        TermView::Nat(NatValue::Big(n)) => format!("big {}", st.nat(n)),
        TermView::Str(s) => format!("{:?}", st.str(s)),
        TermView::MData(_, x) => format!("(mdata {})", t(x)),
        TermView::Proj(s, i, x) => format!("({}#{i} {})", name(s), t(x)),
    }
}

fn name_text<T: Terms>(st: &T, n: NameId) -> String {
    match st.name_view(n) {
        NameView::Anonymous => String::new(),
        NameView::Str(p, s) => format!("{}.{}", name_text(st, p), st.str(s)),
        NameView::Num(p, k) => format!("{}.{k:?}", name_text(st, p)),
    }
}

fn level_text<T: Terms>(st: &T, l: LevelId) -> String {
    let t = |l| level_text(st, l);
    match st.level_view(l) {
        LevelTermView::Zero => "0".into(),
        LevelTermView::Succ(a) => format!("{}+1", t(a)),
        LevelTermView::Max(a, b) => format!("(max {} {})", t(a), t(b)),
        LevelTermView::IMax(a, b) => format!("(imax {} {})", t(a), t(b)),
        LevelTermView::Param(n) => name_text(st, n),
        LevelTermView::MVar(n) => format!("?{}", name_text(st, n)),
    }
}

/// spec 014 FR95: a term of each kind, all its parts different, is in a store what Lean has. The terms are made with
/// Lean's constructors and what the store must hold is written out here: the way there and back can't tell two parts
/// taken for one another both times.
#[test]
fn each_kind_of_term_is_in_a_store_what_lean_has() {
    use BinderInfo::{Default, Implicit, InstImplicit, StrictImplicit};
    let n = |s: &str| Name::str(Name::anonymous(), LString::new(s));
    let nat = |k: u64| Nat::from_u64(k);
    let c = |s: &str| Expr::r#const(n(s), List::nil());
    let (u, v) = (Level::param(n("u")), Level::param(n("v")));
    let big = Nat::from_limbs(&[5, 7]);
    let kv = KVMap::mk(List::cons(
        Prod::new(n("k"), DataValue::of_bool(true)),
        List::nil(),
    ));
    let app = |f: Expr, a: Expr| Expr::app(f, a);
    let of = [
        (Expr::bvar(nat(3)), "#3"),
        (Expr::mvar(lean_obj::retype(n("m"))), "?.m"),
        (Expr::sort(Level::succ(Level::zero())), "(sort 0+1)"),
        (
            Expr::sort(Level::max(u.clone(), v.clone())),
            "(sort (max .u .v))",
        ),
        (
            Expr::sort(Level::imax(u.clone(), Level::succ(v.clone()))),
            "(sort (imax .u .v+1))",
        ),
        (
            Expr::sort(Level::mvar(lean_obj::retype(n("w")))),
            "(sort ?.w)",
        ),
        (
            Expr::r#const(n("C"), List::from_vec(vec![u, v])),
            ".C.{.u, .v}",
        ),
        (app(c("f"), c("a")), "(.f.{} .a.{})"),
        (app(c("f"), app(c("g"), c("a"))), "(.f.{} (.g.{} .a.{}))"),
        (app(app(c("f"), c("a")), c("b")), "((.f.{} .a.{}) .b.{})"),
        (
            Expr::lam(n("x"), c("A"), c("b"), Default),
            "(fun .x:.A.{} Default => .b.{})",
        ),
        (
            Expr::lam(n("x"), c("A"), c("b"), Implicit),
            "(fun .x:.A.{} Implicit => .b.{})",
        ),
        (
            Expr::forall_e(n("x"), c("A"), c("B"), StrictImplicit),
            "(all .x:.A.{} StrictImplicit => .B.{})",
        ),
        (
            Expr::forall_e(n("x"), c("A"), c("B"), InstImplicit),
            "(all .x:.A.{} InstImplicit => .B.{})",
        ),
        (
            Expr::let_e(n("x"), c("A"), c("v"), c("b"), true),
            "(let .x:.A.{} := .v.{} in .b.{}, true)",
        ),
        (
            Expr::let_e(n("x"), c("A"), c("v"), c("b"), false),
            "(let .x:.A.{} := .v.{} in .b.{}, false)",
        ),
        (Expr::lit(Literal::nat_val(nat(5))), "5"),
        // (past 2^63 a number is another object, and from 2^64 on another entry of the store)
        (
            Expr::lit(Literal::nat_val(nat(u64::MAX))),
            "18446744073709551615",
        ),
        (
            Expr::lit(Literal::nat_val(big)),
            "big 129127208515966861317",
        ),
        (
            Expr::lit(Literal::str_val(LString::new("a\"b"))),
            r#""a\"b""#,
        ),
        (Expr::mdata(kv, c("a")), "(mdata .a.{})"),
        (Expr::proj(n("S"), nat(2), c("s")), "(.S#2 .s.{})"),
        // No structure has as many fields: the first of those that have a number of the store's (spec 014 FR78).
        (
            Expr::proj(n("S"), nat(1 << 40), c("s")),
            "(.S#2147483648 .s.{})",
        ),
        (c("A"), ".A.{}"),
        (
            Expr::r#const(
                Name::num(Name::str(n("a"), LString::new("b")), nat(7)),
                List::nil(),
            ),
            ".a.b.Small(7).{}",
        ),
    ];
    let made: Vec<ConstantInfo> = of
        .iter()
        .map(|(e, _)| {
            let cval = ConstantVal::mk(n("t"), List::nil(), e.clone());
            ConstantInfo::axiom_info(AxiomVal::mk(cval, false))
        })
        .collect();
    let mut at = 0;
    there_and_back(made.iter(), |_, st, k| {
        let (k, _) = k.unwrap_or_else(|why| panic!("{}: {why}", of[at].1));
        // (a name's own text begins with a dot)
        assert_eq!(text(st, k.cval().ty), of[at].1);
        at += 1;
    });
    assert_eq!(at, of.len());
}

/// spec 014 FR95: every constant of the modules of stock Lean's library here is the same after it went into the
/// kernel's store and came back: names of its binders, their infos and metadata too.
#[test]
fn a_constant_comes_back_from_a_store_as_it_was() {
    let lib = slean_test_env::stock_lean()
        .expect("stock Lean")
        .join("lib/lean");
    let dirs = std::env::var("CODEC_DIRS").unwrap_or_default();
    let files: Vec<_> = match dirs.is_empty() {
        true => [
            "Init/Prelude",
            "Init/Core",
            "Init/Data/BitVec/Lemmas",
            "Init/Data/Char/Basic",
            "Lean/Expr",
            "Std/Tactic/BVDecide/Bitblast",
        ]
        .iter()
        .map(|m| lib.join(m).with_extension("olean"))
        .collect(),
        false => dirs
            .split(':')
            .flat_map(|d| slean_olean::closure::find_oleans(d.as_ref()).unwrap())
            .collect(),
    };
    let next = std::sync::atomic::AtomicUsize::new(0);
    let (sum, bad) = (
        std::sync::atomic::AtomicUsize::new(0),
        std::sync::Mutex::new(Vec::new()),
    );
    std::thread::scope(|s| {
        for _ in 0..files.len().min(40) {
            s.spawn(|| {
                while let Some(f) =
                    files.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
                {
                    let (changed, all) = changed(f);
                    sum.fetch_add(all, std::sync::atomic::Ordering::Relaxed);
                    bad.lock()
                        .unwrap()
                        .extend(changed.into_iter().map(|c| format!("{}: {c}", f.display())));
                }
            });
        }
    });
    let bad = bad.into_inner().unwrap();
    println!(
        "{} modules, {} constants, {} changed",
        files.len(),
        sum.into_inner(),
        bad.len()
    );
    assert!(bad.is_empty(), "{:#?}", &bad[..bad.len().min(20)]);
}
