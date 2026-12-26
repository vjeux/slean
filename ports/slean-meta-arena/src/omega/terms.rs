//! What `omega` reads from terms and writes as terms without asking anything: `OmegaM.lean`'s numbers and `Core.lean`'s `ToExpr`
//! instances, written once for both of slean's forms of a term (spec 027 FR66).

use super::problem;
use slean_base::name;
use slean_base::names::NameLit;
use slean_term::form::{Form, LevelView, View};
use slean_term::{Integer, Natural};
use smallvec::SmallVec;

/// `(e.getAppFn.constName, e.getAppArgs)`, of a term whose head is a constant.
pub struct App<F: Form> {
    /// The constant.
    pub head: F::Name,
    /// Its arguments.
    pub args: SmallVec<[F::Expr; 8]>,
}

impl<F: Form> App<F> {
    /// `e` as one, if it is.
    pub fn of(f: &F, e: F::Expr) -> Option<App<F>> {
        let (head, args) = f.spine(e);
        match f.view(head) {
            View::Const(head, _) => Some(App { head, args }),
            _ => None,
        }
    }

    /// Whether it's `c` with `n` arguments.
    pub fn is(&self, f: &mut F, c: NameLit, n: usize) -> bool {
        self.args.len() == n && self.head == f.known(c)
    }

    /// Which operation it is.
    pub(super) fn op(&self, f: &mut F) -> Option<Op> {
        let mut ops = OPS.iter().filter(|_| self.args.len() == 6);
        ops.find(|(c, _)| self.head == f.known(*c)).map(|o| o.1)
    }
}

/// The operations on numbers that `omega` looks through.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Pow,
}

const OPS: [(NameLit, Op); 5] = [
    (name!("HAdd.hAdd"), Op::Add),
    (name!("HSub.hSub"), Op::Sub),
    (name!("HMul.hMul"), Op::Mul),
    (name!("HDiv.hDiv"), Op::Div),
    (name!("HPow.hPow"), Op::Pow),
];

/// What each form of a term answers in its own way: `e.nat?`, `e.int?` and `Nat.pow`, as Lean's runtime computes it.
pub struct Reads<F: Form> {
    /// `e.nat?`
    pub nat: fn(&mut F, F::Expr) -> Option<Natural>,
    /// `e.int?`
    pub int: fn(&mut F, F::Expr) -> Option<Integer>,
    /// `Nat.pow b n`
    pub pow: fn(&Natural, &Natural) -> Natural,
}

impl<F: Form> Reads<F> {
    /// `natCast? e`
    pub fn nat_cast(&self, f: &mut F, e: F::Expr) -> Option<Natural> {
        match App::of(f, e) {
            Some(a) if a.is(f, name!("Nat.cast"), 3) => (self.nat)(f, a.args[2]),
            _ => (self.nat)(f, e),
        }
    }

    /// `intCast? e`
    pub fn int_cast(&self, f: &mut F, e: F::Expr) -> Option<Integer> {
        match App::of(f, e) {
            Some(a) if a.is(f, name!("Nat.cast"), 3) => (self.nat)(f, a.args[2]).map(Integer::from),
            _ => (self.int)(f, e),
        }
    }

    /// `groundNat? e`
    pub fn ground_nat(&self, f: &mut F, e: F::Expr) -> Option<Natural> {
        let Some(a) = App::of(f, e) else {
            return (self.nat)(f, e);
        };
        if a.is(f, name!("Nat.cast"), 3) {
            return self.ground_nat(f, a.args[2]);
        }
        let Some(op) = a.op(f) else {
            return (self.nat)(f, e);
        };
        let x = self.ground_nat(f, a.args[4]);
        let y = self.ground_nat(f, a.args[5]);
        let (x, y) = (x?, y?);
        Some(match op {
            Op::Add => x + y,
            Op::Sub => x - y,
            Op::Mul => x * y,
            Op::Div => x / y,
            Op::Pow => (self.pow)(&x, &y),
        })
    }

    /// `groundInt? e`
    pub fn ground_int(&self, f: &mut F, e: F::Expr) -> Option<Integer> {
        let Some(a) = App::of(f, e) else {
            return (self.int)(f, e);
        };
        if a.is(f, name!("Nat.cast"), 3) {
            return self.ground_nat(f, a.args[2]).map(Integer::from);
        }
        let Some(op) = a.op(f) else {
            return (self.int)(f, e);
        };
        let x = self.ground_int(f, a.args[4]);
        if op == Op::Pow {
            let y = self.ground_nat(f, a.args[5]);
            let (x, y) = (x?, y?);
            let below_zero = x.is_below_zero() && y.bit(0);
            return Some(Integer::new(below_zero, (self.pow)(x.magnitude(), &y)));
        }
        let y = self.ground_int(f, a.args[5]);
        let (x, y) = (x?, y?);
        Some(match op {
            Op::Add => x + y,
            Op::Sub => x - y,
            Op::Mul => x * y,
            Op::Div | Op::Pow => problem::div(&x, &y),
        })
    }
}

/// `c.{u} args`
fn at<F: Form>(f: &mut F, c: NameLit, u: F::Level, args: &[F::Expr]) -> F::Expr {
    let (c, us) = (f.known(c), f.mk_levels(&[u]));
    let c = f.mk(View::Const(c, us));
    f.mk_apps(c, args)
}

/// The list literal of these terms, of the type `Int`, at the universe `u`.
pub fn int_list<F: Form>(f: &mut F, u: F::Level, items: &[F::Expr]) -> F::Expr {
    let int = f.known_const(name!("Int"));
    let nil = at(f, name!("List.nil"), u, &[int]);
    if items.is_empty() {
        return nil;
    }
    let cons = at(f, name!("List.cons"), u, &[int]);
    let items = items.iter().rev();
    items.fold(nil, |l, &x| f.mk_apps(cons, &[x, l]))
}

/// `toExpr (xs : List Int)`, of the numbers' terms.
pub fn coeffs<F: Form>(f: &mut F, items: &[F::Expr]) -> F::Expr {
    let zero = f.mk_level(LevelView::Zero);
    int_list(f, zero, items)
}

/// `toExpr (s : Constraint)`, of its bounds' terms.
pub fn constraint<F: Form>(f: &mut F, bounds: [Option<F::Expr>; 2]) -> F::Expr {
    let zero = f.mk_level(LevelView::Zero);
    let int = f.known_const(name!("Int"));
    let bounds = bounds.map(|x| match x {
        None => at(f, name!("Option.none"), zero, &[int]),
        Some(x) => at(f, name!("Option.some"), zero, &[int, x]),
    });
    f.mk_const_apps(name!("Lean.Omega.Constraint.mk"), &bounds)
}

/// `toExpr (lc : LinearCombo)`, of its constant's term and that of its coefficients.
pub fn combination<F: Form>(f: &mut F, constant: F::Expr, coeffs: F::Expr) -> F::Expr {
    f.mk_const_apps(name!("Lean.Omega.LinearCombo.mk"), &[constant, coeffs])
}
