//! spec 015 FR73: the order a module's initializers run in.
//!
//! Lean's C backend gives a module one initializer (`EmitC.emitInitFn`), which takes the module's
//! declarations in the order they were compiled, the order they were written in: it runs the
//! `[builtin_init]` and `[init]` ones and computes the constants. The module's files keep that
//! order in pieces: its `[builtin_init]` declarations, its `[init]` ones, each as its attribute was
//! applied, and where each declaration starts in the source (`Lean.declRangeExt`). Put together,
//! they give the order, or leave it open: then there is none to give ([`written`]'s error), for a
//! program run in an order that is only likely computes other values than Lean's.

use crate::code::FxMap;
use crate::decode::{Decoder, View};
use crate::name::{Comp, Name};

/// Where a declaration starts in its module's source: line and column.
pub type Place = (usize, usize);

/// Where the declarations of a module start, of those that have a place in its source.
pub type Places = FxMap<Name, Place>;

/// A declaration its module's initializer runs, the action that gives its value (anonymous when it
/// is an `IO Unit` action itself), and whether it is a `[builtin_init]` one.
pub type Init = (Name, Name, bool);

/// The declaration and its place that the entry `o` of `Lean.declRangeExt` holds:
/// `(name, { range := { pos := { line, column }, .. }, .. })`.
pub fn entry_place<V: View>(o: V, dec: &mut Decoder) -> crate::decode::Result<(Name, Place)> {
    let pos = o.field(1)?.field(0)?.field(0)?;
    Ok((
        dec.name(o.field(0)?)?,
        (pos.field(0)?.unbox(), pos.field(1)?.unbox()),
    ))
}

/// What a module's initializer does.
#[derive(Clone, Debug, PartialEq)]
pub enum Step {
    /// Runs the declaration at this index of its `[builtin_init]` and `[init]` ones.
    Run(usize),
    /// Computes the constant.
    Compute(Name),
}

/// When a declaration was compiled, as far as its module's files say.
struct When {
    init: usize,
    /// Not before what starts here.
    from: Place,
    /// Not after what starts here.
    to: Place,
    /// The command whose elaboration named it, and its number there: `initFn._@.M.<command>._hygCtx._hyg.<number>`.
    scope: Option<(u64, u64)>,
    /// The declaration an attribute made it for, compiled before it.
    about: Option<Name>,
    /// Whether its attribute was applied as it was compiled: by `initialize`, or by the attribute
    /// that made it. (`attribute [init] f` comes any time after `f`.)
    at_once: bool,
}

/// Later than every place.
const OPEN: Place = (usize::MAX, usize::MAX);

fn is(c: &Comp, s: &str) -> bool {
    matches!(c, Comp::Str(x) if &**x == s)
}

/// The longest prefix of the name `cs` that has a place, with it: of a private name also as
/// written without its `_private.<module>.0`.
fn placed(cs: &[Comp], at: &Places) -> Option<(Name, Place)> {
    let longest = |cs: &[Comp]| {
        (1..=cs.len()).rev().find_map(|n| {
            let name = Name::from_comps(cs[..n].to_vec());
            at.get(&name).map(|p| (name, *p))
        })
    };
    longest(cs).or_else(|| {
        let public = cs.iter().position(|c| *c == Comp::Num(0))? + 1;
        is(cs.first()?, "_private").then(|| longest(&cs[public..]))?
    })
}

fn when(init: usize, (decl, by, _): &Init, at: &Places) -> When {
    let runs = if by.is_anonymous() { decl } else { by };
    let cs = runs.comps();
    // A declaration an attribute made to register another: `p._regBuiltin.p.formatter_7`, compiled
    // when the attribute was applied, which may be long after `p`.
    if let Some(i) = cs.iter().position(|c| is(c, "_regBuiltin")) {
        let (bearer, about) = (placed(&cs[..i], at), placed(&cs[i + 1..], at));
        let from = |x: &Option<(Name, Place)>| x.as_ref().map_or((0, 0), |x| x.1);
        return When {
            init,
            from: from(&bearer).max(from(&about)),
            to: OPEN,
            scope: None,
            about: about.or(bearer).map(|x| x.0),
            at_once: true,
        };
    }
    let place = at.get(decl).copied();
    let scope = match cs {
        [.., Comp::Num(c), h, g, Comp::Num(n)] if is(h, "_hygCtx") && is(g, "_hyg") => {
            Some((*c, *n)).filter(|_| cs.iter().any(|c| is(c, "initFn")))
        }
        _ => None,
    };
    When {
        init,
        from: place.unwrap_or_default(),
        to: place.unwrap_or(OPEN),
        scope,
        about: None,
        at_once: scope.is_some(),
    }
}

/// Whether `a` was compiled before `b`; `None` when the files do not say.
fn before(a: &When, b: &When, inits: &[Init]) -> Option<bool> {
    // One command made both, a macro that expands to them: they are numbered in turn, wherever
    // they are written.
    if let (Some((c, n)), Some((d, m))) = (a.scope, b.scope)
        && c == d
        && n != m
    {
        return Some(n < m);
    }
    if a.about.as_ref() == Some(&inits[b.init].0) {
        return Some(false);
    }
    if b.about.as_ref() == Some(&inits[a.init].0) {
        return Some(true);
    }
    if a.to < b.from {
        Some(true)
    } else if b.to < a.from {
        Some(false)
    } else {
        None
    }
}

/// The declarations of one attribute, listed as it was applied, in the order they were compiled.
fn of_one_kind(
    list: Vec<When>,
    open: &dyn Fn(&When, &When) -> Result<bool, String>,
) -> Result<Vec<When>, String> {
    let mut out: Vec<When> = Vec::new();
    for w in list {
        let mut i = out.len();
        // One the attribute was applied to at once comes after all listed before it.
        while !w.at_once && i > 0 && !open(&out[i - 1], &w)? {
            i -= 1;
        }
        out.insert(i, w);
    }
    // Each is then between its neighbors.
    for i in 1..out.len() {
        out[i].from = out[i].from.max(out[i - 1].from);
    }
    for i in (1..out.len()).rev() {
        out[i - 1].to = out[i - 1].to.min(out[i].to);
    }
    Ok(out)
}

fn ordered(inits: &[Init], at: &Places) -> Result<Vec<When>, String> {
    // Each declaration runs once: by its `[builtin_init]` action if it has both attributes, as the
    // action it is if either names none.
    let mut runs: FxMap<&Name, usize> = FxMap::default();
    let mut decls = Vec::new();
    for (k, (d, by, _)) in inits.iter().enumerate() {
        match runs.get_mut(d) {
            None => {
                runs.insert(d, k);
                decls.push(d);
            }
            Some(known) if by.is_anonymous() => *known = k,
            Some(_) => {}
        }
    }
    let show = |w: &When| {
        let d = &inits[w.init].0;
        match (w.scope, w.from) {
            (Some(_), (line, _)) if line > 0 => format!("the initializer at line {line}"),
            _ => format!("`{d}`"),
        }
    };
    let known = |a: &When, b: &When| {
        before(a, b, inits).ok_or_else(|| {
            format!(
                "the module's files do not say whether {} or {} was compiled first, so the order its initializers run in is not known",
                show(a),
                show(b)
            )
        })
    };
    let (builtin, regular): (Vec<&Name>, Vec<&Name>) = decls
        .into_iter()
        .partition(|d| inits.iter().any(|(e, _, b)| *b && e == *d));
    let kind = |ds: Vec<&Name>| {
        let list = ds
            .iter()
            .map(|d| when(runs[*d], &inits[runs[*d]], at))
            .collect();
        of_one_kind(list, &known)
    };
    let (mut a, mut b) = (
        kind(builtin)?.into_iter().peekable(),
        kind(regular)?.into_iter().peekable(),
    );
    let mut out = Vec::new();
    while let (Some(x), Some(y)) = (a.peek(), b.peek()) {
        let first = if known(x, y)? { &mut a } else { &mut b };
        out.extend(first.next());
    }
    out.extend(a.chain(b));
    Ok(out)
}

/// The `[builtin_init]` and `[init]` declarations `inits` of a module (each kind in its attribute's
/// order), by their indices, in the order the C backend runs them; `at`: where the module's
/// declarations start, needed only when their attributes' orders do not settle it. (Two commands are
/// taken to have been elaborated in the order they are written; that a macro was given a definition
/// marked `[init]` and put it after a later one, no file says.)
pub fn written(inits: &[Init], at: &Places) -> Result<Vec<usize>, String> {
    Ok(ordered(inits, at)?.iter().map(|w| w.init).collect())
}

/// [`written`] with the constants `consts` the initializer computes, each where it was written: one
/// the compiler made (`f._redArg`, `f._at_.g.spec_0`) with the declaration it was made for, and one
/// without a place last. (Reading a constant before then computes it, so only one that traces,
/// panics or reads a reference unsafely shows when it was computed.)
pub fn steps(inits: &[Init], consts: Vec<Name>, at: &Places) -> Result<Vec<Step>, String> {
    let mut steps: Vec<(Place, bool, String, Step)> = Vec::new();
    for w in ordered(inits, at)? {
        steps.push((w.from, false, String::new(), Step::Run(w.init)));
    }
    let mut computed: Vec<_> = consts
        .into_iter()
        .map(|d| {
            let cs = d.comps();
            let made_in = cs.iter().rposition(|c| is(c, "_at_")).map_or(0, |i| i + 1);
            let place = placed(&cs[made_in..], at).map_or(OPEN, |x| x.1);
            (place, at.contains_key(&d), d.to_string(), Step::Compute(d))
        })
        .collect();
    computed.sort_by(|a, b| (a.0, a.1, &a.2).cmp(&(b.0, b.1, &b.2)));
    steps.extend(computed);
    // (stable: the initializers stay in their order, and come before the constants of one place)
    let mut last = (0, 0);
    for s in &mut steps {
        if matches!(s.3, Step::Run(_)) {
            last = s.0.max(last);
            s.0 = last;
        }
    }
    steps.sort_by_key(|s| s.0);
    Ok(steps.into_iter().map(|s| s.3).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A name as Lean prints it: `[N]` and digits between dots are numbers.
    fn name(s: &str) -> Name {
        Name::from_comps(
            s.split('.')
                .filter(|c| !c.is_empty())
                .map(|c| c.parse().map_or_else(|_| Comp::Str(c.into()), Comp::Num))
                .collect(),
        )
    }

    /// The initializer `initialize` makes in the command `c` of the module, the `n`-th name there.
    fn made(c: u64, n: u64) -> String {
        format!("_private.M.0.initFn._@.M.{c}._hygCtx._hyg.{n}")
    }

    /// The order of `builtin` and `regular` (declaration and action) given `at`, by declaration, a
    /// name `initialize` made as its command and number.
    fn order(
        builtin: &[(&str, &str)],
        regular: &[(&str, &str)],
        at: &[(&str, Place)],
    ) -> Result<String, String> {
        let init = |b: bool| move |(d, by): &(&str, &str)| (name(d), name(by), b);
        let inits: Vec<Init> = (builtin.iter().map(init(true)))
            .chain(regular.iter().map(init(false)))
            .collect();
        let at = at.iter().map(|(n, p)| (name(n), *p)).collect();
        let order = written(&inits, &at)?;
        Ok(order
            .iter()
            .map(|&k| match inits[k].0.comps() {
                [.., Comp::Num(c), _, _, Comp::Num(n)] => format!("{c}/{n}"),
                _ => inits[k].0.to_string(),
            })
            .collect::<Vec<_>>()
            .join(" "))
    }

    /// `initialize` and `builtin_initialize` commands run in the order they are written, named or
    /// not, whichever kind comes first.
    #[test]
    fn commands_run_in_the_order_they_are_written() {
        let (a, b, c) = (&*made(70, 2), &*made(50, 2), &*made(60, 2));
        // r at 1:0 (builtin), 50 at 2:0, 60 at 3:0 (builtin)
        let at = [("r", (1, 0)), (b, (2, 0)), (c, (3, 0))];
        assert_eq!(
            order(&[("r", a), (c, "")], &[(b, "")], &at).unwrap(),
            "r 50/2 60/2"
        );
        assert_eq!(
            order(&[(b, ""), (c, "")], &[("r", a)], &at).unwrap(),
            "r 50/2 60/2"
        );
        // One kind alone needs no places.
        assert_eq!(
            order(&[], &[("r", a), (c, ""), (b, "")], &[]).unwrap(),
            "r 60/2 50/2"
        );
        // Two without them are open.
        assert!(order(&[(c, "")], &[(b, "")], &[]).is_err());
    }

    /// A macro's initializers run in the order it expands to: all start where it is called, or, when
    /// it was given the commands, where those are written, in another order.
    #[test]
    fn a_macros_initializers_run_as_it_expands() {
        let (x, y, z) = (&*made(9, 5), &*made(9, 13), &*made(9, 21));
        let at = [("x", (10, 0)), ("y", (10, 0)), ("z", (10, 0))];
        assert_eq!(
            order(&[("y", y)], &[("x", x), ("z", z)], &at).unwrap(),
            "x y z"
        );
        let at = [("s1", (13, 0)), ("s2", (14, 0)), ("w", (15, 0))];
        let w = &*made(3, 2);
        assert_eq!(
            order(&[("s2", x)], &[("s1", y), ("w", w)], &at).unwrap(),
            "s2 s1 w"
        );
        assert_eq!(
            order(&[], &[("s2", x), ("s1", y), ("w", w)], &at).unwrap(),
            "s2 s1 w"
        );
    }

    /// `attribute [init]` after the declarations: they run in the order they were compiled, not as
    /// the attribute was applied; at one place, they are open.
    #[test]
    fn an_attribute_added_later_does_not_move_the_declaration() {
        let at = [("a", (16, 0)), ("b", (17, 0)), ("c", (18, 0))];
        assert_eq!(
            order(&[], &[("c", ""), ("b", ""), ("a", "")], &at).unwrap(),
            "a b c"
        );
        assert_eq!(
            order(&[("c", ""), ("a", "")], &[("b", "")], &at).unwrap(),
            "a b c"
        );
        let f = &*made(5, 2);
        assert_eq!(
            order(
                &[],
                &[("b", ""), (f, ""), ("a", "")],
                &[at[0], at[1], (f, (17, 9))]
            )
            .unwrap(),
            "a b 5/2"
        );
        assert!(
            order(
                &[],
                &[("b", ""), ("a", "")],
                &[("a", (16, 0)), ("b", (16, 0))]
            )
            .is_err()
        );
    }

    /// What an attribute registers runs when the attribute was applied, at the declaration or any time
    /// after it, which no file says: known before what its kind lists later, after what was written
    /// before the declaration and after the declaration itself, open otherwise.
    #[test]
    fn a_registration_runs_some_time_after_its_declaration() {
        let (reg, f) = ("P.p._regBuiltin.P.p.formatter_7", &*made(5, 2));
        let at = |line| [("P.p", (3, 0)), (f, (line, 0))];
        assert_eq!(
            order(&[(reg, "")], &[(f, "")], &at(2)).unwrap(),
            format!("5/2 {}", name(reg))
        );
        let e = order(&[(reg, "")], &[(f, "")], &at(4)).unwrap_err();
        assert!(e.contains("line 4") && e.contains("P.p._regBuiltin"), "{e}");
        // A `builtin_initialize` after it, itself before the `initialize`.
        let g = &*made(6, 2);
        let places = [("P.p", (3, 0)), (g, (4, 0)), (f, (5, 0))];
        assert_eq!(
            order(&[(reg, ""), (g, "")], &[(f, "")], &places).unwrap(),
            format!("{} 6/2 5/2", name(reg))
        );
        // `@[builtin_doc] initialize p : T ← …`
        assert_eq!(
            order(&[(reg, "")], &[("P.p", f)], &at(3)[..1]).unwrap(),
            format!("P.p {}", name(reg))
        );
        // private, and registered by another declaration's attribute
        let reg = "_private.M.0.P.q._regBuiltin._private.M.0.P.p.formatter_7";
        let places = [("_private.M.0.P.p", (3, 0)), ("P.q", (6, 0)), (f, (5, 0))];
        assert_eq!(
            order(&[(reg, "")], &[(f, "")], &places).unwrap(),
            format!("5/2 {}", name(reg))
        );
    }

    /// A declaration with both attributes runs once, by its `[builtin_init]` action, or as the action
    /// it is when either attribute names none.
    #[test]
    fn a_declaration_with_both_attributes_runs_once() {
        let inits = [
            ("a", "f", true),
            ("b", "g", true),
            ("a", "h", false),
            ("b", "", false),
            ("b", "", false),
        ]
        .map(|(d, by, b)| (name(d), name(by), b));
        let at = [("a", (1, 0)), ("b", (2, 0))]
            .map(|(n, p)| (name(n), p))
            .into_iter()
            .collect();
        assert_eq!(written(&inits, &at).unwrap(), [0, 4]);
    }

    /// Constants are computed where they are written, among the initializers; one the compiler made
    /// before the declaration it was made for, and one with no place last.
    #[test]
    fn constants_are_computed_where_they_are_written() {
        let (f, g) = (made(5, 2), made(6, 2));
        let inits = [
            (name(&f), Name::anonymous(), true),
            (name(&g), Name::anonymous(), false),
        ];
        let at = [
            (&*f, (4, 0)),
            (&*g, (2, 0)),
            ("c", (1, 0)),
            ("d", (3, 0)),
            ("e", (4, 0)),
        ]
        .map(|(n, p)| (name(n), p))
        .into_iter()
        .collect();
        let consts = ["z", "e", "d", "List.map._at_.d.spec_0", "d._redArg", "c"].map(name);
        let steps = steps(&inits, consts.to_vec(), &at).unwrap();
        let shown: Vec<String> = steps
            .iter()
            .map(|s| match s {
                Step::Run(k) => format!("run {k}"),
                Step::Compute(d) => d.to_string(),
            })
            .collect();
        assert_eq!(
            shown.join(" "),
            "c run 1 List.map._at_.d.spec_0 d._redArg d run 0 e z"
        );
    }
}
