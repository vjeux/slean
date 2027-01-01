//! spec 043 FR35: a place in the file that a function only hands on.
//!
//! Some of Lean's functions give the bytes at which a syntax stands ([`GIVE`]). They tell of that, since nobody knows what the code that called does with a
//! byte, which any edit above makes another one that isn't as long as what it replaces. But most of that code is Lean's own, compiled again for a
//! program's monad (`addDeclarationRangesFromSyntax`): it asks whether there is a place, and hands the bytes to another of Lean's functions ([`TAKE`]),
//! which has the file's text, too, and knows what it makes of them: a declaration's range, or a line.
//!
//! And code can make a place of numbers of its own ([`makes_one`]): a message on the ninth line, whatever stands there. It tells of that, for nothing that's kept of
//! the command says it: in the command's own lines such a message looks like any other.
//!
//! [`only_go_on`] finds the calls of which that's true, in one function's body: what the call gives is held by variables that are only counted, asked for their
//! constructor, taken apart, given to join points and handed to such functions. There nobody is told by the function that gives the place ([`watch`]), and the
//! one that takes it tells. (proofs/PlacesThatGoOn.lean)

use crate::code::FxMap;
use crate::name::Name;
use crate::types::{Arg, CtorInfo, Expr, FnBody, Instr, JoinPointId, Param, Terminal, VarId};
use slean_base::name;
use slean_base::names::{self, NameLit};
use slean_base::sync::OnceLock;

/// What a variable holds of a place in the file.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    /// `String.Pos.Raw`: a byte.
    Byte,
    /// `Syntax.Range`: the byte where something begins, and the one behind it.
    Range,
    /// `some` byte, or `none`.
    PerhapsByte,
    /// `some` range, or `none`.
    PerhapsRange,
}

impl Place {
    /// What the field `i` holds of an object that holds this.
    fn field(self, i: u32) -> Option<Place> {
        match (self, i) {
            (Place::PerhapsByte, 0) | (Place::Range, 0 | 1) => Some(Place::Byte),
            (Place::PerhapsRange, 0) => Some(Place::Range),
            _ => None,
        }
    }

    /// Whether it's an `Option`: anybody may ask which of the two it is, and `some` has one field.
    fn is_perhaps(self) -> bool {
        matches!(self, Place::PerhapsByte | Place::PerhapsRange)
    }
}

/// The functions of Lean's that give the place of a syntax, and tell of it.
const GIVE: [(NameLit, Place); 3] = [
    (name!("Lean.Syntax.getPos?"), Place::PerhapsByte),
    (name!("Lean.Syntax.getTailPos?"), Place::PerhapsByte),
    (name!("Lean.Syntax.getRange?"), Place::PerhapsRange),
];

/// Those that take one, in these of their arguments, with the file's map in another, and tell themselves what's asked of it (slean-lean's `raw_fields`:
/// `lines_of`, `range_of`).
const TAKE: [(NameLit, &[(usize, Place)]); 4] = [
    (
        name!("Lean.DeclarationRange.ofStringPositions"),
        &[(1, Place::Byte), (2, Place::Byte)],
    ),
    (name!("Lean.FileMap.toPosition"), &[(1, Place::Byte)]),
    (name!("Lean.FileMap.utf8PosToLspPos"), &[(1, Place::Byte)]),
    (
        name!("Lean.FileMap.utf8RangeToLspRange"),
        &[(1, Place::Range)],
    ),
];

/// What Lean's place in a text is made by: a line and a column.
const POSITION: NameLit = name!("Lean.Position.mk");

/// The two, by the names that a function's body has, who says to the function that's called next that the place that it gives only goes on, and who's told
/// that code makes a place.
struct Known {
    give: [(names::Name, Place); GIVE.len()],
    take: [(names::Name, &'static [(usize, Place)]); TAKE.len()],
    position: names::Name,
    moves: fn(),
    made: fn(),
}

impl Known {
    fn new(moves: fn(), made: fn()) -> Known {
        Known {
            give: GIVE.map(|(f, place)| (f.into(), place)),
            take: TAKE.map(|(f, at)| (f.into(), at)),
            position: POSITION.into(),
            moves,
            made,
        }
    }

    /// The place that `f` gives.
    fn gives(&self, f: &Name) -> Option<Place> {
        self.give.iter().find(|g| g.0 == **f).map(|g| g.1)
    }

    /// Which of its arguments `f` takes a place in.
    fn takes(&self, f: &Name) -> &'static [(usize, Place)] {
        self.take.iter().find(|t| t.0 == **f).map_or(&[], |t| t.1)
    }
}

static KNOWN: OnceLock<Known> = OnceLock::new();

/// From now on code that's compiled calls `moves` where the function that it calls next gives a place which only goes on: that function
/// tells nobody then. And it calls `made` where it makes a place itself. (In a process that records nothing nobody would be told anyway.)
pub fn watch(moves: fn(), made: fn()) {
    let _ = KNOWN.set(Known::new(moves, made));
}

/// Whether the constructor makes a place in a text, of which code that's compiled from now on tells ([`made`]). One that changes a field of a place in its cell
/// needn't: who made that one has told.
pub(crate) fn makes_one(c: &CtorInfo) -> bool {
    KNOWN.get().is_some_and(|known| known.position == *c.name)
}

/// Code makes a place in a text.
pub(crate) extern "C-unwind" fn made() {
    if let Some(known) = KNOWN.get() {
        (known.made)();
    }
}

/// The function of Lean's that's called next tells nobody of the place that it gives.
pub(crate) extern "C-unwind" fn moves() {
    if let Some(known) = KNOWN.get() {
        (known.moves)();
    }
}

/// The calls of `body` that give a place which only goes on, by the variables that they are bound to: each with the function that's called, and those that
/// it's handed to. (Whether they're Lean's own is for the caller to ask: a file that imports none of them can have others of their names.)
pub(crate) fn only_go_on(body: &FnBody) -> FxMap<VarId, Vec<Name>> {
    KNOWN
        .get()
        .map_or_else(FxMap::default, |known| found(known, body))
}

fn found(known: &Known, body: &FnBody) -> FxMap<VarId, Vec<Name>> {
    let (mut bodies, mut next) = (vec![body], 0);
    while let Some(b) = bodies.get(next).copied() {
        bodies.extend(b.inner());
        next += 1;
    }
    let given = bodies
        .iter()
        .flat_map(|b| &b.instrs)
        .filter_map(|i| match i {
            Instr::Vdecl(x, _, Expr::Fap(f, _)) => Some((*x, f, known.gives(f)?)),
            _ => None,
        });
    let given: Vec<(VarId, &Name, Place)> = given.collect();
    if given.is_empty() {
        return FxMap::default();
    }
    let mut joins = Joins::default();
    for i in bodies.iter().flat_map(|b| &b.instrs) {
        if let Instr::Jdecl(j, params, b) = i
            && joins.insert(*j, (&params[..], b)).is_some()
        {
            // (a join point declared twice: nothing is said)
            return FxMap::default();
        }
    }
    let of = |(x, f, place): (_, &Name, _)| {
        let mut all = Goes::on(known, &joins, body, x, place)?;
        all.push(f.clone());
        Some((x, all))
    };
    given.into_iter().filter_map(of).collect()
}

/// A function's join points, each with its parameters and its body.
type Joins<'a> = FxMap<JoinPointId, (&'a [Param], &'a FnBody)>;

/// Where one place goes in a function's body.
struct Goes<'a> {
    known: &'a Known,
    joins: &'a Joins<'a>,
    /// The variables that hold it, or a part of it.
    holds: FxMap<VarId, Place>,
    /// Whether one was found that wasn't known at the turn's beginning.
    more: bool,
    to: Vec<Name>,
}

impl Goes<'_> {
    /// The functions that the place `x` is handed to, if nothing else is done with it.
    fn on(
        known: &Known,
        joins: &Joins<'_>,
        body: &FnBody,
        x: VarId,
        place: Place,
    ) -> Option<Vec<Name>> {
        let mut goes = Goes {
            known,
            joins,
            holds: FxMap::from_iter([(x, place)]),
            more: true,
            to: Vec::new(),
        };
        // (until no turn finds another variable: what's said of the last one is said of all of them)
        while std::mem::take(&mut goes.more) {
            goes.to.clear();
            goes.through(body, Vec::new())?;
            joins
                .values()
                .try_for_each(|(_, b)| goes.through(b, Vec::new()))?;
        }
        Some(goes.to)
    }

    /// `x` holds `place`, if it holds nothing else.
    fn hold(&mut self, x: VarId, place: Place) -> Option<()> {
        match self.holds.insert(x, place) {
            None => self.more = true,
            Some(was) if was == place => {}
            Some(_) => return None,
        }
        Some(())
    }

    /// Goes through `b`, but for the join points' bodies, where something else has been put into the `Option`s `over` by now. `None` where
    /// anything else is done with the place.
    fn through(&mut self, b: &FnBody, mut over: Vec<VarId>) -> Option<()> {
        for i in &b.instrs {
            // (a variable is bound once: what's bound now had nothing put into it)
            if let Instr::Vdecl(x, ..) = i
                && over.contains(x)
            {
                return None;
            }
            match i {
                // (its count; or its cell, which nothing else holds, is freed)
                Instr::Inc { .. } | Instr::Dec { .. } | Instr::Del(_) | Instr::Jdecl(..) => {}
                Instr::Vdecl(_, _, Expr::IsShared(_) | Expr::Reset(..)) => {}
                Instr::Vdecl(_, _, Expr::Reuse(_, _, _, ys)) => self.none_of(&over, ys)?,
                Instr::Vdecl(x, _, Expr::Proj(i, y)) => {
                    if let Some(place) = self.held(&over, *y) {
                        self.hold(*x, place.field(*i)?)?;
                    }
                }
                Instr::Vdecl(_, _, Expr::Fap(f, ys)) => {
                    let takes = self.known.takes(f);
                    for (n, y) in (0..).zip(ys) {
                        if let Some(place) = y.var().and_then(|y| self.held(&over, y)) {
                            takes.contains(&(n, place)).then_some(())?;
                            self.to.push(f.clone());
                        }
                    }
                }
                // (the `Option`'s cell becomes another type's constructor, before that one's field gets in)
                Instr::SetTag(x, _) if self.held(&over, *x).is_none_or(Place::is_perhaps) => {}
                Instr::Set(x, 0, y) if self.held(&over, *x).is_some_and(Place::is_perhaps) => {
                    self.none_of(&over, std::slice::from_ref(y))?;
                    over.push(*x);
                }
                i => {
                    let mut used = Vec::new();
                    i.uses(&mut |x| used.push(Arg::Var(x)));
                    self.none_of(&over, &used)?;
                }
            }
        }
        match &b.term {
            Terminal::Case { x, alts, .. } => {
                let may_be_asked = self.held(&over, *x).is_none_or(Place::is_perhaps);
                may_be_asked.then_some(())?;
                alts.iter()
                    .try_for_each(|a| self.through(a.body(), over.clone()))
            }
            Terminal::Jmp(j, ys) => {
                let params = *self.joins.get(j)?;
                (params.0.iter().zip(ys)).try_for_each(|(p, y)| {
                    match y.var().and_then(|y| self.held(&over, y)) {
                        Some(place) => self.hold(p.x, place),
                        None => Some(()),
                    }
                })
            }
            Terminal::Ret(x) => self.none_of(&over, std::slice::from_ref(x)),
            Terminal::Unreachable => Some(()),
        }
    }

    /// What `x` holds of the place, where something else was put into `over`.
    fn held(&self, over: &[VarId], x: VarId) -> Option<Place> {
        self.holds.get(&x).copied().filter(|_| !over.contains(&x))
    }

    /// `None` where one of `ys` holds any of it.
    fn none_of(&self, over: &[VarId], ys: &[Arg]) -> Option<()> {
        let held = |y: &Arg| y.var().and_then(|y| self.held(over, y));
        ys.iter().all(|y| held(y).is_none()).then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::IrType::{Object, TObject, UInt8};
    use crate::types::{Alt, CaseOf, CtorInfo};

    fn body(instrs: Vec<Instr>, term: Terminal) -> FnBody {
        FnBody { instrs, term }
    }

    fn name(n: &str) -> Name {
        Name::from_dotted(n)
    }

    fn goes_on(b: &FnBody) -> FxMap<VarId, Vec<Name>> {
        found(&Known::new(|| {}, || {}), b)
    }

    fn vars(xs: &[VarId]) -> Vec<Arg> {
        xs.iter().map(|x| Arg::Var(*x)).collect()
    }

    /// `let x := f ys`
    fn call(x: VarId, f: &str, ys: &[VarId]) -> Instr {
        Instr::Vdecl(x, TObject, Expr::Fap(name(f), vars(ys)))
    }

    /// `let x := proj[i] y`
    fn part(x: VarId, i: u32, y: VarId) -> Instr {
        Instr::Vdecl(x, TObject, Expr::Proj(i, y))
    }

    fn info(cidx: u32, size: u32) -> CtorInfo {
        CtorInfo {
            name: name("C"),
            cidx,
            size,
            usize: 0,
            ssize: 0,
        }
    }

    fn some(x: VarId, y: VarId) -> Instr {
        Instr::Vdecl(x, Object, Expr::Ctor(info(1, 1), vars(&[y])))
    }

    fn ret(x: VarId) -> Terminal {
        Terminal::Ret(Arg::Var(x))
    }

    /// `case x of 0 → first | _ → second`
    fn case(x: VarId, first: FnBody, second: FnBody) -> Terminal {
        Terminal::Case {
            tid: CaseOf::from(name("Option")),
            x,
            x_ty: TObject,
            alts: vec![Alt::Ctor(info(0, 0), first), Alt::Default(second)],
        }
    }

    fn param(x: VarId) -> Param {
        let (borrow, ty) = (false, TObject);
        Param { x, borrow, ty }
    }

    /// `getDeclarationRange?` as Lean's compiler makes it for a program's monad: the range goes into the very cell of the `Option` that was given, if nothing else
    /// holds that. `then`: what comes behind `ofStringPositions`, before the cell is written.
    fn lean_s(then: Vec<Instr>) -> FnBody {
        let write = body(
            vec![Instr::SetTag(8, 0), Instr::Set(8, 0, Arg::Var(13))],
            Terminal::Jmp(2, vars(&[8])),
        );
        let anew = body(vec![some(16, 13)], Terminal::Jmp(2, vars(&[16])));
        let mut hands_on = vec![
            part(10, 1, 6),
            part(11, 0, 7),
            part(12, 1, 7),
            call(13, "Lean.DeclarationRange.ofStringPositions", &[10, 11, 12]),
        ];
        hands_on.extend(then);
        let ends = body(vec![some(15, 14)], ret(15));
        hands_on.push(Instr::Jdecl(2, vec![param(14)], ends));
        let shared = Instr::Vdecl(17, UInt8, Expr::IsShared(5));
        let there = body(
            vec![
                part(6, 0, 2),
                part(7, 0, 5),
                Instr::Jdecl(
                    1,
                    vec![param(8), param(9)],
                    body(hands_on, case(9, write, anew)),
                ),
                shared,
            ],
            case(
                17,
                body(vec![], Terminal::Jmp(1, vars(&[5, 17]))),
                body(vec![], Terminal::Jmp(1, vec![Arg::Erased, Arg::Var(17)])),
            ),
        );
        let none = body(vec![], ret(3));
        body(
            vec![call(5, "Lean.Syntax.getRange?", &[1, 4])],
            case(5, none, there),
        )
    }

    /// spec 043 FR35: a place that a function hands to one of Lean's that says itself what's asked of it, as Lean's own code does, goes on; one with which it does
    /// anything else doesn't.
    #[test]
    fn a_place_that_is_handed_on_goes_on() {
        let names = |b: &FnBody| goes_on(b).remove(&5).map(|all| all.len());
        // (both bytes to the one, and who gave them)
        assert_eq!(names(&lean_s(vec![])), Some(3));
        let all = goes_on(&lean_s(vec![])).remove(&5).expect("it does");
        assert_eq!(all[0], name("Lean.DeclarationRange.ofStringPositions"));
        assert_eq!(all[2], name("Lean.Syntax.getRange?"));
        // it's compared, kept, given to another function, or to the same in the map's place
        for then in [
            call(20, "Nat.decLt", &[11, 1]),
            some(20, 12),
            some(20, 7),
            call(20, "Lean.DeclarationRange.ofStringPositions", &[11, 1, 2]),
            call(20, "Lean.FileMap.utf8RangeToLspRange", &[10, 11]),
            Instr::Vdecl(20, TObject, Expr::Ap(2, vars(&[11]))),
            Instr::Vdecl(20, TObject, Expr::Pap(name("f"), vars(&[8]))),
            Instr::Set(7, 0, Arg::Var(2)),
            Instr::SetTag(7, 1),
            Instr::Set(8, 0, Arg::Var(11)),
        ] {
            assert_eq!(names(&lean_s(vec![then.clone()])), None, "{then:?}");
        }
        // and its line is asked for, too
        let line = call(20, "Lean.FileMap.toPosition", &[10, 11]);
        assert_eq!(names(&lean_s(vec![line])), Some(4));
    }

    /// The same of one byte, which is given back, or whose `Option` is.
    #[test]
    fn a_place_that_is_given_back_doesnt_go_on() {
        let of = |there: FnBody| {
            let none = body(vec![], ret(3));
            let get = call(5, "Lean.Syntax.getPos?", &[1, 4]);
            goes_on(&body(vec![get], case(5, none, there))).contains_key(&5)
        };
        let line = call(7, "Lean.FileMap.toPosition", &[2, 6]);
        assert!(of(body(vec![part(6, 0, 5), line.clone()], ret(7))));
        assert!(!of(body(vec![part(6, 0, 5), line.clone()], ret(6))));
        assert!(!of(body(vec![part(6, 0, 5), line.clone()], ret(5))));
        // a loop that carries it on, and one that ends with it
        let jump = |x| Terminal::Jmp(1, vars(&[x]));
        let turn = |last| case(9, body(vec![], jump(8)), body(vec![], ret(last)));
        let loops = |last| {
            let line = call(9, "Lean.FileMap.toPosition", &[2, 8]);
            let turn = body(vec![line], turn(last));
            body(
                vec![part(6, 0, 5), Instr::Jdecl(1, vec![param(8)], turn)],
                jump(6),
            )
        };
        assert!(of(loops(9)));
        assert!(!of(loops(8)));
        // another function of that name gives nothing that's known
        let other = body(vec![call(5, "Lean.Syntax.getPos", &[1])], ret(3));
        assert!(goes_on(&other).is_empty());
    }
}
