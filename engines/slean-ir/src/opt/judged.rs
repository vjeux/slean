//! spec 048 FR9: what the code generator takes.
//!
//! slean's own passes change where a function counts its references, what it allocates and what it keeps in
//! its frame, and a mistake in one of them frees what is still used. So a pass only proposes. What it made is
//! compiled when a check that is proved in Lean (`proofs/ir-ownership/Own/`, [`super::own`]) says yes to it,
//! else the function is compiled as it was before. The generator takes a [`Judged`], and nothing but this
//! module makes one.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

use super::early;
use super::held_more;
use super::loops::{self, Unpacked};
use super::own::{self, Copied, Granted, InFrame, LeftOut, Meets, Placed, Sig, Sigs};
use super::reuse::{Reused, second_check};
use super::slot;
use super::take;
use crate::code::{FxMap, FxSet};
use crate::jit::JitEnv;
use crate::name::Name;
use crate::types::{Decl, VarId};

/// A function's code that may be compiled.
#[derive(Clone)]
pub struct Judged {
    decl: Arc<Decl>,
    /// The constructors that are made in the function's stack frame.
    frame: InFrame,
    /// Whether the first check said yes to it, as it is. It isn't asked about what an environment gives, nor about code that
    /// does what checked code did.
    checked: bool,
}

impl Judged {
    /// The function `n` as `env` has it: from Lean's compiler or its port, or judged before
    /// ([`super::OverlayEnv`]).
    pub fn given(env: &dyn JitEnv, n: &Name) -> Option<Judged> {
        Some(Judged {
            decl: env.body(n)?,
            frame: InFrame::default(),
            checked: false,
        })
    }

    /// `new`, which is this function but for the names of what it calls, and its own: of two that differ both are copies of the one that `of` says, or that one (`Own.Copies`).
    pub fn copied(&self, new: Arc<Decl>, of: &dyn Fn(&Name) -> Name) -> Result<Judged, String> {
        self.no_frame()?;
        let names = |d: &Decl| {
            let mut d = d.named(&of(d.name()));
            d.map_callees(&|f, _| of(f));
            d
        };
        match names(&new) == names(&self.decl) {
            true => Ok(Judged {
                decl: new,
                frame: InFrame::default(),
                checked: false,
            }),
            false => Err("another function's code".into()),
        }
    }

    /// `decl`, a function that a pass made: another one's copy for a closure that is given to it.
    pub fn made(decl: Arc<Decl>, sigs: &Sigs) -> Result<Judged, String> {
        Judged::certified(decl, InFrame::default(), sigs)
    }

    /// `new` in this function's place, with the constructors `frame` in its stack frame.
    pub fn changed(&self, new: Arc<Decl>, frame: InFrame, sigs: &Sigs) -> Result<Judged, String> {
        self.same_signature(&new)?;
        Judged::certified(new, frame, sigs)
    }

    /// This function holding some of its objects once more than it has to ([`held_more`]), where the check accepts that.
    pub fn holding_more(&self, sigs: &Sigs) -> Option<Result<Judged, String>> {
        self.no_frame().ok()?;
        let (new, _) = held_more::held_more(&self.decl)?;
        Some(self.changed(Arc::new(new), InFrame::default(), sigs))
    }

    /// What calls a function goes by its name, and by what it takes and gives.
    fn same_signature(&self, new: &Decl) -> Result<(), String> {
        let of = |d: &Decl| {
            (
                d.name().clone(),
                d.params().to_vec(),
                d.result_type().clone(),
            )
        };
        match of(&self.decl) == of(new) {
            true => Ok(()),
            false => Err("another signature".into()),
        }
    }

    fn certified(decl: Arc<Decl>, frame: InFrame, sigs: &Sigs) -> Result<Judged, String> {
        own::certify(&decl, &frame, sigs)?;
        Ok(Judged {
            decl,
            frame,
            checked: true,
        })
    }

    /// spec 048 FR18: the calls, by the variables that they are bound to, that take an array which nothing else holds and return it
    /// changed. Its count is 1 there, whatever the index is, so what runs in such a call's place needs not ask for it. Of the
    /// function as it is, not of what a pass makes of it.
    pub fn once(&self, sigs: &Sigs) -> FxSet<VarId> {
        let told = |f: &Name| sigs(f).map(|s| Rc::new(own::Sig::clone(&s).reading()));
        let once = own::once(&self.decl, &self.frame, &told);
        if once.is_empty() {
            return once;
        }
        match own::certify_once(&self.decl, &self.frame, &once, &told) {
            Ok(_) => once,
            Err(why) => {
                let name = self.decl.name();
                slean_base::logln!("jit", "once: {name} refused: {why}");
                FxSet::default()
            }
        }
    }

    /// spec 015 FR124, FR126, FR127: this function with the lengths of its arrays asked for before it gives those away; with the fields taken out of its objects that it never reads
    /// again, if `fields` says so; and with the slots of its arrays emptied whose elements it changes and puts back; and the places; and why others stay. The check (spec 048 FR22) says of
    /// which that changes nothing.
    pub fn taken_out(&self, sigs: &Sigs, fields: bool) -> Option<Tried> {
        // (whoever looks for the places and whoever checks them ask of the same functions, time and again)
        let known: RefCell<FxMap<Name, Option<Rc<Sig>>>> = RefCell::default();
        let sigs: &Sigs = &|f| {
            let mut known = known.borrow_mut();
            known.entry(f.clone()).or_insert_with(|| sigs(f)).clone()
        };
        self.no_frame().ok()?;
        let judged = |new: Decl, places: Placed| {
            let new = self.taken(Arc::new(new), &places, sigs)?;
            Ok((new, places))
        };
        // (one pass after the other, each on what the last one made; and each time the check compares the whole with this function)
        let (mut now, mut why, mut tried): (Option<(Judged, Placed)>, _, _) = (None, vec![], false);
        type Made = Option<(Decl, Placed, Vec<u32>)>;
        let mut then = |pass: &dyn Fn(&Arc<Decl>, Placed, &dyn Fn(u32) -> bool) -> Made| {
            let (was, placed) = match &now {
                Some((d, places)) => (d.decl().clone(), places.clone()),
                None => (self.decl.clone(), Placed::default()),
            };
            let made = as_many(&|may| {
                let (new, places, at) = pass(&was, placed.clone(), may)?;
                Some((judged(new, places), at))
            });
            if let Some((new, more)) = made {
                (tried, now) = (true, new.or(now.take()));
                why.extend(more);
            }
        };
        then(&|was, _, may| {
            let (new, places) = early::asked(was, sigs, may)?;
            let (early, at): (Vec<_>, _) = places.into_iter().unzip();
            let early = early.concat();
            let places = Placed {
                early,
                ..Placed::default()
            };
            Some((new, places, at))
        });
        if fields {
            then(&|was, mut placed, may| {
                let (new, places) = take::take(was, sigs, may)?;
                placed.fields = places.sites;
                Some((new, placed, places.counts))
            });
        }
        then(&|was, mut placed, may| {
            let (new, places) = slot::emptied(was, sigs, may)?;
            let (slots, at) = places.into_iter().unzip();
            placed.slots = slots;
            Some((new, placed, at))
        });
        tried.then_some((now, why))
    }

    /// spec 048 FR22: `new`, which takes fields out and empties slots at these places, and does what this function does.
    fn taken(&self, new: Arc<Decl>, places: &Placed, sigs: &Sigs) -> Result<Judged, String> {
        self.no_frame()?;
        self.same_signature(&new)?;
        own::taken(&self.decl, &new, places, sigs).0?;
        Ok(Judged {
            decl: new,
            frame: InFrame::default(),
            checked: true,
        })
    }

    /// `new`, which a pass made of this function: this one is right, and `new` does what it does. `granted`: what is taken for
    /// granted of the functions of C's that it calls.
    pub fn same(
        &self,
        new: Arc<Decl>,
        sigs: &Sigs,
        granted: &dyn Fn(&Name) -> Granted,
    ) -> Result<Judged, String> {
        self.no_frame()?;
        self.same_signature(&new)?;
        self.right(sigs)?;
        own::same_code(&self.decl, &new, &[], sigs, granted)?;
        own::fit(&new, sigs)?;
        Ok(Judged {
            decl: new,
            frame: InFrame::default(),
            checked: false,
        })
    }

    /// Whether the first check says yes to the function as it is. What compares two codes says something of the new one where it does of the old one.
    pub fn right(&self, sigs: &Sigs) -> Result<(), String> {
        match self.checked {
            true => Ok(()),
            false => own::certify(&self.decl, &self.frame, sigs).map(drop),
        }
    }

    /// `new`, which is this function with its loop's state in variables: as [`Judged::same`], and it is on the stack only
    /// once at a time, since its frame may be larger.
    pub fn unpacked(
        &self,
        new: &Unpacked,
        sigs: &Sigs,
        granted: &dyn Fn(&Name) -> Granted,
    ) -> Result<Judged, String> {
        self.no_frame()?;
        self.same_signature(new.decl())?;
        loops::alone(&self.decl, sigs, granted)?;
        self.right(sigs)?;
        new.verdict(&self.decl, new.decl(), new.state(), sigs, granted)
            .said?;
        own::fit(new.decl(), sigs)?;
        Ok(Judged {
            decl: Arc::new(new.decl().clone()),
            frame: InFrame::default(),
            checked: false,
        })
    }

    /// `new`, which is this function with the code of others, as `callee` gives it, in the place of some calls: this one and
    /// those are right, and `new` does what it does. `right`: what is known of the others already.
    pub fn inlined(
        &self,
        new: Arc<Decl>,
        callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
        sigs: &Sigs,
        right: &mut FxMap<Name, bool>,
    ) -> Result<Judged, String> {
        self.no_frame()?;
        self.same_signature(&new)?;
        let (said, found) = own::inlined(&self.decl, &new, callee, sigs, false);
        said?;
        self.right(sigs)?;
        for f in found.callees() {
            let ask =
                || callee(f).is_some_and(|d| own::certify(&d, &InFrame::default(), sigs).is_ok());
            if !*right.entry(f.clone()).or_insert_with(ask) {
                return Err(format!("{f} is not known to be right"));
            }
        }
        Ok(Judged {
            decl: new,
            frame: InFrame::default(),
            checked: false,
        })
    }

    /// `new`, which is this function without some of the closures that it makes, or the copy `copy` of it for one that it's given (spec 048 FR25). `copies`: every copy that the unit has.
    pub fn unmade(
        &self,
        new: Arc<Decl>,
        copy: Option<&Copied>,
        copies: &[Copied],
        sigs: &Sigs,
    ) -> Result<Judged, String> {
        self.no_frame()?;
        let (said, _) = unmade_verdict(&self.decl, &new, copy, copies, sigs);
        said?;
        if copy.is_none() {
            self.same_signature(&new)?;
        }
        Judged::certified(new, InFrame::default(), sigs)
    }

    /// `new`, which is this function writing into cells it empties: the same code otherwise, and a cell written
    /// is the function's alone. What the new object has in common with what is there is not written.
    pub fn reused(&self, new: &Reused, sigs: &Sigs) -> Result<Judged, String> {
        self.no_frame()?;
        let decl = own::leaving(new.decl(), new.cells(), sigs)?;
        let same = match (&*self.decl, &decl) {
            (Decl::Fdecl { body: was, .. }, Decl::Fdecl { body: is, .. }) => {
                second_check(new.waiting(), was, is)
            }
            _ => false,
        };
        if !same {
            return Err("not the same code, or a number kept from the last object".into());
        }
        self.changed(Arc::new(decl), InFrame::default(), sigs)
    }

    /// What compares two codes says nothing of objects in the frame.
    fn no_frame(&self) -> Result<(), String> {
        match self.frame.is_empty() {
            true => Ok(()),
            false => Err("it has objects in its frame".into()),
        }
    }

    /// `decl`, as an environment would give it.
    #[cfg(test)]
    pub fn test(decl: Arc<Decl>) -> Judged {
        Judged {
            decl,
            frame: InFrame::default(),
            checked: false,
        }
    }

    pub fn decl(&self) -> &Arc<Decl> {
        &self.decl
    }

    pub fn frame(&self) -> &InFrame {
        &self.frame
    }
}

/// What's left of a function whose places were tried, with those that the check says yes to, if any; and why not to the others.
pub type Tried<T = (Judged, Placed)> = (Option<T>, Vec<String>);

/// How often [`as_many`] asks the check about one function, at most: enough to find 4 places that are refused among 1,000, or to ask for each of 32 alone.
const QUESTIONS: usize = 64;

/// What `made` gives with all of its places, which it numbers. If the check doesn't say yes to all together, it's asked for each half, beside those places that it has said yes to, and so on
/// down to a single one; but not where there are too many ways for it, if the places are few: with one of them there are hardly fewer. `None`: there's no place.
fn as_many<T>(
    made: &dyn Fn(&dyn Fn(u32) -> bool) -> Option<(Result<T, String>, Vec<u32>)>,
) -> Option<Tried<T>> {
    let (all, numbers) = made(&|_| true)?;
    let mut said = match all {
        Ok(all) => return Some((Some(all), Vec::new())),
        Err(why) if why.ends_with(own::TOO_MANY_WAYS) && numbers.len() < QUESTIONS => {
            return Some((None, vec![why]));
        }
        Err(why) => Some(why),
    };
    let (mut now, mut why) = (None, Vec::new());
    let mut right: FxSet<u32> = FxSet::default();
    // (those that are still to be asked for, the next ones last)
    let mut todo = vec![&numbers[..]];
    let mut asked = 1;
    while let Some(these) = todo.pop() {
        let refused = match said.take() {
            Some(why) => Some(why),
            None if asked == QUESTIONS => {
                why.push(format!("{} places not asked for", these.len()));
                continue;
            }
            None => {
                asked += 1;
                right.extend(these);
                match made(&|k| right.contains(&k)) {
                    Some((Ok(new), _)) => {
                        now = Some(new);
                        continue;
                    }
                    Some((Err(e), _)) => Some(e),
                    None => None,
                }
            }
        };
        these.iter().for_each(|k| _ = right.remove(k));
        match these {
            [] => {}
            [_] => why.extend(refused),
            _ => {
                let (first, then) = these.split_at(these.len() / 2);
                todo.extend([then, first]);
            }
        }
    }
    Some((now, why))
}

/// What the comparison of two codes says, and the pairs of blocks where it stopped, as Lean's version reads them: for the two to
/// say the same (spec 048 FR8).
pub struct Verdict {
    pub said: Result<(), String>,
    meets: Meets,
}

impl Verdict {
    pub(super) fn of((said, meets): (Result<(), String>, Meets)) -> Verdict {
        Verdict { said, meets }
    }

    pub fn meets(&self) -> String {
        self.meets.to_string()
    }

    /// Of `new` in the place of `old`.
    pub fn changed(
        old: &Decl,
        new: &Decl,
        sigs: &Sigs,
        granted: &dyn Fn(&Name) -> Granted,
    ) -> Verdict {
        Verdict::of(own::compared(old, new, &[], sigs, granted))
    }
}

/// What the comparison of the two codes alone says of `new`, `old` with the code of functions that `callee` gives in the place of some
/// calls, and what it found: for the proved version to say the same (spec 048 FR10).
pub(crate) fn inline_verdict(
    old: &Decl,
    new: &Decl,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    sigs: &Sigs,
) -> (Result<(), String>, own::Found) {
    own::inlined(old, new, callee, sigs, true)
}

/// What the comparison of the two codes alone says of `new`, `old` without some of its closures or the copy `copy` of it, and what it found (spec 048 FR25).
pub(crate) fn unmade_verdict(
    old: &Decl,
    new: &Decl,
    copy: Option<&Copied>,
    copies: &[Copied],
    sigs: &Sigs,
) -> (Result<(), String>, LeftOut) {
    match copy {
        None => own::unmade(old, new, copies, sigs),
        Some(copy) => own::unmade_copy(old, new, copy, copies, sigs),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::c_fn::Element;
    use crate::types::{
        Alt, Arg, CtorInfo, DeclInfo, Expr, FnBody, Instr, IrType, LitObj, LitVal, Nat, Param,
        Terminal,
    };

    fn param(x: VarId, borrow: bool) -> Param {
        Param {
            x,
            borrow,
            ty: IrType::Object,
        }
    }

    /// spec 048 FR10: a copy of a function is that function but for its name and the names of what it calls, each of which is the one that it had or a copy of that one.
    #[test]
    fn a_copy_is_the_function_but_for_the_names() {
        use crate::conv::of_others::{is_here_of, name_here};
        let declared = |f: &Name| *f == Name::from_dotted("M.k._slean_here");
        let of_here = |f: &Name| is_here_of(f, &declared);
        let of = |f: &str| Name::from_dotted(f);
        let function = |f: Name, calls: [Name; 2], n: VarId| {
            let [g, h] = calls;
            let instrs = vec![
                Instr::Vdecl(2, IrType::Object, Expr::Fap(g, vec![Arg::Var(1)])),
                Instr::Vdecl(3, IrType::Object, Expr::Pap(h, vec![Arg::Var(n)])),
            ];
            Arc::new(Decl::Fdecl {
                name: f,
                params: vec![param(1, false)],
                ty: IrType::Object,
                body: FnBody {
                    instrs,
                    term: Terminal::Ret(Arg::Var(3)),
                },
                info: DeclInfo::default(),
            })
        };
        let was = Judged {
            decl: function(of("M.f"), [of("M.g"), of("M.h._boxed")], 2),
            frame: InFrame::default(),
            checked: false,
        };
        let here = |f: &str| name_here(&of(f));
        assert_eq!(here("M.h._boxed"), of("M.h._slean_here._boxed"));
        let copied = |new: Arc<Decl>| was.copied(new, &of_here).map(|d| d.decl().clone());
        let copy = function(here("M.f"), [here("M.g"), here("M.h._boxed")], 2);
        assert_eq!(copied(copy.clone()), Ok(copy));
        // (its calls may go to the functions themselves, and a function may have a copy called alone)
        assert!(copied(function(here("M.f"), [of("M.g"), here("M.h._boxed")], 2)).is_ok());
        assert!(copied(function(of("M.f"), [here("M.g"), of("M.h._boxed")], 2)).is_ok());
        for other in [
            function(here("M.g"), [of("M.g"), of("M.h._boxed")], 2),
            function(here("M.f"), [here("M.h"), here("M.h._boxed")], 2),
            function(here("M.f"), [here("M.g"), here("M.h")], 2),
            // (a function that a module declares by such a name is no copy)
            function(here("M.f"), [here("M.k"), here("M.h._boxed")], 2),
            function(here("M.k"), [here("M.g"), here("M.h._boxed")], 2),
            function(here("M.f"), [here("M.g"), here("M.h._boxed")], 1),
        ] {
            assert!(copied(other).is_err());
        }
    }

    /// spec 015 FR126: where the check refuses some places of many, it's asked for the others by halves, so a few more times than there are refused ones, and never more than
    /// [`QUESTIONS`]; and each that it says yes to is in what's left.
    #[test]
    fn the_places_that_are_refused_are_found_by_halves() {
        let tried = |n: u32, wrong: &[u32], too_many: bool| {
            let asked = std::cell::Cell::new(0);
            let made = |may: &dyn Fn(u32) -> bool| {
                asked.set(asked.get() + 1);
                let these: Vec<u32> = (0..n).filter(|k| may(*k)).collect();
                let refused = these.iter().find(|k| wrong.contains(k));
                let said = match refused {
                    Some(_) if too_many => Err(format!("here: {}", own::TOO_MANY_WAYS)),
                    Some(k) => Err(format!("place {k}")),
                    None => Ok(these.clone()),
                };
                (!these.is_empty()).then_some((said, these))
            };
            let (now, why) = as_many(&made)?;
            Some((now, why, asked.get()))
        };
        let but = |n: u32, wrong: &[u32]| (0..n).filter(|k| !wrong.contains(k)).collect();
        assert_eq!(tried(0, &[], false), None);
        assert_eq!(tried(9, &[], false), Some((Some(but(9, &[])), vec![], 1)));
        assert_eq!(
            tried(1, &[0], false),
            Some((None, vec!["place 0".into()], 1))
        );
        let (now, why, asked) = tried(500, &[7, 311], false).expect("places");
        assert_eq!(now, Some(but(500, &[7, 311])));
        assert_eq!(
            (why, asked <= 40),
            (vec!["place 7".into(), "place 311".into()], true),
            "{asked}"
        );
        // (all of them, more than are asked for)
        let all: Vec<u32> = (0..500).collect();
        let (now, why, asked) = tried(500, &all, false).expect("places");
        assert_eq!((now, asked), (None, QUESTIONS));
        assert!(
            why.iter().any(|w| w.ends_with("places not asked for")),
            "{why:?}"
        );
        // few places aren't what makes too many ways; many may be
        assert_eq!(tried(9, &[8], true).map(|t| (t.0, t.2)), Some((None, 1)));
        assert_eq!(
            tried(500, &[499], true).map(|t| t.0),
            Some(Some(but(500, &[499])))
        );
    }

    fn pair() -> CtorInfo {
        CtorInfo {
            name: Name::from_dotted("Prod.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        }
    }

    fn set(x: VarId, e: Expr) -> Instr {
        Instr::Vdecl(x, IrType::Object, e)
    }

    fn call(f: &str, x: VarId) -> Instr {
        set(9, Expr::Fap(Name::from_dotted(f), vec![Arg::Var(x)]))
    }

    fn count(x: VarId, up: bool) -> Instr {
        let (n, check, persistent) = (1, true, false);
        match up {
            true => Instr::Inc {
                x,
                n,
                check,
                persistent,
            },
            false => Instr::Dec {
                x,
                n,
                check,
                persistent,
            },
        }
    }

    /// `x_6`, a number of the type that the store `i` writes, unboxed from `x_1`.
    fn number(i: &Instr) -> Instr {
        let t = match i {
            Instr::SSet(_, _, _, _, t) => t.clone(),
            _ => IrType::USize,
        };
        Instr::Vdecl(6, t, Expr::Unbox(1))
    }

    /// What the check says of `M.f (x_1 : Object) := let x_3 := (x_1, _); …`, the pair in its frame, as another
    /// one, `x_4`, would be.
    fn check(then: Vec<Instr>, end: Terminal) -> Result<(), String> {
        check_at([0, 1], then, end)
    }

    /// The same. `places`: where the two are.
    fn check_at(places: [u32; 2], mut then: Vec<Instr>, end: Terminal) -> Result<(), String> {
        then.insert(
            0,
            set(3, Expr::Ctor(pair(), vec![Arg::Var(1), Arg::Erased])),
        );
        let d = Arc::new(Decl::Fdecl {
            name: Name::from_dotted("M.f"),
            params: vec![param(1, false)],
            ty: IrType::Object,
            body: FnBody {
                instrs: then,
                term: end,
            },
            info: DeclInfo::default(),
        });
        // `M.read` leaves what it borrows untouched, `M.look` doesn't say, `M.take` takes it, `M.two` two of them;
        // `M.word` takes a `USize` and gives a `UInt8`, `M.tagged` takes a small number, and `M.element` reads an
        // array's element
        let sigs = |f: &Name| {
            let f = f.to_string();
            let mut one = param(1, f == "M.read" || f == "M.look");
            let mut ret = IrType::Object;
            if f == "M.word" {
                (one.ty, ret) = (IrType::USize, IrType::UInt8);
            }
            if f == "M.tagged" {
                one = Param {
                    ty: IrType::Tagged,
                    ..param(1, true)
                };
            }
            let takes = match &*f {
                "M.two" => 2,
                "M.element" => 4,
                _ => 1,
            };
            let (array, default) = (1, None);
            Some(Rc::new(own::Sig {
                params: vec![one; takes],
                untouched: vec![f == "M.read"],
                c: false,
                ret,
                held: Vec::new(),
                held_ret: false,
                element: (f == "M.element").then_some(Element { array, default }),
                on_array: None,
                c_fn: None,
                counted: false,
            }))
        };
        let was = Judged::test(d.clone());
        let frame = [3, 4].into_iter().zip(places).collect();
        was.changed(d, frame, &sigs).map(drop)
    }

    /// spec 048 FR9, spec 015 FR25: whatever a pass gets wrong about an object in the frame, the check sees it: it
    /// is counted, asked whether it is shared, returned, kept by a closure or an object, given away or to a
    /// function that may keep it, used when it is gone, or still there when the function returns.
    #[test]
    fn an_object_of_the_frame_is_only_read_and_gone_at_the_end() {
        let ret = |x| Terminal::Ret(Arg::Var(x));
        let gone = || vec![count(1, false), Instr::Del(3)];
        let read = || vec![call("M.read", 3)];
        let then = |a: Vec<Instr>, b: Vec<Instr>| [a, b].concat();
        assert_eq!(check(then(read(), gone()), ret(9)), Ok(()));
        let asked = Instr::Vdecl(5, IrType::UInt8, Expr::IsShared(3));
        let closure = set(9, Expr::Pap(Name::from_dotted("M.two"), vec![Arg::Var(3)]));
        let object = set(9, Expr::Ctor(pair(), vec![Arg::Var(3), Arg::Erased]));
        for (wrong, end, why) in [
            (vec![count(3, true)], ret(3), "x_3 is counted"),
            (vec![count(3, false)], ret(1), "given away"),
            (vec![asked], ret(1), "asked whether it is shared"),
            (vec![], ret(3), "given away"),
            (vec![closure], ret(9), "given away"),
            (vec![object], ret(9), "given away"),
            (vec![call("M.take", 3)], ret(9), "given away"),
            (vec![call("M.look", 3)], ret(9), "does not promise it"),
            (then(gone(), read()), ret(9), "after it may have been freed"),
            (read(), ret(9), "left when the function returns"),
        ] {
            let said = check(wrong.clone(), end).unwrap_err();
            assert!(said.contains(why), "{wrong:?}: {said}");
        }
    }

    /// spec 048 FR9, spec 015 FR25: a place in the frame has one object at a time. So a turn of a loop may not make its own
    /// while the last turn's is there, and another object can have the place only once the one before has gone, on every way.
    #[test]
    fn a_place_in_the_frame_holds_one_object_at_a_time() {
        let made = || set(4, Expr::Ctor(pair(), vec![Arg::Erased; 2]));
        // f x_1 := let x_3 := (x_1, _); del x_3; jmp block_1 x_1, where block_1 x_5 := …; jmp block_1 y
        let turn = |instrs: Vec<Instr>, y: VarId| {
            let again = FnBody {
                instrs,
                term: Terminal::Jmp(1, vec![Arg::Var(y)]),
            };
            let block = Instr::Jdecl(1, vec![param(5, false)], again);
            let start = Terminal::Jmp(1, vec![Arg::Var(1)]);
            check(vec![block, Instr::Del(3)], start)
        };
        assert_eq!(turn(vec![made(), Instr::Del(4)], 5), Ok(()));
        let said = turn(vec![made()], 4).unwrap_err();
        let still = "is taken while the last one is still there";
        assert!(said.contains(still), "{said}");

        let gone = |x| Instr::Del(x);
        let end = || Terminal::Ret(Arg::Var(1));
        for (places, then, right) in [
            ([0, 1], vec![made(), gone(4), gone(3)], true),
            ([0, 0], vec![gone(3), made(), gone(4)], true),
            ([0, 0], vec![made(), gone(4), gone(3)], false),
            ([7, 7], vec![made(), gone(3), gone(4)], false),
        ] {
            let said = check_at(places, then, end());
            let is = said.as_ref().map_err(|why| why.contains(still));
            assert_eq!(is, if right { Ok(&()) } else { Err(true) }, "{said:?}");
        }
        // (on one of two ways to a block it's there still, and nobody there knows of it)
        let ways = |instrs: Vec<Instr>| {
            let way = |instrs: Vec<Instr>| {
                let term = Terminal::Jmp(1, vec![Arg::Var(1)]);
                Alt::Default(FnBody { instrs, term })
            };
            let bool = |cidx| CtorInfo {
                name: Name::from_dotted(["Bool.false", "Bool.true"][cidx as usize]),
                cidx,
                size: 0,
                usize: 0,
                ssize: 0,
            };
            let Alt::Default(one) = way(instrs) else {
                unreachable!()
            };
            let case = Terminal::Case {
                tid: Name::from_dotted("Bool").into(),
                x: 6,
                x_ty: IrType::UInt8,
                alts: vec![Alt::Ctor(bool(0), one), way(vec![gone(3)])],
            };
            let again = FnBody {
                instrs: vec![made(), gone(4)],
                term: Terminal::Ret(Arg::Var(5)),
            };
            let block = Instr::Jdecl(1, vec![param(5, false)], again);
            // (a number that nobody knows)
            let of = Instr::Vdecl(
                7,
                IrType::USize,
                Expr::Lit(LitVal::Num(Nat::Small(3)), LitObj(0)),
            );
            let word = Expr::Fap(Name::from_dotted("M.word"), vec![Arg::Var(7)]);
            let flag = Instr::Vdecl(6, IrType::UInt8, word);
            check_at([0, 0], vec![block, of, flag], case)
        };
        assert_eq!(ways(vec![gone(3)]), Ok(()));
        let said = ways(vec![]).unwrap_err();
        assert_eq!(said, "no state tells of a jump to block 1");
    }

    /// spec 048 FR9: what the proof takes as given and the generator goes by. The generator knows an object of the
    /// frame by its variable, so freed under another name it would be given to the allocator; and it makes room
    /// there for object fields alone.
    #[test]
    fn an_object_of_the_frame_keeps_its_name_and_its_room() {
        let freed = |x| {
            let again = FnBody {
                instrs: vec![Instr::Del(x)],
                term: Terminal::Ret(Arg::Var(1)),
            };
            let block = Instr::Jdecl(1, vec![param(5, true)], again);
            check(vec![block], Terminal::Jmp(1, vec![Arg::Var(3)]))
        };
        assert_eq!(freed(3), Ok(()));
        let said = freed(5).unwrap_err();
        assert!(said.contains("its object is another variable's"), "{said}");

        let made = |size: u32, usize: u32, ssize: u32| {
            let c = CtorInfo {
                size,
                usize,
                ssize,
                ..pair()
            };
            let ys = vec![Arg::Erased; size as usize];
            let end = Terminal::Ret(Arg::Var(1));
            check(
                vec![Instr::Del(3), set(4, Expr::Ctor(c, ys)), Instr::Del(4)],
                end,
            )
        };
        assert_eq!(made(2, 0, 0), Ok(()));
        for (size, usize, ssize) in [(2, 1, 0), (2, 0, 8), (0, 0, 0), (200, 0, 0)] {
            let said = made(size, usize, ssize).unwrap_err();
            assert!(said.contains("no place in the frame"), "{said}");
        }
        for wrong in [
            Instr::Set(3, 0, Arg::Erased),
            Instr::SetTag(3, 1),
            Instr::USet(3, 2, 6),
            Instr::SSet(3, 2, 0, 6, IrType::UInt8),
        ] {
            let then = vec![number(&wrong), wrong.clone(), Instr::Del(3)];
            let said = check(then, Terminal::Ret(Arg::Var(1))).unwrap_err();
            assert!(said.contains("it is in the frame"), "{wrong:?}: {said}");
        }
    }

    /// spec 048 FR9: a field that an object hasn't got is neither read nor written where its constructor is known. In
    /// the proof such code finds a value of another type than its own, which says nothing of what the machine does.
    #[test]
    fn a_field_that_an_object_has_not_is_neither_read_nor_written() {
        // x_7: two objects, a `USize` and 12 other bytes, on the heap
        let c = CtorInfo {
            usize: 1,
            ssize: 12,
            ..pair()
        };
        let with = |i: Instr| {
            let x7 = set(7, Expr::Ctor(c.clone(), vec![Arg::Erased; 2]));
            let then = vec![Instr::Del(3), number(&i), x7, i, count(7, false)];
            check(then, Terminal::Ret(Arg::Var(1)))
        };
        let (object, word) = (IrType::Object, IrType::USize);
        let read = |t: &IrType, e: Expr| Instr::Vdecl(8, t.clone(), e);
        let bytes = |o: u32, t: IrType| {
            let read = read(&t, Expr::SProj(3, o, 7));
            [read, Instr::SSet(7, 3, o, 6, t)]
        };
        let mut right = vec![
            read(&object, Expr::Proj(1, 7)),
            read(&word, Expr::UProj(2, 7)),
            Instr::Set(7, 1, Arg::Erased),
            Instr::USet(7, 2, 6),
        ];
        right.extend(bytes(0, IrType::UInt64));
        right.extend(bytes(8, IrType::Float32));
        right.extend(bytes(11, IrType::UInt8));
        for i in right {
            assert_eq!(with(i.clone()), Ok(()), "{i:?}");
        }
        let mut wrong = vec![
            read(&object, Expr::Proj(2, 7)),
            read(&word, Expr::UProj(1, 7)),
            read(&word, Expr::UProj(3, 7)),
            read(&IrType::UInt8, Expr::SProj(2, 0, 7)),
            Instr::Set(7, 2, Arg::Erased),
            Instr::Set(7, 7, Arg::Erased),
            Instr::USet(7, 1, 6),
            Instr::USet(7, 3, 6),
            Instr::SSet(7, 2, 0, 6, IrType::UInt8),
        ];
        wrong.extend(bytes(5, IrType::UInt64));
        wrong.extend(bytes(9, IrType::Float32));
        wrong.extend(bytes(12, IrType::UInt8));
        for i in wrong {
            let said = with(i.clone()).unwrap_err();
            assert!(said.contains("no such field"), "{i:?}: {said}");
        }
        let few = check(
            vec![Instr::Del(3), set(7, Expr::Ctor(pair(), vec![Arg::Erased]))],
            Terminal::Ret(Arg::Var(7)),
        );
        assert!(few.unwrap_err().contains("another number of fields"));
        let large = |cidx: u32, size: u32, ssize: u32| {
            let c = CtorInfo {
                cidx,
                size,
                ssize,
                ..pair()
            };
            let x7 = set(7, Expr::Ctor(c, vec![Arg::Erased; size as usize]));
            check(vec![Instr::Del(3), x7], Terminal::Ret(Arg::Var(7)))
        };
        assert_eq!(large(243, 255, 1023), Ok(()));
        for (cidx, size, ssize) in [(244, 2, 0), (0, 256, 0), (0, 2, 1024)] {
            let said = large(cidx, size, ssize).unwrap_err();
            assert!(said.contains("larger than an object can be"), "{said}");
        }
        assert_eq!(with(Instr::SetTag(7, 243)), Ok(()));
        let said = with(Instr::SetTag(7, 244)).unwrap_err();
        assert!(said.contains("a tag that no object has"), "{said}");
    }

    /// spec 048 FR9: a number is not used as an object's address, nor a constructor's object as a closure or as an
    /// array, where it is known which it is.
    #[test]
    fn what_is_known_of_a_value_goes_before_its_type() {
        // x_7: a number, or a pair
        let with = |c: CtorInfo, i: Instr| {
            let ys = vec![Arg::Erased; c.size as usize];
            let then = vec![Instr::Del(3), set(7, Expr::Ctor(c, ys)), i];
            check(then, Terminal::Ret(Arg::Var(1)))
        };
        let number = || CtorInfo { size: 0, ..pair() };
        let read = |t: IrType, e: Expr| Instr::Vdecl(8, t, e);
        assert_eq!(with(number(), count(7, true)), Ok(()));
        let (n, check, persistent) = (1, false, false);
        let x = 7;
        for wrong in [
            Instr::Inc {
                x,
                n,
                check,
                persistent,
            },
            Instr::Dec {
                x,
                n,
                check,
                persistent,
            },
            read(IrType::UInt64, Expr::Unbox(7)),
            read(IrType::Float32, Expr::Unbox(7)),
            read(IrType::USize, Expr::UProj(0, 7)),
            read(IrType::UInt8, Expr::SProj(0, 0, 7)),
        ] {
            let said = with(number(), wrong.clone()).unwrap_err();
            assert!(said.contains("it is a number"), "{wrong:?}: {said}");
        }
        let small = || read(IrType::UInt8, Expr::Unbox(7));
        assert_eq!(with(number(), small()), Ok(()));
        let said = with(pair(), small()).unwrap_err();
        assert!(said.contains("it is an object"), "{said}");

        let call = || read(IrType::Object, Expr::Ap(7, vec![Arg::Erased]));
        assert_eq!(with(number(), call()), Ok(()));
        let said = with(pair(), call()).unwrap_err();
        assert!(said.contains("it is no closure"), "{said}");
        let f = Name::from_dotted("M.element");
        let ys = vec![Arg::Erased, Arg::Var(7), Arg::Erased, Arg::Erased];
        let said = with(pair(), read(IrType::Object, Expr::Fap(f, ys))).unwrap_err();
        assert!(said.contains("it is no array"), "{said}");
    }

    /// spec 048 FR9: a case goes on where the generator does: that tests no `object` for a number, takes a `tagged`
    /// value for one, and where no alternative is for what the value is, enters the last.
    #[test]
    fn a_case_is_on_what_its_value_is() {
        // x_7 is a pair, or a number, and the alternatives are for a constructor each
        let case = |of: CtorInfo, x_ty: IrType, alts: &[CtorInfo]| {
            let ys = vec![Arg::Erased; of.size as usize];
            let then = vec![
                Instr::Del(3),
                Instr::Vdecl(7, IrType::TObject, Expr::Ctor(of, ys)),
                count(7, false),
            ];
            let end = |c: &CtorInfo| {
                let (instrs, term) = (vec![], Terminal::Ret(Arg::Var(1)));
                Alt::Ctor(c.clone(), FnBody { instrs, term })
            };
            let term = Terminal::Case {
                tid: Name::from_dotted("T").into(),
                x: 7,
                x_ty,
                alts: alts.iter().map(end).collect(),
            };
            check(then[..2].to_vec(), term.clone()).and_then(|()| check(then, term))
        };
        let none = || CtorInfo {
            cidx: 1,
            size: 0,
            ..pair()
        };
        let both = [pair(), none()];
        assert_eq!(case(none(), IrType::TObject, &both), Ok(()));
        for (of, x_ty, alts, why) in [
            (none(), IrType::Object, &both[..], "takes x_7 for obj"),
            (pair(), IrType::Tagged, &both[..], "takes x_7 for tagged"),
            (
                none(),
                IrType::TObject,
                &both[..1],
                "nothing for what x_7 is",
            ),
            (
                pair(),
                IrType::TObject,
                &both[1..],
                "nothing for what x_7 is",
            ),
        ] {
            let said = case(of, x_ty, alts).unwrap_err();
            assert!(said.contains(why), "{said}");
        }
    }

    /// spec 048 FR9: each variable is bound once, since the generator keeps what it knows by variable; and it is used
    /// as what its type says, a number as a number of its size, and an object as an object.
    #[test]
    fn a_variable_is_one_value_and_used_as_its_type() {
        use IrType::{Erased, Float, Object, TObject, Tagged, UInt8, UInt32, USize};
        let instr = |x: VarId, t: IrType, e: Expr| Instr::Vdecl(x, t, e);
        // x_4 is a `Float`, x_5 a `UInt32`, x_6 a `USize`, x_7 an object
        let with = |i: Instr, end: Terminal| {
            let start = vec![
                Instr::Del(3),
                instr(4, Float, Expr::Unbox(1)),
                instr(5, UInt32, Expr::Unbox(1)),
                instr(6, USize, Expr::Unbox(1)),
                set(7, Expr::Proj(0, 1)),
            ];
            check([start, vec![i]].concat(), end)
        };
        let ret = |x| Terminal::Ret(Arg::Var(x));
        let two = Name::from_dotted("M.word");
        let call = |ty: IrType, y| instr(8, ty, Expr::Fap(two.clone(), vec![Arg::Var(y)]));
        assert_eq!(with(call(UInt8, 6), ret(1)), Ok(()));
        let take = |ty: IrType| {
            instr(
                8,
                ty,
                Expr::Fap(Name::from_dotted("M.read"), vec![Arg::Var(7)]),
            )
        };
        let tagged = |y| Expr::Fap(Name::from_dotted("M.tagged"), vec![Arg::Var(y)]);
        let words = CtorInfo { usize: 1, ..pair() };
        let literal = |n| Expr::Lit(LitVal::Num(Nat::Small(n)), LitObj::default());
        assert_eq!(with(instr(8, UInt8, literal(255)), ret(1)), Ok(()));
        let small = with(instr(8, Tagged, literal((1 << 63) - 1)), ret(1));
        assert_eq!(small, Ok(()));
        let big = Expr::Lit(LitVal::Num(Nat::Big(vec![0, 1])), LitObj::default());
        let closure = |n: usize| Expr::Pap(Name::from_dotted("M.two"), vec![Arg::Erased; n]);
        for (wrong, why) in [
            (set(7, Expr::Proj(0, 1)), "x_7 is bound twice"),
            (call(UInt8, 5), "x_5 is used as usize, and it is u32"),
            (call(UInt8, 7), "x_7 is used as usize, and it is obj"),
            (call(UInt32, 6), "gives no u32"),
            (call(Object, 6), "gives no obj"),
            (instr(8, USize, Expr::Proj(0, 1)), "it is none"),
            (instr(8, Object, Expr::UProj(0, 1)), "it is none"),
            (instr(8, UInt32, Expr::IsShared(1)), "it is none"),
            (instr(8, Object, Expr::Unbox(1)), "it is none"),
            (instr(8, UInt8, literal(256)), "it is none"),
            (instr(8, UInt32, literal(1 << 32)), "it is none"),
            (instr(8, Tagged, literal(1 << 63)), "it is none"),
            (instr(8, Tagged, big), "it is none"),
            (
                instr(8, USize, Expr::Ctor(words.clone(), vec![])),
                "it is none",
            ),
            (
                set(8, Expr::Ctor(pair(), vec![Arg::Var(5); 2])),
                "x_5 is used as tobj",
            ),
            (
                set(8, Expr::Pap(Name::from_dotted("M.two"), vec![Arg::Var(5)])),
                "x_5 is used as tobj",
            ),
            (set(8, closure(2)), "holds all that it takes"),
            (
                set(8, Expr::Ap(1, vec![Arg::Var(5)])),
                "x_5 is used as tobj",
            ),
            (set(8, Expr::Proj(0, 5)), "x_5 is used as tobj"),
            (instr(8, UInt32, Expr::Unbox(6)), "x_6 is used as tobj"),
            (
                instr(8, TObject, Expr::Box(USize, 5)),
                "x_5 is used as usize",
            ),
            (instr(8, TObject, Expr::Box(Object, 7)), "for a number"),
            (Instr::SSet(1, 0, 0, 7, Object), "for a number"),
            // an object that nobody would count any more
            (take(Tagged), "gives no tagged"),
            (take(Erased), "gives no"),
            (instr(8, Object, tagged(7)), "x_7 is used as tagged"),
            (Instr::Set(1, 0, Arg::Var(5)), "x_5 is used as tobj"),
            (Instr::Set(5, 0, Arg::Erased), "x_5 is used as tobj"),
            (Instr::USet(1, 0, 5), "x_5 is used as usize"),
            (Instr::USet(5, 0, 6), "x_5 is used as tobj"),
            (Instr::SSet(1, 0, 0, 5, UInt8), "x_5 is used as u8"),
            (Instr::SSet(5, 0, 0, 5, UInt32), "x_5 is used as tobj"),
            (Instr::SetTag(5, 0), "x_5 is used as tobj"),
            (Instr::Del(5), "x_5 is used as tobj"),
            (count(5, true), "x_5 is used as tobj"),
            (count(5, false), "x_5 is used as tobj"),
        ] {
            let said = with(wrong.clone(), ret(1)).unwrap_err();
            assert!(said.contains(why), "{wrong:?}: {said}");
        }
        let nothing = || instr(8, UInt8, literal(0));
        let jump = |y| {
            let instrs = vec![];
            let body = FnBody {
                instrs,
                term: ret(1),
            };
            let block = Instr::Jdecl(1, vec![param(9, true)], body);
            with(block, Terminal::Jmp(1, vec![y]))
        };
        assert_eq!(jump(Arg::Var(7)), Ok(()));
        let case = |x: VarId, x_ty: IrType, of: CtorInfo| {
            let (instrs, term) = (vec![], ret(1));
            let one = Alt::Ctor(of, FnBody { instrs, term });
            let tid = Name::from_dotted("T").into();
            let alts = vec![one];
            with(nothing(), Terminal::Case { tid, x, x_ty, alts })
        };
        let empty = || CtorInfo { size: 0, ..pair() };
        assert_eq!(case(5, UInt32, empty()), Ok(()));
        for (said, why) in [
            (with(nothing(), ret(5)), "x_5 is used as obj"),
            (jump(Arg::Var(5)), "x_5 is used as obj"),
            (case(5, UInt8, empty()), "x_5 is used as u8"),
            (case(5, UInt32, pair()), "x_5, which is u32"),
            (case(4, Float, empty()), "x_4, which is float"),
        ] {
            let said = said.unwrap_err();
            assert!(said.contains(why), "{said}");
        }
    }

    /// spec 048 FR9: a caller may give an object for a parameter that was erased, and tells nobody: neither what the call
    /// takes nor its proof knows of it. So a function may do anything with such a parameter but look at it.
    #[test]
    fn a_parameter_that_was_erased_is_not_looked_at() {
        let name = |f: &str| Name::from_dotted(f);
        let erased = |x| Param {
            ty: IrType::Erased,
            ..param(x, false)
        };
        // `M.f (x_1 : ◾) (x_2 : Object)`; `M.none` and `M.two` take the same
        let sigs = |_: &Name| {
            Some(Rc::new(own::Sig {
                params: vec![erased(1), param(2, false)],
                untouched: vec![],
                held: vec![],
                held_ret: false,
                c: false,
                ret: IrType::Object,
                element: None,
                on_array: None,
                c_fn: None,
                counted: false,
            }))
        };
        let with = |instrs: Vec<Instr>, term: Terminal| {
            let body = FnBody { instrs, term };
            let d = Decl::Fdecl {
                name: name("M.f"),
                params: vec![erased(1), param(2, false)],
                ty: IrType::Object,
                body,
                info: DeclInfo::default(),
            };
            Judged::made(Arc::new(d), &sigs).map(drop)
        };
        let ret = |x| Terminal::Ret(Arg::Var(x));
        let given = |ys: Vec<Arg>| set(9, Expr::Fap(name("M.none"), ys));
        let (x1, x2) = (Arg::Var(1), Arg::Var(2));
        assert_eq!(with(vec![], ret(2)), Ok(()));
        for first in [Arg::Erased, x1, x2] {
            let said = with(vec![given(vec![first, x2])], ret(9));
            assert_eq!(said, Ok(()), "{first:?}");
            // (and what comes after that call is looked at)
            let after = with(vec![given(vec![first, x2]), count(2, false)], ret(9));
            assert!(after.unwrap_err().contains("given away"), "{first:?}");
        }
        let number = Instr::Vdecl(6, IrType::UInt8, Expr::Unbox(2));
        let said = with(vec![number, given(vec![Arg::Var(6), x2])], ret(9)).unwrap_err();
        assert!(said.contains("x_6 is used as ◾"), "{said}");
        let block = Instr::Jdecl(
            1,
            vec![param(5, false)],
            FnBody {
                instrs: vec![],
                term: ret(5),
            },
        );
        for (wrong, end) in [
            (vec![], ret(1)),
            (vec![set(9, Expr::Pap(name("M.two"), vec![x1]))], ret(9)),
            (vec![set(9, Expr::Ctor(pair(), vec![x1, x2]))], ret(9)),
            (vec![given(vec![Arg::Erased, x1])], ret(9)),
            (vec![count(1, false)], ret(2)),
            (vec![Instr::Set(2, 0, x1)], ret(2)),
            (vec![block], Terminal::Jmp(1, vec![x1])),
        ] {
            let said = with(wrong.clone(), end).unwrap_err();
            assert!(
                said.contains("x_1 is used, and what it holds was erased"),
                "{wrong:?}: {said}"
            );
        }
    }

    /// spec 048 FR9: a variable is used only where it is bound, on each way there, and a jump is to a block that is
    /// known there: the generator would read what the variable had on another way, or stop with an error.
    #[test]
    fn a_variable_is_used_where_it_is_bound() {
        let ret = |x| Terminal::Ret(Arg::Var(x));
        let body = |instrs, term| FnBody { instrs, term };
        // block_1 := (let x_6 := unbox x_1; …); case x_5 of 0 => …, 1 => …
        let with = |last: Vec<Instr>, end: Terminal| {
            let none = |cidx| CtorInfo {
                cidx,
                size: 0,
                ..pair()
            };
            let number = |x| Instr::Vdecl(x, IrType::UInt8, Expr::Unbox(1));
            let boxed = |x| Instr::Vdecl(8, IrType::TObject, Expr::Box(IrType::UInt8, x));
            let block = Instr::Jdecl(1, vec![], body(vec![number(6), boxed(6)], ret(1)));
            let case = Terminal::Case {
                tid: Name::from_dotted("Bool").into(),
                x: 5,
                x_ty: IrType::UInt8,
                alts: vec![
                    Alt::Ctor(none(0), body(vec![number(7)], Terminal::Jmp(1, vec![]))),
                    Alt::Ctor(none(1), body(last, end)),
                ],
            };
            check(vec![Instr::Del(3), number(5), block], case)
        };
        let boxed = |x| Instr::Vdecl(9, IrType::TObject, Expr::Box(IrType::UInt8, x));
        assert_eq!(with(vec![boxed(5)], ret(1)), Ok(()));
        for x in [6, 7, 9] {
            let said = with(vec![boxed(x)], ret(1)).unwrap_err();
            assert!(said.contains("used where it is not bound"), "{said}");
        }
        assert_eq!(with(vec![], Terminal::Jmp(1, vec![])), Ok(()));
        let inner = Instr::Jdecl(2, vec![], body(vec![], ret(1)));
        let outer = Instr::Jdecl(4, vec![], body(vec![inner], Terminal::Jmp(2, vec![])));
        assert_eq!(with(vec![outer.clone()], Terminal::Jmp(4, vec![])), Ok(()));
        let said = with(vec![outer], Terminal::Jmp(2, vec![])).unwrap_err();
        assert!(said.contains("not known there"), "{said}");
    }

    /// spec 048 FR9: what a pass makes of a function has its name, takes what it takes and gives what it gives, since
    /// what calls the function goes by that.
    #[test]
    fn a_changed_function_is_called_as_it_was() {
        let f = |name: &str, params: Vec<Param>, ty: IrType| {
            Arc::new(Decl::Fdecl {
                name: Name::from_dotted(name),
                params,
                ty,
                body: FnBody {
                    instrs: vec![],
                    term: Terminal::Unreachable,
                },
                info: DeclInfo::default(),
            })
        };
        let one = || vec![param(1, false)];
        let was = Judged::test(f("M.f", one(), IrType::Object));
        let change = |new| was.changed(new, InFrame::default(), &|_| None).map(drop);
        assert_eq!(change(f("M.f", one(), IrType::Object)), Ok(()));
        let number = Param {
            ty: IrType::UInt8,
            ..param(1, false)
        };
        for new in [
            f("M.g", one(), IrType::Object),
            f("M.f", vec![], IrType::Object),
            f("M.f", vec![param(1, true)], IrType::Object),
            f("M.f", vec![number], IrType::Object),
            f("M.f", one(), IrType::TObject),
        ] {
            assert_eq!(change(new), Err("another signature".into()));
        }
    }
}
