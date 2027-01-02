//! spec 046 FR18: closures that needn't be made. `let c := pap h xs`, which the function uses once on each way: it applies `c` to all that it lacks, releases it, or gives it to a function
//! that does only that in turn. Then `h` is called with `xs` and the arguments, `xs` are released, or a copy of that function is called, which takes `xs` in the place of the closure.
//! The copies are made of the functions as they were before this pass, so there are as many at most as there are closures and parameters to give them to.
//!
//! This proposes. What's compiled is what the check accepts (spec 048 FR25), which goes by the same [`stands_for`].

use std::sync::Arc;

use super::closure_spec::{CopyNames, MAX_COPIES, MAX_INSTRS, count};
use crate::code::{FxMap, FxSet};
use crate::jit::aot::named_as_closed_term;
use crate::name::Name;
use crate::opt::own::{Closure, Copied, is_a_closures, stands_for};
use crate::rename::Numbers;
use crate::types::*;

/// What the pass asks for.
pub struct Asked<'a> {
    /// The code of a function, of this unit or of another module that can be here, by the name that it has here.
    pub decl: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
    /// Whether the unit has the function.
    pub is_local: &'a dyn Fn(&Name) -> bool,
    /// How many bytes of the stack a function with these parameters is given.
    pub on_the_stack: &'a dyn Fn(&[Param]) -> usize,
}

/// A function without some of its closures.
pub struct Changed {
    pub new: Arc<Decl>,
    /// Which calls of the old code are ones of another module's function that's copied, by the variables they're bound to, and what that function is called here: a call of the one is a
    /// call of the other (`Own.copies_ok`).
    here: FxMap<VarId, Name>,
}

impl Changed {
    /// The function as it was, `old`, calling those by their names here.
    pub fn before(&self, old: &Decl) -> Decl {
        fn named(b: &mut FnBody, here: &FxMap<VarId, Name>) {
            for i in &mut b.instrs {
                match i {
                    Instr::Vdecl(x, _, Expr::Fap(f, _)) => {
                        if let Some(g) = here.get(x) {
                            *f = g.clone();
                        }
                    }
                    Instr::Jdecl(_, _, b) => named(b, here),
                    _ => {}
                }
            }
            if let Terminal::Case { alts, .. } = &mut b.term {
                alts.iter_mut().for_each(|a| named(a.body_mut(), here));
            }
        }
        let mut old = old.clone();
        if let Decl::Fdecl { body, .. } = &mut old {
            named(body, &self.here);
        }
        old
    }
}

/// The functions that make fewer closures, and the copies that are called then.
#[derive(Default)]
pub struct Plan {
    pub changed: Vec<Changed>,
    pub copies: Vec<(Copied, Changed)>,
}

pub fn plan(funcs: &[Arc<Decl>], asked: &Asked<'_>, names: &mut CopyNames) -> Plan {
    let mut pass = Pass {
        asked,
        names,
        known: FxMap::default(),
        found: Vec::new(),
        here: FxMap::default(),
        left_out: 0,
    };
    let mut plan = Plan::default();
    for d in funcs {
        let Decl::Fdecl { body, .. } = &**d else {
            continue;
        };
        if !makes_any(body) {
            continue;
        }
        pass.left_out = 0;
        let now = pass.rewritten(body, None, &FxSet::default());
        if pass.left_out > 0 {
            let mut new = (**d).clone();
            if let Decl::Fdecl { body, .. } = &mut new {
                *body = now;
            }
            plan.changed.push(pass.changed(new));
        }
    }
    // (a copy may call more)
    let mut next = 0;
    while let Some(c) = pass.found.get(next).cloned() {
        next += 1;
        plan.copies.extend(pass.copy(&c).map(|d| (c, d)));
    }
    plan
}

/// A function that a closure is given to, as which argument, and whether that's the last thing the giver does.
type Given = (Name, usize, bool);

struct Pass<'a, 'n> {
    asked: &'a Asked<'a>,
    names: &'a mut CopyNames<'n>,
    /// The copies that were asked for: of which function, for which parameter, of which closure's function, and how many values that holds.
    known: FxMap<(Name, usize, Name, usize), Option<Name>>,
    found: Vec<Copied>,
    /// Of the function that's being rewritten: [`Changed::here`], and how many closures it doesn't make any more.
    here: FxMap<VarId, Name>,
    left_out: usize,
}

impl Pass<'_, '_> {
    fn changed(&mut self, new: Decl) -> Changed {
        Changed {
            new: Arc::new(new),
            here: std::mem::take(&mut self.here),
        }
    }

    /// The name that the function `g` has here.
    fn here(&self, g: &Name) -> Option<Name> {
        Some((self.asked.decl)(g)?.name().clone())
    }

    /// How many arguments a closure of `f` lacks that holds so many values, if calling `f` is what applying it does.
    fn lacks(&self, f: &Name, holds: usize) -> Option<usize> {
        let d = (self.asked.decl)(f)?;
        let lacks = d.params().len().checked_sub(holds)?;
        (lacks > 0 && is_a_closures(d.params(), d.result_type())).then_some(lacks)
    }

    /// The closure that `i` makes, if it needn't be. Behind it come `rest` and `end`.
    fn needless(&mut self, i: &Instr, rest: &[Instr], end: &Terminal) -> Option<Closure> {
        let Instr::Vdecl(x, t, Expr::Pap(f, ys)) = i else {
            return None;
        };
        let holds: Vec<VarId> = ys.iter().map(Arg::var).collect::<Option<_>>()?;
        if holds.is_empty() || !t.is_obj() {
            return None;
        }
        let mut given = Vec::new();
        let lacks = self.lacks(f, holds.len())?;
        if !used(rest, end, *x, lacks, &mut given)? {
            return None;
        }
        for (g, at, last) in given {
            let g = self.here(&g)?;
            if !self.has_copy(&g, at, f, holds.len())
                || last && !self.has_room(&g, at, f, holds.len())
            {
                return None;
            }
        }
        self.left_out += 1;
        Some(Closure {
            x: *x,
            f: f.clone(),
            holds,
        })
    }

    /// Whether there's a copy of `g` that takes what a closure of `f` holds for its parameter `at`, or can be one.
    fn has_copy(&mut self, g: &Name, at: usize, f: &Name, holds: usize) -> bool {
        let key = (g.clone(), at, f.clone(), holds);
        if let Some(known) = self.known.get(&key) {
            return known.is_some();
        }
        let all = self.copies_for((g.clone(), at), f, holds);
        let Some(all) = all else {
            self.known.insert(key, None);
            return false;
        };
        for c in all {
            let key = (c.of.clone(), c.at, c.f.clone(), c.holds);
            self.known.insert(key, Some(c.name.clone()));
            self.found.push(c);
        }
        true
    }

    /// Whether that copy is given no more of the stack than `g`: then a call of it is a jump wherever one of `g` is (spec 046 FR10). (Where applying a closure is a jump, and the runtime's
    /// own call of its function too, that function is given no more than `lean_apply_<n>`, which has room in this frame. So a call of it is one as well.)
    fn has_room(&self, g: &Name, at: usize, f: &Name, holds: usize) -> bool {
        let (Some(g), Some(f)) = ((self.asked.decl)(g), (self.asked.decl)(f)) else {
            return false;
        };
        let mut ps = g.params().to_vec();
        ps.splice(at..=at, f.params()[..holds].iter().map(held));
        (self.asked.on_the_stack)(&ps) <= (self.asked.on_the_stack)(g.params())
    }

    /// The copies for a closure of `f` with so many values that's given to `g`, and by that one to others, those that aren't there yet; if each of them can be copied.
    fn copies_for(&mut self, g: (Name, usize), f: &Name, holds: usize) -> Option<Vec<Copied>> {
        let lacks = self.lacks(f, holds)?;
        let (mut todo, mut all) = (vec![g], Vec::<Copied>::new());
        while let Some((g, at)) = todo.pop() {
            match self.known.get(&(g.clone(), at, f.clone(), holds)) {
                Some(Some(_)) => continue,
                Some(None) => return None,
                None => {}
            }
            if all.iter().any(|c| (&c.of, c.at) == (&g, at)) {
                continue;
            }
            let d = (self.asked.decl)(&g)?;
            d.binds_once().ok()?;
            let Decl::Fdecl { params, body, .. } = &*d else {
                return None;
            };
            let p = params.get(at)?;
            // (a boxed version may take its parameters as an array: with more of them it could begin to)
            let fine = all.len() < MAX_COPIES
                && count(body) <= MAX_INSTRS
                && !p.borrow
                && p.ty.is_obj()
                && g.last_str() != Some("_boxed")
                && self.can_be_here(&g, body);
            if !fine {
                return None;
            }
            let mut given = Vec::new();
            used(&body.instrs, &body.term, p.x, lacks, &mut given)?;
            for (to, k, last) in given {
                let to = self.here(&to)?;
                // (one that may call itself: deep down it would use up more of the stack)
                let is_back = to == g || all.iter().any(|c| c.of == to);
                if (last || is_back) && !self.has_room(&to, k, f, holds) {
                    return None;
                }
                todo.push((to, k));
            }
            let name = self.names.take_holding(&g, at, f, holds)?;
            let f = f.clone();
            all.push(Copied {
                of: g,
                at,
                f,
                holds,
                name,
            });
        }
        Some(all)
    }

    /// Whether code of `g` names only what this unit can link: nothing unknown, and no closed term of another module, which that one's object has alone.
    fn can_be_here(&self, g: &Name, body: &FnBody) -> bool {
        let is_local = (self.asked.is_local)(g);
        body.all_callees(&|c, _| {
            (self.asked.decl)(c).is_some() && (is_local || !named_as_closed_term(c))
        })
    }

    /// The copy's code.
    fn copy(&mut self, c: &Copied) -> Option<Changed> {
        let function = (self.asked.decl)(&c.f)?;
        let mut new = (self.asked.decl)(&c.of)?.named(&c.name);
        let Decl::Fdecl {
            params, body, info, ..
        } = &mut new
        else {
            return None;
        };
        let mut numbers = Numbers::after(params, body);
        let now = function.params()[..c.holds].iter().map(|p| Param {
            x: numbers.var(),
            ..held(p)
        });
        let now: Vec<Param> = now.collect();
        let q = Closure {
            x: params[c.at].x,
            f: c.f.clone(),
            holds: now.iter().map(|p| p.x).collect(),
        };
        *body = self.rewritten(body, Some(&q), &FxSet::default());
        params.splice(c.at..=c.at, now);
        *info = numbers.note(info);
        Some(self.changed(new))
    }

    /// `b` without the closures that needn't be made. `on`: one that waits where it begins; `at`: the join points that are entered while it does.
    fn rewritten(&mut self, b: &FnBody, on: Option<&Closure>, at: &FxSet<JoinPointId>) -> FnBody {
        let mut instrs = Vec::with_capacity(b.instrs.len());
        let (mut on, mut at) = (on.cloned(), at.clone());
        for (k, i) in b.instrs.iter().enumerate() {
            if let Some(q) = &on
                && let Some(now) = self.now(q, i)
            {
                if let Instr::Vdecl(y, _, Expr::Fap(g, _)) = i
                    && let Some(here) = self.here(g).filter(|here| here != g)
                {
                    self.here.insert(*y, here);
                }
                instrs.extend(now);
                on = None;
                continue;
            }
            if on.is_none()
                && let Some(q) = self.needless(i, &b.instrs[k + 1..], &b.term)
            {
                (on, at) = (Some(q), FxSet::default());
                continue;
            }
            instrs.push(match i {
                Instr::Jdecl(j, ps, jb) => {
                    let there = on.as_ref().filter(|q| waits(jb, q.x, &at));
                    if there.is_some() {
                        at.insert(*j);
                    }
                    Instr::Jdecl(*j, ps.clone(), self.rewritten(jb, there, &at))
                }
                i => i.clone(),
            });
        }
        let term = match &b.term {
            Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
                tid: tid.clone(),
                x: *x,
                x_ty: x_ty.clone(),
                alts: (alts.iter())
                    .map(|a| {
                        let b = self.rewritten(a.body(), on.as_ref(), &at);
                        match a {
                            Alt::Ctor(c, _) => Alt::Ctor(c.clone(), b),
                            Alt::Default(_) => Alt::Default(b),
                        }
                    })
                    .collect(),
            },
            t => t.clone(),
        };
        FnBody { instrs, term }
    }

    /// What stands for the use `i` of `q`, if it's one.
    fn now(&self, q: &Closure, i: &Instr) -> Option<Vec<Instr>> {
        let takes = self.lacks(&q.f, q.holds.len())? + q.holds.len();
        stands_for(q, i, Some(takes), &|g, at| {
            let key = (self.here(g)?, at, q.f.clone(), q.holds.len());
            self.known.get(&key).cloned().flatten()
        })
    }
}

/// The parameter of a copy for what the closure has for the parameter `p` of its function: an object, or a tagged scalar.
fn held(p: &Param) -> Param {
    let ty = match p.ty {
        IrType::Object => IrType::Object,
        _ => IrType::TObject,
    };
    Param { ty, ..p.clone() }
}

/// Whether the code makes a closure that holds something.
fn makes_any(b: &FnBody) -> bool {
    let is = |i: &Instr| matches!(i, Instr::Vdecl(_, _, Expr::Pap(_, ys)) if !ys.is_empty());
    b.instrs.iter().any(is) || b.inner().any(makes_any)
}

/// Whether the code uses the closure `x`; `None` if it does something with it that [`stands_for`] has nothing for. `given`: what it's given to. (There's one reference to it: nothing comes
/// behind the first use on a way, and the check refuses what does.)
fn used(
    is: &[Instr],
    end: &Terminal,
    x: VarId,
    lacks: usize,
    given: &mut Vec<Given>,
) -> Option<bool> {
    let mut is_used = false;
    for (k, i) in is.iter().enumerate() {
        if let Instr::Jdecl(_, _, b) = i {
            is_used |= used(&b.instrs, &b.term, x, lacks, given)?;
            continue;
        }
        let mut times = 0;
        i.uses(&mut |y| times += usize::from(y == x));
        if times == 0 {
            continue;
        }
        let fine = match i {
            Instr::Dec { n, .. } => *n == 1,
            Instr::Vdecl(_, _, Expr::Ap(f, ys)) => *f == x && ys.len() == lacks,
            Instr::Vdecl(y, _, Expr::Fap(g, ys)) => {
                let at = ys.iter().position(|y| *y == Arg::Var(x))?;
                let last = k + 1 == is.len() && *end == Terminal::Ret(Arg::Var(*y));
                given.push((g.clone(), at, last));
                true
            }
            _ => false,
        };
        return (fine && times == 1).then_some(true);
    }
    let mut is_named = false;
    end.uses(&mut |y| is_named |= y == x);
    if let Terminal::Case { alts, .. } = end {
        for a in alts {
            is_used |= used(&a.body().instrs, &a.body().term, x, lacks, given)?;
        }
    }
    (!is_named).then_some(is_used)
}

/// Whether `x` is used in `b`, or at a join point of `at` that it jumps to.
fn waits(b: &FnBody, x: VarId, at: &FxSet<JoinPointId>) -> bool {
    let mut is = false;
    b.instrs.iter().for_each(|i| i.uses(&mut |y| is |= y == x));
    is || matches!(&b.term, Terminal::Jmp(j, _) if at.contains(j))
        || b.inner().any(|b| waits(b, x, at))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(f: &str) -> Name {
        Name::from_dotted(f)
    }

    fn params(k: u32) -> Vec<Param> {
        let (borrow, ty) = (false, IrType::Object);
        let param = |x| Param {
            x,
            borrow,
            ty: ty.clone(),
        };
        (1..=k).map(param).collect()
    }

    fn function(f: &str, k: u32, instrs: Vec<Instr>, x: VarId) -> Arc<Decl> {
        let term = Terminal::Ret(Arg::Var(x));
        Arc::new(Decl::Fdecl {
            name: n(f),
            params: params(k),
            ty: IrType::Object,
            body: FnBody { instrs, term },
            info: DeclInfo::default(),
        })
    }

    fn bind(x: VarId, e: Expr) -> Instr {
        Instr::Vdecl(x, IrType::Object, e)
    }

    fn args(ys: &[VarId]) -> Vec<Arg> {
        ys.iter().map(|y| Arg::Var(*y)).collect()
    }

    fn call(x: VarId, f: &str, ys: &[VarId]) -> Instr {
        bind(x, Expr::Fap(n(f), args(ys)))
    }

    /// `f x y z := g (h x y) z`, and how `g (c, z)` begins; where each function of `k` parameters takes `k - 6` words of the stack.
    fn planned(g: Vec<Instr>, others: &[Arc<Decl>]) -> Plan {
        let closure = bind(4, Expr::Pap(n("h"), args(&[1, 2])));
        let f = function("f", 3, vec![closure, call(5, "g", &[4, 3])], 5);
        let h = function("h", 3, vec![call(4, "other", &[1, 2])], 4);
        let other = function("other", 2, vec![], 1);
        let end = match g.last() {
            Some(Instr::Vdecl(x, ..)) => *x,
            _ => 2,
        };
        let g = function("g", 2, g, end);
        let all = [&[f.clone(), h, other, g], others].concat();
        let asked = Asked {
            decl: &|f| all.iter().find(|d| d.name() == f).cloned(),
            is_local: &|_| true,
            on_the_stack: &|ps| 8 * ps.len().saturating_sub(6),
        };
        plan(&[f], &asked, &mut CopyNames::new(&|_| false))
    }

    fn names(plan: &Plan) -> Vec<String> {
        let copies = plan.copies.iter().map(|(c, _)| c.name.to_string());
        copies.collect()
    }

    /// spec 046 FR18: a closure that a function uses once isn't made where whoever gets it uses it once, too: a copy of that one takes what the closure holds, and hands it on to copies. Who
    /// counts it once more, keeps it, or uses it in another way gets it as it is.
    #[test]
    fn a_closure_that_is_used_once_is_not_made() {
        let apply = |x, c, y| bind(x, Expr::Ap(c, args(&[y])));
        let once = planned(vec![apply(3, 1, 2)], &[]);
        assert_eq!(names(&once), ["g._slean_spec_0_2.h"]);
        let [changed] = &once.changed[..] else {
            panic!("{} functions", once.changed.len())
        };
        let Decl::Fdecl { body, .. } = &*changed.new else {
            unreachable!()
        };
        assert_eq!(body.instrs, [call(5, "g._slean_spec_0_2.h", &[1, 2, 3])]);
        let (copy, made) = &once.copies[0];
        assert_eq!((copy.at, copy.holds), (0, 2));
        let Decl::Fdecl { params, body, .. } = &*made.new else {
            unreachable!()
        };
        let now: Vec<VarId> = params.iter().map(|p| p.x).collect();
        assert_eq!(now, [4, 5, 2]);
        assert_eq!(body.instrs, [call(3, "h", &[4, 5, 2])]);
        // it's handed on, and to one that hands it back: each is copied once
        let on = || call(3, "k", &[2, 1]);
        let k = function("k", 2, vec![call(3, "g", &[2, 1])], 3);
        let both = planned(vec![on()], &[k]);
        let both = names(&both);
        assert_eq!(both.len(), 2, "{both:?}");
        assert!(
            both.contains(&"k._slean_spec_1_2.h".to_string()),
            "{both:?}"
        );
        // it's counted, kept, given twice, captured, applied to too many, and returned
        let count = Instr::Inc {
            x: 1,
            n: 1,
            check: true,
            persistent: false,
        };
        let too_many = bind(3, Expr::Ap(1, args(&[2, 2])));
        for g in [
            vec![count, apply(3, 1, 2), apply(4, 1, 3)],
            vec![call(3, "unknown", &[1, 2])],
            vec![call(3, "other", &[1, 1])],
            vec![bind(3, Expr::Pap(n("h"), args(&[1, 2])))],
            vec![too_many],
            vec![Instr::Vdecl(3, IrType::UInt8, Expr::IsShared(1))],
        ] {
            let plan = planned(g.clone(), &[]);
            assert!(plan.changed.is_empty() && plan.copies.is_empty(), "{g:?}");
        }
    }

    /// spec 046 FR10, FR18: a call of a copy has more arguments than one of the function. Where that's a function's last instruction it has to stay a jump, and one that comes back to itself
    /// would take more of the stack at each level: there's no copy then that's given more of it.
    #[test]
    fn a_copy_that_would_need_more_of_the_stack_is_not_made() {
        let apply = |x, c, y| bind(x, Expr::Ap(c, args(&[y])));
        let wide = |by: VarId| {
            let ys = [1, by, by, by, by, by];
            let code = vec![apply(8, 1, 2)];
            (ys, function("wide", 6, code, 8))
        };
        let (ys, d) = wide(2);
        // (at the end: 7 arguments for 6)
        assert!(
            names(&planned(
                vec![call(3, "wide", &ys)],
                std::slice::from_ref(&d)
            ))
            .is_empty()
        );
        let then = |x| {
            bind(
                x,
                Expr::Ctor(
                    crate::types::CtorInfo {
                        name: n("T.mk"),
                        cidx: 0,
                        size: 1,
                        usize: 0,
                        ssize: 0,
                    },
                    args(&[3]),
                ),
            )
        };
        let behind = planned(vec![call(3, "wide", &ys), then(4)], &[d]);
        assert_eq!(names(&behind).len(), 2);
        // one that calls itself, not at its end
        let again = vec![call(8, "deep", &ys), then(9)];
        let deep = function("deep", 6, again, 9);
        assert!(names(&planned(vec![call(3, "deep", &ys), then(4)], &[deep])).is_empty());
    }
}
