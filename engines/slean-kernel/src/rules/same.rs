//! Whether two values are the same, part by part: for a recursor of `K`'s kind, whose type's index has to be the one that the constructor's type has
//! ([`Machine::unfold_k`]).
//!
//! The two are of one type, if all that the question rests on is well typed. Then two objects of one constructor have the same parameters, and are one term if their fields are. Each two
//! fields are of one type again if those before them are the same, and two proofs of one type are one. Nothing else is known to be the same: two functions, or two types, only where
//! they're one word; and of a [`HOLE`] nobody knows.
//!
//! A text's literal has the value of the constructor that it comes to. But two literals are never equal to Lean's kernel, whatever they come to (`quick_is_def_eq`). And one beside such a
//! constructor is equal by its fields alone (`try_eta_struct`), if the constructor is its type's only one: a `String` of one's own can have several.
//!
//! What has to be computed for that is computed on the way. (A derived `DecidableEq` compares the rest of two lists at each of their elements: so what was found the same is kept.)

use super::run::Waits;
use super::*;
use slean_term::Shape;
use slean_term::decl::ConstructorVal;

/// The steps that looking at a binder of a declared type counts for.
const A_BINDER: u64 = 8;

type Pair = [Word; 2];

/// It's empty after each copy of the heap: whoever is at a comparison then begins it again.
#[derive(Default)]
pub(super) struct Pairs {
    /// The comparisons that are under way, the innermost last: how many wait where it's made, and where in `left` it begins. (Whatever it needs is computed with
    /// more that wait. So whoever comes to an instruction with as many as the last one here is back at that one.)
    under_way: Vec<(usize, usize)>,
    left: Vec<Left>,
    /// Those that were found the same, by the words of their objects.
    found: FxHashSet<Pair>,
    /// Tests: what the last instruction asked for that wasn't there.
    #[cfg(test)]
    pub(super) asked: Vec<Word>,
}

#[derive(Clone, Copy)]
enum Left {
    /// These two are to be compared.
    Compare(Pair),
    /// Now all that these two are made of is the same.
    Found(Pair),
}

impl Pairs {
    /// The words that they take.
    pub(super) fn words(&self) -> usize {
        3 * self.left.len() + 4 * self.found.len() + 2 * self.under_way.len()
    }
}

impl Machine {
    /// Goes on with the comparison of these two at this instruction: whether they're the same. `None`: something has to be computed first, and it's the
    /// instruction's turn again; or it can't be.
    pub(super) fn same<'a, W: World<'a>>(&mut self, w: &mut W, x: Var, y: Var) -> Option<bool> {
        let here = self.waits.len();
        let from = match self.pairs.under_way.last() {
            Some(&(at, from)) if at == here => from,
            _ => {
                let from = self.pairs.left.len();
                self.pairs.under_way.push((here, from));
                let two = [self.get(x), self.get(y)];
                self.pairs.left.push(Left::Compare(two));
                from
            }
        };
        while self.pairs.left.len() > from {
            self.steps += 1;
            let mut two = match self.pairs.left[self.pairs.left.len() - 1] {
                Left::Compare(two) => two,
                Left::Found(two) => {
                    self.pairs.left.pop();
                    self.pairs.found.insert(two);
                    continue;
                }
            };
            for x in &mut two {
                *x = match self.value_of(*x) {
                    Some(x) => x,
                    None => {
                        #[cfg(test)]
                        self.pairs.asked.push(*x);
                        let again = Waits::Again(self.pc as u32 - 1, self.base as u32);
                        self.waits.push(again);
                        let is = self.force(w, *x)?;
                        self.waits.pop();
                        is
                    }
                };
            }
            self.pairs.left.pop();
            let [a, b] = two;
            if a == b && a != HOLE {
                continue;
            }
            if is_small(a) || is_small(b) {
                return Some(false);
            }
            let ((kind, c, at, n), (other, d, to, m)) = (self.object(a), self.object(b));
            self.steps += (n / WORDS) as u64;
            match (kind, other) {
                (Kind::Number, Kind::Number) if self.heap[at..at + n] == self.heap[to..to + m] => {}
                (Kind::Con, Kind::Con) if n == m => {
                    let (con, d) = (self.cons[c as usize], self.cons[d as usize]);
                    let texts = usize::from(con.of_a_text) + usize::from(d.of_a_text);
                    if con.name != d.name || texts == 2 {
                        return Some(false);
                    }
                    let name = con.name;
                    if self.pairs.found.contains(&two) {
                        continue;
                    }
                    let Some(ConstantInfo::Ctor(ci)) = self.info(w, name) else {
                        return Some(false);
                    };
                    if texts == 1 && !self.is_the_only_one(w, ci) {
                        return Some(false);
                    }
                    let (proofs, params) = (self.proofs_in(w, ci.cval.ty), ci.num_params as usize);
                    self.pairs.left.push(Left::Found(two));
                    for i in (0..n)
                        .rev()
                        .filter(|i| proofs.get(params + i) != Some(&true))
                    {
                        let two = [self.heap[at + i], self.heap[to + i]];
                        self.pairs.left.push(Left::Compare(two));
                    }
                }
                _ => return Some(false),
            }
        }
        self.pairs.under_way.pop();
        Some(true)
    }

    /// Whether the constructor `c` is its type's only one, and that type has no indices and isn't recursive (`is_structure_like`).
    fn is_the_only_one<'a, W: World<'a>>(&self, w: &mut W, c: &ConstructorVal) -> bool {
        match self.info(w, c.induct) {
            Some(ConstantInfo::Induct(t)) => t.ctors.len() == 1 && t.num_indices == 0 && !t.is_rec,
            _ => false,
        }
    }

    /// Which of the arguments that the closed type `t` takes are proofs, whatever they are: those whose own type is a proposition by its head's declared type, a
    /// constant's or that of an argument before it (`p x`, where `p` is of the type `α → Prop`).
    pub(super) fn proofs_in<'a, W: World<'a>>(&mut self, w: &mut W, t: ExprId) -> Rc<[bool]> {
        if let Some(its) = self.proofs_in.get(&t) {
            return its.clone();
        }
        let mut e = t;
        let (mut before, mut its): (Vec<ExprId>, Vec<bool>) = (Vec::new(), Vec::new());
        loop {
            e = self.without_metadata(w, e);
            let Shape::Pi(t, b) = w.st().expr(e).shape() else {
                break;
            };
            its.push(self.is_a_proposition(w, t, &mut before));
            before.push(t);
            e = b;
        }
        self.steps += A_BINDER * before.len() as u64;
        let its: Rc<[bool]> = its.into();
        self.proofs_in.insert(t, its.clone());
        its
    }

    /// Whether the type `t`, behind binders of the types `before`, is a proposition by its head's declared type.
    fn is_a_proposition<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        mut t: ExprId,
        before: &mut Vec<ExprId>,
    ) -> bool {
        let n = before.len();
        loop {
            t = self.without_metadata(w, t);
            let Shape::Pi(of, b) = w.st().expr(t).shape() else {
                break;
            };
            before.push(of);
            t = b;
        }
        let (head, args) = w.st().app_head_and_num_args(t);
        self.steps += A_BINDER * (before.len() - n) as u64 + (args / WORDS) as u64;
        let of = match w.st().expr(head).shape() {
            Shape::Const(c, ls) => match self.info(w, c).map(|i| i.cval()) {
                Some(cv) => self.at_levels(w, cv.ty, &cv.level_params, ls),
                None => None,
            },
            Shape::BVar(i) => before.iter().rev().nth(i as usize).copied(),
            _ => None,
        };
        before.truncate(n);
        of.is_some_and(|of| self.gives_a_proposition(w, of, args))
    }

    /// Whether whatever is of the type `t` is a proposition once it has so many arguments.
    fn gives_a_proposition<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        mut t: ExprId,
        args: usize,
    ) -> bool {
        self.steps += A_BINDER * args as u64;
        for _ in 0..args {
            match self.under(w, t) {
                Some(b) => t = b,
                None => return false,
            }
        }
        matches!(w.st().expr(t).shape(), Shape::Sort(l) if l == LevelId::ZERO)
    }
}
