//! A recursor of `K`'s kind: the kernel takes the proof that it gets for the type's first constructor, whatever the proof is, where the proof's type
//! is the one that this constructor has.
//!
//! **Whatever an import says** ([`Machine::rule_of_k`]): it's decided here, while the code is made, and only where nothing has to be compared. Part by part the two types are one and the
//! same term, which the kernel finds equal before it takes a step or infers a type (`quick_is_def_eq`); or two proofs, where the first one's type, once
//! its definition is put in, is the second one's type word for word (`is_def_eq_proof_irrel`, `lazy_delta_reduction`). Of any two others the kernel
//! infers types and compares in an order of its own, and ends with an error or a "no" where a declaration says something else than its value is. All that
//! stays the kernel's. Two texts by one literal have the same terms for parts ([`Ins::Twin`]); with that this is all that `String.decEq` needs.
//!
//! **Where everything is well typed** ([`Machine::rule_by_values`]) the proof is of the type that the recursor takes there. So nobody asks for it, and of that type each part has to have the
//! value that the constructor's own type has there: the program compares the two as it runs ([`Ins::Same`]). That's what a proof that somebody computed something for needs
//! (`h ▸ x`, `Nat.decEq`'s and a derived `DecidableEq`'s equations).

use crate::level::LevelOps;

use super::make::{At, Env, Frame, Idle, OUTER, Slot, Slots, Under, Val};
use super::*;
use slean_term::Shape;
use slean_term::decl::{RecursorVal, ReducibilityHints};

/// A term and what its variables stand for.
type Term = (ExprId, Env);

/// A constant by its name, with its levels and its arguments.
type Named = (NameId, LevelsId, Slots);

impl Machine {
    /// The rule of the recursor `r`, which is of `K`'s kind, where its proof is taken for the type's first constructor. Where it isn't the kernel has
    /// to answer: it goes on by the proof itself then.
    pub(super) fn unfold_k<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        r: &RecursorVal,
        ls: LevelsId,
        ctx: &mut Vec<Frame>,
        c: &mut Under,
    ) -> Option<At> {
        let args = self.args_of(ctx);
        let proof = *args.get(r.major_idx())?;
        let before = c.counters();
        let (slots, known, taken) = c.known_now();
        let mut rhs = self.rule_of_k(w, r, ls, proof, c);
        if rhs.is_none() {
            self.steps += (slots.len() / WORDS) as u64;
            c.set_counters(before);
            c.back(&slots, known, taken);
            rhs = self.rule_by_values(w, r, ls, &args, c);
        }
        let Some(rhs) = rhs.filter(|_| !c.left) else {
            // (what was looked at and written for that goes into no function)
            c.set_counters(before);
            Self::leave(c);
            return None;
        };
        ctx.truncate(ctx.len() - r.major_idx() - 1);
        Self::with_args(ctx, &args[..r.first_index_idx()], &[]);
        Some(At::Term(rhs, OUTER))
    }

    /// That rule's side.
    fn rule_of_k<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        r: &RecursorVal,
        ls: LevelsId,
        proof: Slot,
        c: &mut Under,
    ) -> Option<ExprId> {
        let of = self.type_of(w, proof, c)?;
        let of = self.comes_to_a_type(w, of, false, c)?;
        self.steps += ((r.major_idx() + r.rules.len()) / WORDS) as u64;
        if Self::type_of_the_major(w, r) != Some(of.0) {
            return None;
        }
        let Some(ConstantInfo::Induct(iv)) = self.info(w, of.0) else {
            return None;
        };
        // (a definition of that name would be unfolded)
        let first = *iv.ctors.first()?;
        if !matches!(self.info(w, first)?, ConstantInfo::Ctor(_)) {
            return None;
        }
        let ru = r.rules.iter().find(|ru| ru.ctor == first);
        let ru = ru.filter(|ru| ru.nfields == 0)?;
        let rhs = self.at_levels(w, ru.rhs, &r.cval.level_params, ls)?;
        // the constructor with the parameters of the proof's type, and its type as it stands
        let params = of.2.get(..r.num_params as usize)?;
        let its_own = self.declared(w, first, of.1, params, c)?;
        self.is_that(w, its_own, &of, c)?;
        Some(rhs)
    }

    /// That rule's side where nobody asks the proof for its type. The recursor's own declared type says which one it takes there, with its other arguments in
    /// it; and if everything is well typed that's the proof's. Each part of it has to have the value that the constructor's own type has there, which is found as
    /// the program runs ([`Ins::Same`]).
    fn rule_by_values<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        r: &RecursorVal,
        ls: LevelsId,
        args: &Slots,
        c: &mut Under,
    ) -> Option<ExprId> {
        #[cfg(test)]
        if !self.own.by_types {
            return None;
        }
        self.steps += ((r.major_idx() + r.rules.len()) / WORDS) as u64;
        let (takes, env) = self.declared(w, r.cval.name, ls, &args[..r.major_idx()], c)?;
        let takes = self.without_metadata(w, takes);
        let Shape::Pi(t, _) = w.st().expr(takes).shape() else {
            return None;
        };
        let of = self.named(w, (t, env), false, c)?;
        if Self::type_of_the_major(w, r) != Some(of.0) {
            return None;
        }
        let Some(ConstantInfo::Induct(iv)) = self.info(w, of.0) else {
            return None;
        };
        let first = *iv.ctors.first()?;
        if !matches!(self.info(w, first)?, ConstantInfo::Ctor(_)) {
            return None;
        }
        let ru = r.rules.iter().find(|ru| ru.ctor == first);
        let ru = ru.filter(|ru| ru.nfields == 0)?;
        let rhs = self.at_levels(w, ru.rhs, &r.cval.level_params, ls)?;
        let params = of.2.get(..r.num_params as usize)?;
        let its_type = self.at_levels(w, iv.cval.ty, &iv.cval.level_params, of.1)?;
        let proofs = self.proofs_in(w, its_type);
        let its_own = self.declared(w, first, of.1, params, c)?;
        let (n, us, its) = self.named(w, its_own, false, c)?;
        if (n, us, its.len()) != (of.0, of.1, of.2.len()) {
            return None;
        }
        for (k, (a, b)) in of.2.iter().zip(&its).enumerate() {
            let (x, y) = (c.term(*a), c.term(*b));
            if self.is_one(w, x, y, c).is_some() || proofs.get(k) == Some(&true) {
                continue;
            }
            let (x, y) = (self.var(w, *a, c), self.var(w, *b, c));
            if c.left {
                return None;
            }
            self.code.push(Ins::Same(x, y));
        }
        self.by_types = true;
        Some(rhs)
    }

    /// The type whose recursor `r` is, by the declared type of its major premise.
    fn type_of_the_major<'a, W: World<'a>>(w: &W, r: &RecursorVal) -> Option<NameId> {
        let st = w.st();
        let mut e = r.cval.ty;
        for _ in 0..r.major_idx() {
            let Shape::Pi(_, b) = st.expr(e).shape() else {
                return None;
            };
            e = b;
        }
        let Shape::Pi(t, _) = st.expr(e).shape() else {
            return None;
        };
        match st.expr(st.app_head(t)).shape() {
            Shape::Const(c, _) => Some(c),
            _ => None,
        }
    }

    /// The type that the kernel infers for the proof `s`, by the declaration of the constant that it is, with its arguments.
    fn type_of<'a, W: World<'a>>(&mut self, w: &mut W, s: Slot, c: &mut Under) -> Option<Term> {
        let (e, env) = Self::stands_for(w, c.term(s), c)?.ok()?;
        let (n, ls, args) = self.named(w, (e, env), true, c)?;
        self.declared(w, n, ls, &args, c)
    }

    /// Whether a constant's name stands there, and of one that's there. Lean's kernel gets that constant first for whatever major premise, and in a wrong import
    /// there can be none.
    pub(super) fn has_its_type<'a, W: World<'a>>(&mut self, w: &mut W, r: &RecursorVal) -> bool {
        self.steps += (r.major_idx() / WORDS) as u64;
        Self::type_of_the_major(w, r).is_some_and(|c| self.info(w, c).is_some())
    }

    /// The constant that the term is as it stands, with its levels and its arguments. `metadata`: whether some may be between them.
    fn named<'a, W: World<'a>>(
        &mut self,
        w: &W,
        (mut e, env): Term,
        metadata: bool,
        c: &mut Under,
    ) -> Option<Named> {
        let mut args = Slots::new();
        loop {
            self.part(c)?;
            match w.st().expr(e).shape() {
                Shape::MData(_, b) if metadata => e = b,
                Shape::App(f, a) => {
                    args.push(Self::slot_of(w, a, env, c));
                    e = f;
                }
                Shape::Const(n, ls) => {
                    args.reverse();
                    return Some((n, ls, args));
                }
                _ => return None,
            }
        }
    }

    /// The sort that the constant with these arguments is of, by its declaration.
    fn sort_of<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        (n, ls, args): &Named,
        c: &mut Under,
    ) -> Option<LevelId> {
        let (e, env) = self.declared(w, *n, *ls, args, c)?;
        let (e, _) = Self::stands_for(w, Val::Term(e, env), c)?.ok()?;
        match w.st().expr(e).shape() {
            Shape::Sort(l) => Some(l),
            _ => None,
        }
    }

    /// The declared type of `n` at the levels `ls`, where its first binders are these arguments; `None` if so many don't stand there.
    fn declared<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        n: NameId,
        ls: LevelsId,
        args: &[Slot],
        c: &mut Under,
    ) -> Option<Term> {
        let cv = self.info(w, n)?.cval();
        let mut e = self.at_levels(w, cv.ty, &cv.level_params, ls)?;
        let mut env = OUTER;
        for a in args {
            self.part(c)?;
            e = self.under(w, e)?;
            env = c.with(env, *a);
        }
        Some((e, env))
    }

    /// The type `(e, env)` by the kernel's steps up to its name. In a comparison it takes no field on the way: the kernel puts that off there, and
    /// begins anew with what comes out.
    fn comes_to_a_type<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        (e, env): Term,
        compared: bool,
        c: &mut Under,
    ) -> Option<Named> {
        let (mut at, mut ctx) = (At::Term(e, env), Vec::new());
        loop {
            let head = match at {
                At::Term(e, _) => match w.st().expr(e).shape() {
                    Shape::Const(n, ls) => Some((self.info(w, n)?, n, ls)),
                    _ => None,
                },
                At::Slot(_) => None,
            };
            if let Some((ConstantInfo::Induct(_), n, ls)) = head {
                let args = self.args_of(&ctx);
                return (args.len() == ctx.len()).then_some((n, ls, args));
            }
            if let Some(next) = self.step(w, at, &mut ctx, c) {
                at = next;
                if compared && matches!(ctx.last(), Some(Frame::Proj(..))) {
                    return None;
                }
                continue;
            }
            at = match (at, head) {
                // (the term of a variable, whoever else looks at it)
                (At::Slot(s), _) => match c.val(s) {
                    Val::Term(e, env) => At::Term(e, env),
                    _ => return None,
                },
                (_, Some((ConstantInfo::Rec(r), ..))) => {
                    if r.k {
                        return None;
                    }
                    let major = *self.args_of(&ctx).get(r.major_idx())?;
                    self.look_through(w, major, c);
                    self.unfold(w, at, &mut ctx, c)?
                }
                (_, Some((ConstantInfo::Defn(_), n, ls))) => {
                    // (it can be itself)
                    self.part(c)?;
                    self.unfold_definition(w, n, ls, 0, &ctx)?
                }
                _ => self.unfold(w, at, &mut ctx, c)?,
            };
        }
    }

    /// Where the term of `s` comes to a variable by steps, `s` has that one's value: something can be known of it here.
    fn look_through<'a, W: World<'a>>(&mut self, w: &mut W, s: Slot, c: &mut Under) {
        let Val::Term(e, env) = c.val(s) else {
            return;
        };
        let (mut at, mut ctx) = (At::Term(e, env), Vec::new());
        while let Some(next) = self.step(w, at, &mut ctx, c) {
            at = next;
        }
        if let At::Slot(t) = at
            && ctx.is_empty()
            && let is @ Val::Var(_) = c.val(t)
        {
            c.set(s, is);
        }
    }

    // ---- one and the same term ----

    /// What `is` stands for in the kernel's terms: a term that begins with no variable, or a variable of the function, which is one term all through.
    fn stands_for<'a, W: World<'a>>(w: &W, mut is: Val, c: &Under) -> Option<Result<Term, Var>> {
        loop {
            let (e, env) = match is {
                Val::Var(x) => return Some(Err(x)),
                Val::Term(e, env) | Val::Made(e, env, ..) => (e, env),
            };
            let Shape::BVar(i) = w.st().expr(e).shape() else {
                return Some(Ok((e, env)));
            };
            is = c.term(c.of_var(env, i)?);
        }
    }

    /// Whether the kernel finds the proof's type `of` equal to the constructor's own type `its_own`, as that stands.
    fn is_that<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        its_own: Term,
        of: &Named,
        c: &mut Under,
    ) -> Option<()> {
        let (n, ls, args) = self.named(w, its_own, false, c)?;
        if (n, ls, args.len()) != (of.0, of.1, of.2.len()) {
            return None;
        }
        let mut proofs = false;
        for (a, b) in of.2.iter().zip(&args) {
            let (a, b) = (c.term(*a), c.term(*b));
            if self.is_one(w, a, b, c).is_none() {
                self.are_proofs_of_one(w, a, b, c)?;
                proofs = true;
            }
        }
        // (two types that aren't one term: the kernel infers the first one's type before it looks at the parts)
        if proofs {
            self.sort_of(w, of, c)?;
        }
        Some(())
    }

    /// Whether these are two proofs, by their declarations, and the first one's type is the second one's or is unfolded to it.
    fn are_proofs_of_one<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        a: Val,
        b: Val,
        c: &mut Under,
    ) -> Option<()> {
        let says = self.says(w, a, c)?;
        let of = self.named(w, says, false, c)?;
        let sort = self.sort_of(w, &of, c)?;
        if !w.st().normalizes_to_zero(sort) {
            return None;
        }
        let other = self.says(w, b, c)?;
        let as_term = |(e, env): Term| Val::Term(e, env);
        if self.is_one(w, as_term(says), as_term(other), c).is_some() {
            return Some(());
        }
        // (after each unfolding the kernel asks for one term again, and it unfolds nothing that is a type by its name)
        let other = self.named(w, other, false, c)?;
        if !matches!(self.info(w, other.0)?, ConstantInfo::Induct(_)) {
            return None;
        }
        let ConstantInfo::Defn(_) = self.info(w, of.0)? else {
            return None;
        };
        let of = self.comes_to_a_type(w, says, true, c)?;
        if (of.0, of.1, of.2.len()) != (other.0, other.1, other.2.len()) {
            return None;
        }
        for (a, b) in of.2.iter().zip(&other.2) {
            let (a, b) = (c.term(*a), c.term(*b));
            self.is_one(w, a, b, c)?;
        }
        Some(())
    }

    /// The type that the declaration of `a` gives, a constant with arguments that no rule of the kernel's looks at: `whnf_core` leaves it as it is,
    /// and it isn't `true`, beside which the kernel computes the other one before it asks for a type.
    fn says<'a, W: World<'a>>(&mut self, w: &mut W, a: Val, c: &mut Under) -> Option<Term> {
        let a = Self::stands_for(w, a, c)?.ok()?;
        let (n, ls, args) = self.named(w, a, false, c)?;
        let steps = matches!(
            self.info(w, n)?,
            ConstantInfo::Rec(_) | ConstantInfo::Quot(_)
        );
        if steps || n == self.n.bool_true {
            return None;
        }
        self.declared(w, n, ls, &args, c)
    }

    /// Whether these two are one term, whatever stands for their variables: the same down to its metadata.
    fn is_one<'a, W: World<'a>>(&mut self, w: &W, a: Val, b: Val, c: &mut Under) -> Option<()> {
        let mut todo = vec![(a, b)];
        while let Some((a, b)) = todo.pop() {
            self.part(c)?;
            let (a, b) = match (Self::stands_for(w, a, c)?, Self::stands_for(w, b, c)?) {
                (Err(x), Err(y)) if x == y => continue,
                (Ok(a), Ok(b)) => (a, b),
                _ => return None,
            };
            if a.0 == b.0 && (a.1 == b.1 || w.st().expr(a.0).loose_bvar_range() == 0) {
                continue;
            }
            let mut both = |x: ExprId, y: ExprId| {
                todo.push((Val::Term(x, a.1), Val::Term(y, b.1)));
            };
            match (w.st().expr(a.0).shape(), w.st().expr(b.0).shape()) {
                (Shape::App(f, x), Shape::App(g, y)) => {
                    both(f, g);
                    both(x, y);
                }
                (Shape::MData(m, x), Shape::MData(n, y)) if m == n => both(x, y),
                (Shape::Proj(i, x), Shape::Proj(j, y))
                    if (i, w.st().proj_struct(a.0)) == (j, w.st().proj_struct(b.0)) =>
                {
                    both(x, y);
                }
                _ => return None,
            }
        }
        Some(())
    }

    // ---- what a proof is ----

    /// Whether `n` with so many arguments is a proposition, by its declared type.
    fn says_prop<'a, W: World<'a>>(&mut self, w: &mut W, n: NameId, args: usize) -> bool {
        let Some(mut e) = w.info(n).map(|i| i.cval().ty) else {
            return false;
        };
        for _ in 0..args {
            let Some(b) = self.under(w, e) else {
                return false;
            };
            e = b;
        }
        self.steps += (args / WORDS) as u64;
        matches!(w.st().expr(e).shape(), Shape::Sort(l) if l == LevelId::ZERO)
    }

    /// Whether the type `e`, with whatever it takes, is a proposition by its name.
    pub(super) fn is_proved<'a, W: World<'a>>(&mut self, w: &mut W, mut e: ExprId) -> bool {
        let mut binders = 0;
        while let Some(b) = self.under(w, e) {
            (binders, e) = (binders + 1, b);
        }
        let (head, args) = w.st().app_head_and_num_args(e);
        self.steps += ((binders + args) / WORDS) as u64;
        matches!(w.st().expr(head).shape(), Shape::Const(n, _) if self.says_prop(w, n, args))
    }

    /// Whether `e` is a proof, or a `fun` that takes one. Whoever gets it is unfolded, so that the proof is in sight where somebody asks for its type.
    fn has_a_proof<'a, W: World<'a>>(&mut self, w: &mut W, e: ExprId) -> bool {
        let e = self.without_metadata(w, e);
        self.steps += 1;
        match w.st().expr(e).shape() {
            Shape::Lam(t, _) => self.is_proved(w, t),
            _ => self.idle(w, e) == Some(Idle::Proof),
        }
    }

    /// Whether one of these is that.
    pub(super) fn one_has_a_proof<'a, W: World<'a>>(
        &mut self,
        w: &mut W,
        args: &[Slot],
        c: &Under,
    ) -> bool {
        args.iter()
            .any(|s| matches!(c.val(*s), Val::Term(e, _) if self.has_a_proof(w, e)))
    }

    /// Whether what's looked at is an application that needs a proof in sight: a recursor of `K`'s kind, or a definition that gets one.
    pub(super) fn needs_a_proof<'a, W: World<'a>>(&mut self, w: &mut W, at: At, c: &Under) -> bool {
        let At::Term(e, env) = at else {
            return false;
        };
        let mut args = Vec::new();
        let head = w.st().app_spine(e, &mut args);
        self.steps += (args.len() / WORDS) as u64;
        let Shape::Const(n, _) = w.st().expr(head).shape() else {
            return false;
        };
        match self.info(w, n) {
            Some(ConstantInfo::Rec(r)) => r.k,
            Some(ConstantInfo::Defn(d)) if d.hints != ReducibilityHints::Abbrev => {
                args.into_iter().any(|a| match w.st().expr(a).shape() {
                    Shape::BVar(i) => c
                        .of_var(env, i)
                        .is_some_and(|s| self.one_has_a_proof(w, &[s], c)),
                    _ => self.has_a_proof(w, a),
                })
            }
            _ => false,
        }
    }

    /// What the binder that begins `e` stands before.
    pub(super) fn under<'a, W: World<'a>>(&mut self, w: &W, e: ExprId) -> Option<ExprId> {
        let e = self.without_metadata(w, e);
        match w.st().expr(e).shape() {
            Shape::Pi(_, b) => Some(b),
            _ => None,
        }
    }
}
