//! What a constant says, in 32 bytes (spec 014 FR98): the same in every store, and another once any of it is changed.
//!
//! A store holds each term once, so a term is written down once too: its parts before it, each by its place in what is
//! written so far. A store numbers them in the order they came; here it is the order of the walk, which is the same
//! everywhere. What is written is hashed whole, with BLAKE3: whoever looks for another constant with the same
//! fingerprint finds none.

use slean_base::hash::table::FxHashMap;
use slean_base::hash::{Digest, digest};
use slean_term::decl::{
    AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionVal, InductiveVal, OpaqueVal,
    QuotVal, RecursorRule, RecursorVal, ReducibilityHints, TheoremVal,
};
use slean_term::{
    BinderInfo, ExprId, ExprView, FVarId, LevelId, LevelView, NameId, NameNumber, NameView,
    NatValue, Natural, Terms,
};
use std::hash::Hash;

/// What a constant says: all but its value, and its value, which a check asks for by itself.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fingerprint {
    /// Its name alone ([`Fingerprints::name_of`]).
    pub name: Digest,
    /// Its name, kind, universe parameters and type, and what else its kind has.
    pub statement: Digest,
    /// Its value; `None` where it has none, or it was left out ([`ExprId::NONE`]).
    pub value: Option<Digest>,
}

/// Takes fingerprints, one after the other.
#[derive(Default, Debug)]
pub struct Fingerprints {
    out: Vec<u8>,
    exprs: FxHashMap<ExprId, u32>,
    levels: FxHashMap<LevelId, u32>,
    names: FxHashMap<NameId, u32>,
    fvars: FxHashMap<FVarId, u32>,
    walk: Vec<(ExprId, bool)>,
    /// The constants that the terms written name, where that is asked for ([`Fingerprints::naming`]).
    named: Option<Vec<NameId>>,
}

/// Which field a projection names by the number that a store has for it, where that isn't the field itself (spec 014 FR78): its
/// digits, and whether it's below zero.
pub type Fields<'a> = &'a dyn Fn(u32) -> Option<(bool, Natural)>;

/// The most bytes and entries whose room is kept for the next one.
const ROOM: usize = 1 << 16;

impl Fingerprints {
    /// The fingerprint of `c`, whose terms are `t`'s.
    pub fn of(&mut self, t: &impl Terms, fields: Fields<'_>, c: &ConstantInfo) -> Fingerprint {
        let name = self.name_of(t, c.name());
        self.statement(t, fields, c);
        let statement = self.finish();
        let value = c.value().filter(|&v| v != ExprId::NONE);
        Fingerprint {
            name,
            statement,
            value: value.map(|v| self.value(t, fields, v)),
        }
    }

    /// The fingerprint of `c`, and the constants that its terms name, by themselves or as a projection's structure.
    pub fn naming(
        &mut self,
        t: &impl Terms,
        fields: Fields<'_>,
        c: &ConstantInfo,
    ) -> (Fingerprint, Vec<NameId>) {
        self.named = Some(Vec::new());
        let f = self.of(t, fields, c);
        (f, self.named.take().unwrap_or_default())
    }

    /// The fingerprint of the name `n` alone ([`Fingerprint::name`]).
    pub fn name_of(&mut self, t: &impl Terms, n: NameId) -> Digest {
        self.name(t, n);
        self.finish()
    }

    /// The fingerprint of the value `v` alone ([`Fingerprint::value`]).
    pub fn value(&mut self, t: &impl Terms, fields: Fields<'_>, v: ExprId) -> Digest {
        self.expr(t, fields, v);
        self.finish()
    }

    /// The digest of what is written, and nothing is written any more.
    fn finish(&mut self) -> Digest {
        let d = digest(&self.out);
        self.out.clear();
        self.exprs.clear();
        self.levels.clear();
        self.names.clear();
        self.fvars.clear();
        if self.out.capacity().max(self.exprs.capacity()) > ROOM {
            *self = Fingerprints {
                named: self.named.take(),
                ..Fingerprints::default()
            };
        }
        d
    }

    fn byte(&mut self, b: u8) {
        self.out.push(b);
    }

    fn number(&mut self, n: u32) {
        self.out.extend_from_slice(&n.to_le_bytes());
    }

    fn numbers(&mut self, ns: &[u32]) {
        ns.iter().for_each(|&n| self.number(n));
    }

    fn flags(&mut self, bs: &[bool]) {
        bs.iter().for_each(|&b| self.byte(u8::from(b)));
    }

    fn long(&mut self, n: u64) {
        self.out.extend_from_slice(&n.to_le_bytes());
    }

    fn count(&mut self, n: usize) {
        self.long(n as u64);
    }

    fn text(&mut self, s: &str) {
        self.count(s.len());
        self.out.extend_from_slice(s.as_bytes());
    }

    fn limbs(&mut self, limbs: &[u64]) {
        self.count(limbs.len());
        limbs.iter().for_each(|&l| self.long(l));
    }

    fn statement(&mut self, t: &impl Terms, fields: Fields<'_>, c: &ConstantInfo) {
        // (Every field by its name: one more has to be put here.)
        match c {
            ConstantInfo::Axiom(AxiomVal { cval, is_unsafe }) => {
                self.cval(t, fields, 0, cval);
                self.flags(&[*is_unsafe]);
            }
            ConstantInfo::Defn(DefinitionVal {
                cval,
                value: _,
                hints,
                safety,
                all,
            }) => {
                self.cval(t, fields, 1, cval);
                match hints {
                    ReducibilityHints::Opaque => self.byte(0),
                    ReducibilityHints::Abbrev => self.byte(1),
                    ReducibilityHints::Regular(h) => {
                        self.byte(2);
                        self.number(*h);
                    }
                }
                self.byte(*safety as u8);
                self.names(t, all);
            }
            ConstantInfo::Thm(TheoremVal {
                cval,
                value: _,
                all,
            }) => {
                self.cval(t, fields, 2, cval);
                self.names(t, all);
            }
            ConstantInfo::Opaque(OpaqueVal {
                cval,
                value: _,
                is_unsafe,
                all,
            }) => {
                self.cval(t, fields, 3, cval);
                self.flags(&[*is_unsafe]);
                self.names(t, all);
            }
            ConstantInfo::Quot(QuotVal { cval, kind }) => {
                self.cval(t, fields, 4, cval);
                self.byte(*kind as u8);
            }
            ConstantInfo::Induct(InductiveVal {
                cval,
                num_params,
                num_indices,
                all,
                ctors,
                num_nested,
                is_rec,
                is_unsafe,
                is_reflexive,
            }) => {
                self.cval(t, fields, 5, cval);
                self.numbers(&[*num_params, *num_indices, *num_nested]);
                self.names(t, all);
                self.names(t, ctors);
                self.flags(&[*is_rec, *is_unsafe, *is_reflexive]);
            }
            ConstantInfo::Ctor(ConstructorVal {
                cval,
                induct,
                cidx,
                num_params,
                num_fields,
                is_unsafe,
            }) => {
                self.cval(t, fields, 6, cval);
                self.name(t, *induct);
                self.numbers(&[*cidx, *num_params, *num_fields]);
                self.flags(&[*is_unsafe]);
            }
            ConstantInfo::Rec(RecursorVal {
                cval,
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
                is_unsafe,
            }) => {
                self.cval(t, fields, 7, cval);
                self.names(t, all);
                self.numbers(&[*num_params, *num_indices, *num_motives, *num_minors]);
                self.count(rules.len());
                for RecursorRule { ctor, nfields, rhs } in rules {
                    self.name(t, *ctor);
                    self.number(*nfields);
                    self.expr(t, fields, *rhs);
                }
                self.flags(&[*k, *is_unsafe]);
            }
        }
    }

    fn cval(&mut self, t: &impl Terms, fields: Fields<'_>, kind: u8, v: &ConstantVal) {
        let ConstantVal {
            name,
            level_params,
            ty,
        } = v;
        self.byte(kind);
        self.name(t, *name);
        self.names(t, level_params);
        self.expr(t, fields, *ty);
    }

    fn names(&mut self, t: &impl Terms, ns: &[NameId]) {
        self.count(ns.len());
        ns.iter().for_each(|&n| self.name(t, n));
    }

    /// Writes the name `n`: its place, or its parts where it is met first, the first one first.
    fn name(&mut self, t: &impl Terms, n: NameId) {
        let mut new = vec![];
        let mut at = n;
        let known = loop {
            if let Some(&k) = self.names.get(&at) {
                break k;
            }
            new.push(at);
            match t.name_view(at) {
                NameView::Anonymous => break u32::MAX,
                NameView::Str(p, _) | NameView::Num(p, _) => at = p,
            }
        };
        self.count(new.len());
        self.number(known);
        for n in new.into_iter().rev() {
            next(&mut self.names, n);
            match t.name_view(n) {
                NameView::Anonymous => self.byte(0),
                NameView::Str(_, s) => {
                    self.byte(1);
                    self.text(t.str(s));
                }
                NameView::Num(_, NameNumber::Small(k)) => {
                    self.byte(2);
                    self.long(k);
                }
                NameView::Num(_, k @ NameNumber::Big(_)) => {
                    self.byte(3);
                    self.limbs(&t.name_number_limbs(k));
                }
            }
        }
    }

    /// Writes the level `l`, its parts first: each is there once.
    fn level(&mut self, t: &impl Terms, l: LevelId) {
        let mut walk = vec![(l, false)];
        while let Some((l, done)) = walk.pop() {
            if self.levels.contains_key(&l) {
                continue;
            }
            let v = t.level_view(l);
            if !done {
                walk.push((l, true));
                match v {
                    LevelView::Succ(a) => walk.push((a, false)),
                    // (the first part is written first)
                    LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                        walk.extend([(b, false), (a, false)]);
                    }
                    LevelView::Zero | LevelView::Param(_) | LevelView::MVar(_) => {}
                }
                continue;
            }
            match v {
                LevelView::Zero => self.byte(20),
                LevelView::Succ(a) => {
                    self.byte(21);
                    self.number(self.levels[&a]);
                }
                LevelView::Max(a, b) => {
                    self.byte(22);
                    self.numbers(&[self.levels[&a], self.levels[&b]]);
                }
                LevelView::IMax(a, b) => {
                    self.byte(23);
                    self.numbers(&[self.levels[&a], self.levels[&b]]);
                }
                LevelView::Param(n) => {
                    self.byte(24);
                    self.name(t, n);
                }
                LevelView::MVar(n) => {
                    self.byte(25);
                    self.name(t, n);
                }
            }
            next(&mut self.levels, l);
        }
        self.byte(26);
        self.number(self.levels[&l]);
    }

    /// Writes the term `e`, its parts first: each is there once.
    fn expr(&mut self, t: &impl Terms, fields: Fields<'_>, e: ExprId) {
        let mut walk = std::mem::take(&mut self.walk);
        walk.push((e, false));
        while let Some((e, done)) = walk.pop() {
            if self.exprs.contains_key(&e) {
                continue;
            }
            let v = t.expr_view(e);
            if !done {
                let parts: [Option<ExprId>; 3] = match v {
                    ExprView::App(a, b) | ExprView::Lam(_, a, b, _) | ExprView::Pi(_, a, b, _) => {
                        [Some(a), Some(b), None]
                    }
                    ExprView::Let(_, a, b, c, _) => [Some(a), Some(b), Some(c)],
                    ExprView::MData(_, a) | ExprView::Proj(_, _, a) => [Some(a), None, None],
                    _ => [None; 3],
                };
                walk.push((e, true));
                // (the first part is written first)
                walk.extend(parts.into_iter().rev().flatten().map(|p| (p, false)));
                continue;
            }
            self.node(t, fields, v);
            next(&mut self.exprs, e);
        }
        self.walk = walk;
        self.byte(27);
        self.number(self.exprs[&e]);
    }

    /// Writes the node `v`, whose parts are written.
    fn node(&mut self, t: &impl Terms, fields: Fields<'_>, v: ExprView) {
        match v {
            ExprView::BVar(i) => {
                self.byte(1);
                self.number(i);
            }
            // (a constant's terms have neither; one that got in without a check may)
            ExprView::FVar(x) => {
                self.byte(2);
                let next = number_of(self.fvars.len());
                let k = *self.fvars.entry(x).or_insert(next);
                self.number(k);
            }
            ExprView::MVar(n) => {
                self.byte(3);
                self.name(t, n);
            }
            ExprView::Sort(l) => {
                self.byte(4);
                self.level(t, l);
            }
            ExprView::Const(n, ls) => {
                self.byte(5);
                self.constant(t, n);
                let ls = t.levels(ls);
                self.count(ls.len());
                ls.iter().for_each(|&l| self.level(t, l));
            }
            ExprView::App(f, a) => self.parts(6, &[f, a]),
            ExprView::Lam(n, ty, b, i) => self.binder(t, 7, n, i, &[ty, b]),
            ExprView::Pi(n, ty, b, i) => self.binder(t, 8, n, i, &[ty, b]),
            ExprView::Let(n, ty, v, b, nondep) => {
                self.parts(9, &[ty, v, b]);
                self.name(t, n);
                self.byte(u8::from(nondep));
            }
            ExprView::Nat(NatValue::Small(n)) => {
                self.byte(10);
                self.long(n);
            }
            ExprView::Nat(NatValue::Big(n)) => {
                self.byte(11);
                self.limbs(t.nat(n).limbs());
            }
            ExprView::Str(s) => {
                self.byte(12);
                self.text(t.str(s));
            }
            // (that it is there: the kernel doesn't read what it says, only that two of another content are two, which
            // every store tells in the same way, spec 014 FR84)
            ExprView::MData(_, e) => self.parts(13, &[e]),
            ExprView::Proj(s, i, e) => match fields(i) {
                None => {
                    self.parts(14, &[e]);
                    self.constant(t, s);
                    self.number(i);
                }
                Some((is_below_zero, n)) => {
                    self.parts(15, &[e]);
                    self.constant(t, s);
                    self.flags(&[is_below_zero]);
                    self.limbs(n.limbs());
                }
            },
        }
    }

    /// Writes the name `n` of a constant that a term has.
    fn constant(&mut self, t: &impl Terms, n: NameId) {
        self.name(t, n);
        self.named.iter_mut().for_each(|all| all.push(n));
    }

    fn parts(&mut self, tag: u8, parts: &[ExprId]) {
        self.byte(tag);
        parts.iter().for_each(|e| self.number(self.exprs[e]));
    }

    fn binder(&mut self, t: &impl Terms, tag: u8, n: NameId, i: BinderInfo, parts: &[ExprId]) {
        self.parts(tag, parts);
        self.name(t, n);
        self.byte(i as u8);
    }
}

/// `x` is what is written next.
fn next<X: Eq + Hash>(written: &mut FxHashMap<X, u32>, x: X) {
    let n = number_of(written.len());
    written.insert(x, n);
}

/// The place `n`: a store has fewer than 2^32 of a kind.
fn number_of(n: usize) -> u32 {
    u32::try_from(n).expect("a store numbers its terms with 32 bits")
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::decl::{DefinitionSafety, QuotKind};
    use slean_term::{KVMap, LevelsId, Local, Store, TermsMut};

    /// A constant of each kind, and more than one of the kinds with parts to change; `change` counts down to the part
    /// that is made another one. The parts are made in another order when `other_way` is set.
    fn constants(b: &mut impl TermsMut, change: &mut usize, other_way: bool) -> Vec<ConstantInfo> {
        let mut here = || {
            let hit = *change == 0;
            *change = change.wrapping_sub(1);
            hit
        };
        let mut pick = |a: &'static str, z: &'static str| if here() { z } else { a };
        let texts = [
            pick("Foo.bar", "Foo.baz"),
            pick("u", "v"),
            pick("letter", "Letter"),
            pick("x", "y"),
            pick("S", "T"),
            pick("Nat", "Int"),
        ];
        let mut ids: Vec<NameId> = Vec::new();
        let order: Vec<usize> = match other_way {
            false => (0..texts.len()).collect(),
            true => (0..texts.len()).rev().collect(),
        };
        for i in order {
            // (the string is no name; making one of it only moves the others)
            ids.push(b.mk_name_from_dotted(texts[i]));
        }
        if other_way {
            ids.reverse();
        }
        let (name, u, x, s, nat) = (ids[0], ids[1], ids[3], ids[4], ids[5]);
        let name = match here() {
            true => b.mk_name_num(name, 3),
            false => b.mk_name_num(name, 2),
        };
        let big = b.mk_name_num_of_limbs(name, if here() { &[1, 7] } else { &[1, 8] });
        let lu = b.mk_param(u);
        let zero = LevelId::ZERO;
        let one = b.mk_succ(zero);
        let l = match here() {
            true => b.intern_level(LevelView::Max(lu, one)),
            false => b.intern_level(LevelView::IMax(lu, one)),
        };
        let l = if here() { lu } else { l };
        let sort = b.mk_sort(l);
        let ls = if here() { [one, lu] } else { [lu, one] };
        let ls = b.intern_levels(&ls);
        let c = b.mk_const(nat, ls);
        let c0 = b.mk_const(s, LevelsId::EMPTY);
        let i = u32::from(here());
        let v = b.mk_bvar(i);
        let info = |h: bool| {
            if h {
                BinderInfo::Implicit
            } else {
                BinderInfo::Default
            }
        };
        let lam = b.mk_lam(x, sort, v, info(here()));
        let pi = b.mk_pi(x, c, sort, info(here()));
        let str = b.intern_str(texts[2]);
        let str = b.intern_expr(ExprView::Str(str));
        let small = b.mk_nat_lit(&Natural::from(if here() { 5u64 } else { 6 }));
        let large = Natural::from_limbs(vec![1, if here() { 5 } else { 6 }]);
        let large = b.mk_nat_lit(&large);
        let proj = b.intern_expr(ExprView::Proj(s, u32::from(here()), c0));
        let proj = b.intern_expr(ExprView::Proj(s, FIELDS + u32::from(here()), proj));
        let app = match here() {
            true => b.mk_app(str, small),
            false => b.mk_app(small, str),
        };
        let mdata = b.intern_mdata(KVMap::default());
        let marked = match here() {
            true => app,
            false => b.intern_expr(ExprView::MData(mdata, app)),
        };
        let have = here();
        let lets = b.intern_expr(ExprView::Let(x, pi, marked, proj, have));
        let ty = b.mk_app(lam, lets);
        let ty = b.mk_app(ty, large);
        let cval = ConstantVal {
            name,
            level_params: if here() { vec![] } else { vec![u] },
            ty,
        };
        let all = if here() {
            vec![name, big]
        } else {
            vec![big, name]
        };
        let mut n = |k: u32| k + u32::from(here());
        let counts = [n(3), n(3), n(3), n(3)];
        let height = n(4);
        let mut flag = || here();
        let flags = [flag(), flag(), flag()];
        let hints = match flag() {
            true => ReducibilityHints::Abbrev,
            false => ReducibilityHints::Regular(height),
        };
        let hints = if flag() {
            ReducibilityHints::Opaque
        } else {
            hints
        };
        let safety = match flag() {
            true => DefinitionSafety::Partial,
            false => DefinitionSafety::Safe,
        };
        let kind = if flag() {
            QuotKind::Lift
        } else {
            QuotKind::Ctor
        };
        let value = if flag() { lam } else { lets };
        let rule = |rhs| RecursorRule {
            ctor: big,
            nfields: counts[2],
            rhs,
        };
        let rules = match flag() {
            true => vec![rule(lets), rule(lam)],
            false => vec![rule(lam), rule(lets)],
        };
        vec![
            ConstantInfo::Axiom(AxiomVal {
                cval: cval.clone(),
                is_unsafe: flags[0],
            }),
            ConstantInfo::Defn(DefinitionVal {
                cval: cval.clone(),
                value,
                hints,
                safety,
                all: all.clone(),
            }),
            ConstantInfo::Thm(TheoremVal {
                cval: cval.clone(),
                value,
                all: all.clone(),
            }),
            ConstantInfo::Opaque(OpaqueVal {
                cval: cval.clone(),
                value,
                is_unsafe: flags[0],
                all: all.clone(),
            }),
            ConstantInfo::Quot(QuotVal {
                cval: cval.clone(),
                kind,
            }),
            ConstantInfo::Induct(InductiveVal {
                cval: cval.clone(),
                num_params: counts[0],
                num_indices: counts[1],
                all: all.clone(),
                ctors: vec![big],
                num_nested: counts[2],
                is_rec: flags[0],
                is_unsafe: flags[1],
                is_reflexive: flags[2],
            }),
            ConstantInfo::Ctor(ConstructorVal {
                cval: cval.clone(),
                induct: big,
                cidx: counts[0],
                num_params: counts[1],
                num_fields: counts[2],
                is_unsafe: flags[0],
            }),
            ConstantInfo::Rec(RecursorVal {
                cval,
                all,
                num_params: counts[0],
                num_indices: counts[1],
                num_motives: counts[2],
                num_minors: counts[3],
                rules,
                k: flags[0],
                is_unsafe: flags[1],
            }),
        ]
    }

    /// The first number of a field that isn't the field itself.
    const FIELDS: u32 = 1 << 31;

    fn all_of(t: &impl Terms, cs: &[ConstantInfo]) -> Vec<Fingerprint> {
        let field = |i: u32| {
            let k = i.checked_sub(FIELDS)?;
            Some((false, Natural::from_limbs(vec![k.into(), 1])))
        };
        let mut f = Fingerprints::default();
        cs.iter().map(|c| f.of(t, &field, c)).collect()
    }

    fn of_store(change: usize) -> (Vec<Fingerprint>, usize) {
        let store = Store::new();
        let mut b = store.builder();
        let mut left = change;
        let cs = constants(&mut b, &mut left, false);
        // (how many parts were asked about, when none was the one)
        (all_of(&b, &cs), change.wrapping_sub(left))
    }

    /// spec 014 FR98: a constant's fingerprint is the same in every store, whatever that store held before and in
    /// whichever order it got the parts, in an overlay as in a store.
    #[test]
    fn a_fingerprint_is_the_same_in_every_store() {
        let (here, _) = of_store(usize::MAX);
        let store = Store::new();
        {
            let mut b = store.builder();
            // Terms of its own first, and some of the constants' parts.
            let n = b.mk_name_from_dotted("Something.else");
            let c = b.mk_const(n, LevelsId::EMPTY);
            let c = b.mk_app(c, c);
            b.mk_app(c, c);
            constants(&mut b, &mut 9, true);
        }
        let frozen = store.freeze();
        let mut local: Local<'_> = frozen.local();
        let cs = constants(&mut local, &mut usize::MAX.clone(), true);
        assert_eq!(all_of(&local, &cs), here);
    }

    /// spec 014 FR98: whatever part of a constant is another, a letter of a string, a binder's kind, a count, its
    /// fingerprint is another.
    #[test]
    fn any_change_gives_another_fingerprint() {
        let (here, parts) = of_store(usize::MAX);
        assert!(parts >= 36, "{parts} parts");
        let kinds: Vec<Digest> = here.iter().map(|f| f.statement).collect();
        for (i, a) in kinds.iter().enumerate() {
            assert!(!kinds[..i].contains(a), "two kinds with one fingerprint");
        }
        for change in 0..parts {
            let (there, _) = of_store(change);
            let same = here.iter().zip(&there).filter(|(a, b)| a == b).count();
            assert!(same < here.len(), "part {change} changes nothing");
        }
    }

    /// spec 014 FR78, FR98: a field that a store has another number for is written by its digits, so two stores that number them
    /// otherwise agree; one below zero isn't the one of its digits.
    #[test]
    fn a_long_field_is_its_digits_in_every_store() {
        let store = Store::new();
        let mut b = store.builder();
        let c = b.mk_const(NameId::ANONYMOUS, LevelsId::EMPTY);
        let [a, z] =
            [0, 1].map(|k| b.intern_expr(ExprView::Proj(NameId::ANONYMOUS, FIELDS + k, c)));
        let is = |of: [(bool, u64); 2]| {
            let field = move |i: u32| {
                let (is_below_zero, n) = *of.get(i.checked_sub(FIELDS)? as usize)?;
                Some((is_below_zero, Natural::from(n)))
            };
            [a, z].map(|e| Fingerprints::default().value(&b, &field, e))
        };
        let [one, two] = is([(false, 1 << 40), (false, 1 << 41)]);
        assert_eq!(is([(false, 1 << 41), (false, 1 << 40)]), [two, one]);
        let [below, small] = is([(true, 1 << 40), (false, FIELDS.into())]);
        let own = Fingerprints::default().value(&b, &|_| None, a);
        let mut all = vec![one, two, below, small, own];
        all.sort_unstable();
        all.dedup();
        assert_eq!(all.len(), 5);
    }

    /// spec 014 FR98: a constant whose value was left out has the statement it has with it.
    #[test]
    fn a_value_left_out_is_not_in_the_statement() {
        let store = Store::new();
        let mut b = store.builder();
        let mut cs = constants(&mut b, &mut usize::MAX.clone(), false);
        let whole = all_of(&b, &cs);
        for c in &mut cs {
            match c {
                ConstantInfo::Defn(v) => v.value = ExprId::NONE,
                ConstantInfo::Thm(v) => v.value = ExprId::NONE,
                ConstantInfo::Opaque(v) => v.value = ExprId::NONE,
                _ => {}
            }
        }
        for (a, b) in whole.iter().zip(all_of(&b, &cs)) {
            assert_eq!(a.statement, b.statement);
            assert_eq!(b.value, None);
        }
        assert!(whole[1].value.is_some() && whole[1].value == whole[2].value);
    }
}
