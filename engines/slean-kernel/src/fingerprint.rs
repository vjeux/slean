//! What a constant says, in 32 bytes (spec 014 FR98): the same in every store, and another once any of it is changed.
//!
//! A store holds each term once, so a term is written down once too: its parts before it, each by its number in what is
//! written so far ([`crate::said::Text`]). A store numbers them in the order they came; here it is the order of the walk, which
//! is the same everywhere. What is written is hashed whole, with BLAKE3: whoever looks for another constant with the same
//! fingerprint finds none. And it can be kept, for whoever has Lean's objects of the constant and asks whether they say it still.

use crate::said::{Listed, Said, Shape, Text, Writer, tag};
use slean_base::hash::table::FxHashMap;
use slean_base::hash::{Digest, digest_parts};
use slean_base::names::Part;
use slean_term::decl::{
    AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionVal, InductiveVal, OpaqueVal,
    Parts, QuotVal, RecursorVal, ReducibilityHints, TheoremVal, Valued,
};
use slean_term::{
    BinderInfo, ExprId, ExprView, FVarId, LevelId, LevelView, NameId, NameNumber, NameView,
    NatValue, Natural, Terms,
};
use std::convert::Infallible;

/// What a constant says: all but its value, and its value, which a check asks for by itself.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fingerprint {
    /// Its name alone ([`name_of`]).
    pub name: Digest,
    /// Its name, kind, universe parameters and type, and what else its kind has.
    pub statement: Digest,
    /// Its value; `None` where it has none, or it was left out ([`ExprId::NONE`]).
    pub value: Option<Digest>,
}

/// Takes fingerprints, one after the other.
#[derive(Default, Debug)]
pub struct Fingerprints {
    names: Writer,
    levels: Writer,
    exprs: Writer,
    name_no: FxHashMap<NameId, u32>,
    level_no: FxHashMap<LevelId, u32>,
    expr_no: FxHashMap<ExprId, u32>,
    fvars: FxHashMap<FVarId, u32>,
    walk: Vec<(ExprId, bool)>,
    /// Whether something was written that no object is compared with ([`Text`]): a free variable, by which of the constant's it is, or a
    /// field from 2^31 on.
    odd: bool,
    /// The constants that the terms written name, where that is asked for ([`Fingerprints::naming`]).
    named: Option<Vec<NameId>>,
}

/// Which field a projection names by the number that a store has for it, where that isn't the field itself (spec 014 FR78): its
/// digits, and whether it's below zero.
pub type Fields<'a> = &'a dyn Fn(u32) -> Option<(bool, Natural)>;

/// The most entries whose room is kept for the next one.
const ROOM: usize = 1 << 16;

/// What the digests of names and of values begin with. Those of statements begin with the constant's kind.
const NAME: u8 = 8;
const VALUE: u8 = 9;

/// The fingerprint of the name with these parts alone, the first one first ([`Fingerprint::name`]).
pub fn name_of(parts: &[Part<'_>]) -> Digest {
    let mut all = vec![NAME];
    let mut one = |tag: u8, bytes: &[u8]| {
        all.push(tag);
        all.extend((bytes.len() as u64).to_le_bytes());
        all.extend_from_slice(bytes);
    };
    for part in parts {
        match part {
            Part::Num(n) => one(tag::NUM, &n.to_le_bytes()),
            Part::Big(digits) => one(tag::BIG, digits.as_bytes()),
            Part::Str(s) => one(tag::STR, s.as_bytes()),
            Part::NoText(_) => one(tag::NO_TEXT, part.as_bytes().unwrap_or_default()),
        }
    }
    digest_parts(&[&all])
}

/// What a constant is without its parts: its kind and its flags, and how long its lists are, that of the universe parameters first. Two of
/// one shape have these the same, and no others do.
pub(crate) fn flags(shape: &Shape) -> (Vec<u8>, [usize; 4]) {
    // (Every field by its name: one more has to be put here.)
    let (cval, flags, [all, ctors, rules]): (&ConstantVal<(), ()>, _, _) = match shape {
        ConstantInfo::Axiom(AxiomVal { cval, is_unsafe }) => {
            (cval, vec![0, u8::from(*is_unsafe)], [0; 3])
        }
        ConstantInfo::Defn(DefinitionVal {
            cval,
            value: (),
            hints,
            safety,
            all,
        }) => {
            let mut flags = vec![1, *safety as u8];
            match hints {
                ReducibilityHints::Opaque => flags.push(0),
                ReducibilityHints::Abbrev => flags.push(1),
                ReducibilityHints::Regular(h) => {
                    flags.push(2);
                    flags.extend(h.to_le_bytes());
                }
            }
            (cval, flags, [all.len(), 0, 0])
        }
        ConstantInfo::Thm(TheoremVal {
            cval,
            value: (),
            all,
        }) => (cval, vec![2], [all.len(), 0, 0]),
        ConstantInfo::Opaque(OpaqueVal {
            cval,
            value: (),
            is_unsafe,
            all,
        }) => (cval, vec![3, u8::from(*is_unsafe)], [all.len(), 0, 0]),
        ConstantInfo::Quot(QuotVal { cval, kind }) => (cval, vec![4, *kind as u8], [0; 3]),
        ConstantInfo::Induct(InductiveVal {
            cval,
            num_params: (),
            num_indices: (),
            all,
            ctors,
            num_nested: (),
            is_rec,
            is_unsafe,
            is_reflexive,
        }) => {
            let flags = [*is_rec, *is_unsafe, *is_reflexive].map(u8::from);
            (
                cval,
                [&[5], &flags[..]].concat(),
                [all.len(), ctors.len(), 0],
            )
        }
        ConstantInfo::Ctor(ConstructorVal {
            cval,
            induct: (),
            cidx: (),
            num_params: (),
            num_fields: (),
            is_unsafe,
        }) => (cval, vec![6, u8::from(*is_unsafe)], [0; 3]),
        ConstantInfo::Rec(RecursorVal {
            cval,
            all,
            num_params: (),
            num_indices: (),
            num_motives: (),
            num_minors: (),
            rules,
            k,
            is_unsafe,
        }) => (
            cval,
            vec![7, u8::from(*k), u8::from(*is_unsafe)],
            [all.len(), 0, rules.len()],
        ),
    };
    (flags, [cval.level_params.len(), all, ctors, rules])
}

/// What a constant is but for its value, its names and terms by their numbers: the same bytes for two of them exactly if they are one.
fn head(shape: &Shape, parts: &Listed<u32, u32, u32>) -> Vec<u8> {
    let (mut all, lists) = flags(shape);
    lists
        .iter()
        .for_each(|&n| all.extend((n as u64).to_le_bytes()));
    for numbers in [&parts.names, &parts.exprs, &parts.counts] {
        all.extend((numbers.len() as u64).to_le_bytes());
        numbers.iter().for_each(|n| all.extend(n.to_le_bytes()));
    }
    all
}

impl Fingerprints {
    /// The fingerprint of `c`, whose terms are `t`'s.
    pub fn of(&mut self, t: &impl Terms, fields: Fields<'_>, c: &ConstantInfo) -> Fingerprint {
        self.take(t, fields, c, false).0
    }

    /// The fingerprint of `c`; and what it's of, where objects can be compared with that.
    pub fn keeping(
        &mut self,
        t: &impl Terms,
        fields: Fields<'_>,
        c: &ConstantInfo,
    ) -> (Fingerprint, Option<Said>) {
        self.take(t, fields, c, true)
    }

    /// [`Fingerprints::keeping`]; and the constants that `c`'s terms name, by themselves or as a projection's structure.
    pub fn naming(
        &mut self,
        t: &impl Terms,
        fields: Fields<'_>,
        c: &ConstantInfo,
    ) -> (Fingerprint, Option<Said>, Vec<NameId>) {
        self.named = Some(Vec::new());
        let (f, said) = self.take(t, fields, c, true);
        (f, said, self.named.take().unwrap_or_default())
    }

    /// The fingerprint of `c`, and the constants that its terms name, in an order that goes by what `c` says alone.
    pub(crate) fn with_names(
        &mut self,
        t: &impl Terms,
        fields: Fields<'_>,
        c: &ConstantInfo,
    ) -> (Fingerprint, Vec<NameId>) {
        self.named = Some(Vec::new());
        let (f, _) = self.take(t, fields, c, false);
        (f, self.named.take().unwrap_or_default())
    }

    fn take(
        &mut self,
        t: &impl Terms,
        fields: Fields<'_>,
        c: &ConstantInfo,
        keep: bool,
    ) -> (Fingerprint, Option<Said>) {
        let mut writing = Writing {
            to: &mut *self,
            t,
            fields,
        };
        let Ok(numbers) = c.clone().map(&mut writing);
        let (shape, parts) = Listed::of(numbers);
        let (statement, text) = self.finish(&head(&shape, &parts), keep);
        let value = c.value().filter(|&v| v != ExprId::NONE);
        let value = value.map(|v| self.value_of(t, fields, v, keep));
        let fingerprint = Fingerprint {
            name: t.name_parts(c.name(), name_of),
            statement,
            value: value.as_ref().map(|(d, _)| *d),
        };
        // (both texts are kept, or none)
        let value = match value {
            Some((_, text)) => text.map(Some),
            None => Some(None),
        };
        let said = text.zip(value).map(|(statement, value)| Said {
            shape,
            parts,
            statement,
            value,
        });
        (fingerprint, said)
    }

    /// The fingerprint of the value `v` alone ([`Fingerprint::value`]).
    pub fn value(&mut self, t: &impl Terms, fields: Fields<'_>, v: ExprId) -> Digest {
        self.value_of(t, fields, v, false).0
    }

    fn value_of(
        &mut self,
        t: &impl Terms,
        fields: Fields<'_>,
        v: ExprId,
        keep: bool,
    ) -> (Digest, Option<Text>) {
        // (it's written last)
        self.expr(t, fields, v);
        self.finish(&[VALUE], keep)
    }

    /// The digest of `head` and of all that is written; and that itself, where it's to be kept and isn't odd. Nothing is written any more.
    fn finish(&mut self, head: &[u8], keep: bool) -> (Digest, Option<Text>) {
        let all = [&self.names, &self.levels, &self.exprs];
        let [names, levels, exprs] = all.map(|w| &w.bytes[..]);
        // (how long each is comes first but for the kind, so that it's seen where one ends and the next begins)
        let mut begins = Vec::from(head);
        begins.truncate(1);
        for part in [head, names, levels, exprs] {
            begins.extend((part.len() as u64).to_le_bytes());
        }
        begins.extend_from_slice(head);
        let d = digest_parts(&[&begins, names, levels, exprs]);
        let text = (keep && !self.odd).then(|| Text::of(all));
        if self.expr_no.capacity().max(self.exprs.bytes.capacity() / 8) > ROOM {
            *self = Fingerprints {
                named: self.named.take(),
                ..Fingerprints::default()
            };
        } else {
            for all in [&mut self.names, &mut self.levels, &mut self.exprs] {
                all.clear();
            }
            self.name_no.clear();
            self.level_no.clear();
            self.expr_no.clear();
            self.fvars.clear();
            self.odd = false;
        }
        (d, text)
    }

    /// The number of the name `n`, written if it isn't yet.
    fn name(&mut self, t: &impl Terms, n: NameId) -> u32 {
        let mut new = Vec::new();
        let mut at = n;
        let mut before = loop {
            if let Some(&k) = self.name_no.get(&at) {
                break k;
            }
            match t.name_view(at) {
                NameView::Anonymous => break 0,
                NameView::Str(p, _) | NameView::Num(p, _) => {
                    new.push(at);
                    at = p;
                }
            }
        };
        for n in new.into_iter().rev() {
            let hash = t.name_hash(n);
            let tag = match t.name_view(n) {
                NameView::Anonymous => unreachable!("a name with a prefix"),
                NameView::Str(_, s) => {
                    self.names.text(t.str(s).as_bytes());
                    tag::STR
                }
                NameView::Num(_, NameNumber::Small(k)) => {
                    self.names.long(k);
                    tag::NUM
                }
                NameView::Num(_, k @ NameNumber::Big(_)) => {
                    self.names.limbs(&t.name_number_limbs(k));
                    tag::BIG
                }
            };
            before = self.names.long(hash).number(before).end(tag);
            self.name_no.insert(n, before);
        }
        before
    }

    /// The number of the level `l`, written if it isn't yet, its parts first.
    fn level(&mut self, t: &impl Terms, l: LevelId) -> u32 {
        let mut walk = vec![(l, false)];
        while let Some((l, done)) = walk.pop() {
            if self.level_no.contains_key(&l) {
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
            let of = |all: &Self, l: LevelId| all.level_no[&l];
            let (first, last, tag) = match v {
                LevelView::Zero => {
                    self.level_no.insert(l, 0);
                    continue;
                }
                LevelView::Succ(a) => (None, of(self, a), tag::SUCC),
                LevelView::Max(a, b) => (Some(of(self, a)), of(self, b), tag::MAX),
                LevelView::IMax(a, b) => (Some(of(self, a)), of(self, b), tag::IMAX),
                LevelView::Param(n) => (None, self.name(t, n), tag::PARAM),
                LevelView::MVar(n) => (None, self.name(t, n), tag::LEVEL_MVAR),
            };
            for n in first.into_iter().chain([last]) {
                self.levels.number(n);
            }
            let no = self.levels.end(tag);
            self.level_no.insert(l, no);
        }
        self.level_no[&l]
    }

    /// The number of the term `e`, written if it isn't yet, its parts first.
    fn expr(&mut self, t: &impl Terms, fields: Fields<'_>, e: ExprId) -> u32 {
        let mut walk = std::mem::take(&mut self.walk);
        walk.push((e, false));
        while let Some((e, done)) = walk.pop() {
            if self.expr_no.contains_key(&e) {
                continue;
            }
            let v = t.expr_view(e);
            if !done {
                walk.push((e, true));
                // (the first part is written first)
                let parts = v.subterms().into_iter().rev().flatten();
                walk.extend(parts.map(|p| (p, false)));
                continue;
            }
            let tag = self.node(t, fields, v);
            let no = self.exprs.end(tag);
            self.expr_no.insert(e, no);
        }
        self.walk = walk;
        self.expr_no[&e]
    }

    /// Writes the node `v`, whose parts are written, but for its tag, which this is.
    fn node(&mut self, t: &impl Terms, fields: Fields<'_>, v: ExprView) -> u8 {
        match v {
            ExprView::BVar(i) => {
                self.exprs.number(i);
                tag::BVAR
            }
            // (a constant's terms have neither; one that got in without a check may)
            ExprView::FVar(x) => {
                let next = self.fvars.len();
                let k = self.fvars.entry(x).or_insert_with(|| {
                    u32::try_from(next).expect("a store numbers its terms with 32 bits")
                });
                self.exprs.number(*k);
                self.odd = true;
                tag::FVAR
            }
            ExprView::MVar(n) => {
                let n = self.name(t, n);
                self.exprs.number(n);
                tag::MVAR
            }
            ExprView::Sort(l) => {
                let l = self.level(t, l);
                self.exprs.number(l);
                tag::SORT
            }
            ExprView::Const(n, ls) => {
                let n = self.constant(t, n);
                let ls = t.levels(ls);
                for &l in ls {
                    let l = self.level(t, l);
                    self.exprs.number(l);
                }
                let len = u32::try_from(ls.len()).expect("a store numbers its levels with 32 bits");
                self.exprs.number(len).number(n);
                tag::CONST
            }
            ExprView::App(f, a) => {
                self.parts(&[f, a]);
                tag::APP
            }
            ExprView::Lam(n, ty, b, i) => {
                self.binder(t, n, i, &[ty, b]);
                tag::LAM
            }
            ExprView::Pi(n, ty, b, i) => {
                self.binder(t, n, i, &[ty, b]);
                tag::PI
            }
            ExprView::Let(n, ty, v, b, nondep) => {
                self.parts(&[ty, v, b]);
                let n = self.name(t, n);
                self.exprs.number(n).byte(u8::from(nondep));
                tag::LET
            }
            ExprView::Nat(NatValue::Small(n)) => {
                self.exprs.long(n);
                tag::NAT
            }
            ExprView::Nat(NatValue::Big(n)) => {
                self.exprs.limbs(t.nat(n).limbs());
                tag::BIG_NAT
            }
            ExprView::Str(s) => {
                self.exprs.text(t.str(s).as_bytes());
                tag::TEXT
            }
            // (that it is there: the kernel doesn't read what it says, only that two of another content are two, which
            // every store tells in the same way, spec 014 FR84)
            ExprView::MData(_, e) => {
                self.parts(&[e]);
                tag::MDATA
            }
            ExprView::Proj(s, i, e) => {
                self.parts(&[e]);
                let s = self.constant(t, s);
                match fields(i) {
                    None => {
                        self.exprs.number(s).number(i);
                        tag::PROJ
                    }
                    Some((is_below_zero, n)) => {
                        self.exprs
                            .limbs(n.limbs())
                            .number(s)
                            .byte(u8::from(is_below_zero));
                        self.odd = true;
                        tag::BIG_PROJ
                    }
                }
            }
        }
    }

    /// The number of the name `n` of a constant that a term has.
    fn constant(&mut self, t: &impl Terms, n: NameId) -> u32 {
        self.named.iter_mut().for_each(|all| all.push(n));
        self.name(t, n)
    }

    fn parts(&mut self, parts: &[ExprId]) {
        for e in parts {
            self.exprs.number(self.expr_no[e]);
        }
    }

    fn binder(&mut self, t: &impl Terms, n: NameId, i: BinderInfo, parts: &[ExprId]) {
        self.parts(parts);
        let n = self.name(t, n);
        self.exprs.number(n).byte(i as u8);
    }
}

/// Writes a constant's names and terms, and has their numbers for them; its value is left out.
struct Writing<'a, 'f, T: Terms> {
    to: &'a mut Fingerprints,
    t: &'a T,
    fields: Fields<'f>,
}

impl<T: Terms> Parts<NameId, ExprId, u32> for Writing<'_, '_, T> {
    type Name = u32;
    type Expr = u32;
    type Count = u32;
    type Error = Infallible;
    fn name(&mut self, n: NameId) -> Result<u32, Infallible> {
        Ok(self.to.name(self.t, n))
    }
    fn expr(&mut self, e: ExprId) -> Result<u32, Infallible> {
        Ok(self.to.expr(self.t, self.fields, e))
    }
    fn value(&mut self, _: ExprId, _: Valued) -> Result<u32, Infallible> {
        Ok(0)
    }
    fn count(&mut self, c: u32, _: &'static str) -> Result<u32, Infallible> {
        Ok(c)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_term::decl::RecursorRule;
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
