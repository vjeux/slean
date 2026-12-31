//! Whether a constant of an export is a Lean release's own, with all that it's made of (spec 014 FR63).
//!
//! The kernel computes `Nat.div` and its kin with machine arithmetic, and knows them by their names. In an export a name says nothing: anybody
//! can write a `Nat.div` that is right wherever a checker looks, and 0 elsewhere. So what counts is what the definition *is*: it, each constant
//! that it names, and what those name, have to be those of a Lean release. They're compared by 32 bytes, their digest, and `own.tsv` has the
//! digests of the releases' own.
//!
//! A digest says all that a constant means: its kind, its name, its universe parameters, its type, a definition's value, and all of an
//! inductive type's block that the kernel makes the recursors from. It leaves out what changes no value: a theorem's proof, the names of bound
//! variables and of universe parameters, metadata, reducibility hints, and what else an export says of a constant that the kernel works out itself
//! and compares. And a universe level is written as what it is for all values of its parameters, however it's put: `max u v` as `max v u`.
//!
//! What is hashed is a text of nodes, each once and after its parts, numbered in the order of the walk: the same for the same terms, however
//! often a store holds them (an export can have one on two lines). Then come the digests of the constants that the text names.

use crate::env::Env;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::hash::{Digest, digest, hex};
use slean_term::decl::{ConstantInfo, ConstantVal, DefinitionSafety};
use slean_term::*;

/// The releases' own, a line each: the constant, its digest, and the first release that has it.
const RELEASES: &str = include_str!("own.tsv");

/// More steps than it takes to write down all of a release's own, and more than one of their names has parts, or a level is nested. What takes more
/// is no release's own, and nothing else is asked of it.
const MOST: usize = 1 << 18;
const DEEPEST: usize = 1 << 5;

/// Those of `names` that are a release's own in `env`, whose names and terms are `st`'s.
pub(crate) fn own_of(st: &Frozen, env: &Env<'_>, names: &[NameId]) -> Vec<NameId> {
    let mut digests = Digests::new(st, env);
    let is_own = |&&n: &&NameId| {
        let digest = digests.digest(n).map(|d| hex(&d));
        digest.is_some_and(|d| is_a_release_s(&st.name_to_string(n), &d))
    };
    names.iter().filter(is_own).copied().collect()
}

/// Whether a release's own constant `name` has this digest.
fn is_a_release_s(name: &str, digest: &str) -> bool {
    let mut own = RELEASES.lines().map(|l| l.split('\t'));
    own.any(|mut l| l.next() == Some(name) && l.next() == Some(digest))
}

/// What a node is.
#[repr(u32)]
#[derive(Clone, Copy)]
enum Is {
    NameStr = 1,
    NameNumber,
    /// How many universe parameters a constant has.
    Params,
    /// A level where some parameters are 0 and the others aren't ([`Text::level`]): a number, and those that count there.
    Level,
    /// The parameter at this place, with so much added.
    Param,
    /// One of a list, and the rest of it.
    And,
    BVar,
    Sort,
    Const,
    App,
    Lam,
    Pi,
    Let,
    Nat,
    Proj,
    Definition,
    Theorem,
    Type,
    Ctor,
    Block,
}

/// What it is, and its parts' numbers or what it holds. No node has the number 0: it stands for the anonymous name, the level 0 and the end
/// of a list.
type Node = [u32; 4];

/// The text of a constant, or of an inductive type's block.
#[derive(Default)]
struct Text<'t> {
    /// How many steps are left to write it in.
    left: usize,
    nodes: Vec<Node>,
    numbers: FxHashMap<Node, u32>,
    strs: Vec<&'t str>,
    str_numbers: FxHashMap<&'t str, u32>,
    /// The universe parameters of the constant that is being written.
    params: Vec<NameId>,
    /// The numbers of the store's terms and levels that are written, with these parameters.
    exprs: FxHashMap<ExprId, u32>,
    levels: FxHashMap<LevelId, u32>,
    /// The constants that the terms name, each once, in the order in which they come.
    named: Vec<NameId>,
    is_named: FxHashSet<NameId>,
}

/// A level where it's said which of the parameters are 0 ([`Text::level`]): the largest of `number` and of each parameter that isn't, by its place,
/// that has something here, with that added.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Parts {
    number: u32,
    plus: Vec<Option<u32>>,
}

impl Parts {
    /// (no parameter that counts is 0)
    fn is_zero(&self) -> bool {
        self.number == 0 && self.plus.iter().all(Option::is_none)
    }

    /// The larger one of the two.
    fn or(&mut self, other: &Parts) {
        self.number = self.number.max(other.number);
        for (a, b) in self.plus.iter_mut().zip(&other.plus) {
            *a = (*a).max(*b);
        }
    }
}

/// `n` in two halves.
fn halves(n: u64) -> [u32; 2] {
    [n as u32, (n >> 32) as u32]
}

impl<'t> Text<'t> {
    /// `None`, here and below: this is no release's own.
    fn step(&mut self) -> Option<()> {
        self.left = self.left.checked_sub(1)?;
        Some(())
    }

    /// The number of this node, which is written if it isn't yet.
    fn node(&mut self, is: Is, [a, b, c]: [u32; 3]) -> Option<u32> {
        self.step()?;
        let node = [is as u32, a, b, c];
        if let Some(&n) = self.numbers.get(&node) {
            return Some(n);
        }
        self.nodes.push(node);
        let n = self.nodes.len() as u32;
        self.numbers.insert(node, n);
        Some(n)
    }

    /// The number of a name's part.
    fn str(&mut self, s: &'t str) -> u32 {
        if let Some(&n) = self.str_numbers.get(s) {
            return n;
        }
        self.strs.push(s);
        let n = self.strs.len() as u32;
        self.str_numbers.insert(s, n);
        n
    }

    fn list(&mut self, all: &[u32]) -> Option<u32> {
        let mut all = all.iter().rev();
        all.try_fold(0, |rest, &one| self.node(Is::And, [one, rest, 0]))
    }

    fn name(&mut self, st: &'t Frozen, n: NameId) -> Option<u32> {
        let mut parts = Vec::new();
        let mut at = n;
        while let part @ (NameView::Str(p, _) | NameView::Num(p, _)) = st.name_view(at) {
            self.step()?;
            parts.push(part);
            at = p;
            if parts.len() > DEEPEST {
                return None;
            }
        }
        parts
            .into_iter()
            .rev()
            .try_fold(0, |before, part| match part {
                NameView::Str(_, s) => {
                    let s = self.str(st.str(s));
                    self.node(Is::NameStr, [before, s, 0])
                }
                NameView::Num(_, NameNumber::Small(k)) => {
                    let [low, high] = halves(k);
                    self.node(Is::NameNumber, [before, low, high])
                }
                NameView::Num(_, NameNumber::Big(_)) | NameView::Anonymous => None,
            })
    }

    /// The number of what the level is, whatever its parameters are ([`Text::meaning`]).
    fn level(&mut self, st: &'t Frozen, l: LevelId) -> Option<u32> {
        if let Some(&n) = self.levels.get(&l) {
            return Some(n);
        }
        let mut all = Vec::new();
        for is in self.meaning(st, l)? {
            let mut plus = Vec::new();
            for (i, k) in (0..).zip(is.plus) {
                if let Some(k) = k {
                    plus.push(self.node(Is::Param, [i, k, 0])?);
                }
            }
            let plus = self.list(&plus)?;
            all.push(self.node(Is::Level, [is.number, plus, 0])?);
        }
        let n = self.list(&all)?;
        self.levels.insert(l, n);
        Some(n)
    }

    /// What the level is for each choice of the parameters that are 0. Once that's said, a level is the largest of some of the others, each with a number
    /// added, and of one number: that only where it can be the largest, since each of the others is 1 at least. So two levels have the same here if and
    /// only if they are the same for all values of the parameters (proofs/kernel-levels, `Meaning.lean`).
    fn meaning(&mut self, st: &'t Frozen, l: LevelId) -> Option<Vec<Parts>> {
        let choices = 1u32.checked_shl(u32::try_from(self.params.len()).ok()?)?;
        let one = |zeros| {
            let mut is = self.parts(st, l, zeros, DEEPEST)?;
            if is.plus.iter().flatten().any(|&k| is.number <= k + 1) {
                is.number = 0;
            }
            Some(is)
        };
        (0..choices).map(one).collect()
    }

    /// The level where the parameters at the places `zeros` are 0 and no others. It's nested no deeper than `most`.
    fn parts(&mut self, st: &'t Frozen, l: LevelId, zeros: u32, most: usize) -> Option<Parts> {
        self.step()?;
        let most = most.checked_sub(1)?;
        let mut is = Parts {
            number: 0,
            plus: vec![None; self.params.len()],
        };
        match st.level_view(l) {
            LevelView::Zero => {}
            LevelView::Param(n) => {
                let i = self.params.iter().position(|&p| p == n)?;
                if zeros & (1 << i) == 0 {
                    is.plus[i] = Some(0);
                }
            }
            LevelView::Succ(a) => {
                is = self.parts(st, a, zeros, most)?;
                is.number += 1;
                is.plus.iter_mut().flatten().for_each(|k| *k += 1);
            }
            LevelView::Max(a, b) => {
                is = self.parts(st, a, zeros, most)?;
                is.or(&self.parts(st, b, zeros, most)?);
            }
            LevelView::IMax(a, b) => {
                is = self.parts(st, b, zeros, most)?;
                if !is.is_zero() {
                    is.or(&self.parts(st, a, zeros, most)?);
                }
            }
            LevelView::MVar(_) => return None,
        }
        Some(is)
    }

    /// The name of a constant that a term has.
    fn constant(&mut self, st: &'t Frozen, n: NameId) -> Option<u32> {
        if self.is_named.insert(n) {
            self.named.push(n);
        }
        self.name(st, n)
    }

    /// The term's number.
    fn expr(&mut self, st: &'t Frozen, e: ExprId) -> Option<u32> {
        let mut walk = vec![(e, false)];
        while let Some((e, are_parts_written)) = walk.pop() {
            if self.exprs.contains_key(&e) {
                continue;
            }
            self.step()?;
            let view = st.expr_view(e);
            let parts = view.subterms();
            if !are_parts_written {
                walk.push((e, true));
                // (the first one is written first)
                walk.extend(parts.into_iter().rev().flatten().map(|p| (p, false)));
                continue;
            }
            // (0 for one that isn't there)
            let part = |p: Option<ExprId>| p.map_or(Some(0), |p| self.exprs.get(&p).copied());
            let [a, b, c] = [part(parts[0])?, part(parts[1])?, part(parts[2])?];
            let n = match view {
                ExprView::BVar(i) => self.node(Is::BVar, [i, 0, 0]),
                ExprView::Sort(l) => {
                    let l = self.level(st, l)?;
                    self.node(Is::Sort, [l, 0, 0])
                }
                ExprView::Const(n, ls) => {
                    let n = self.constant(st, n)?;
                    let ls = st.levels(ls).iter().map(|&l| self.level(st, l));
                    let ls: Vec<u32> = ls.collect::<Option<_>>()?;
                    let ls = self.list(&ls)?;
                    self.node(Is::Const, [n, ls, 0])
                }
                ExprView::App(..) => self.node(Is::App, [a, b, 0]),
                ExprView::Lam(..) => self.node(Is::Lam, [a, b, 0]),
                ExprView::Pi(..) => self.node(Is::Pi, [a, b, 0]),
                ExprView::Let(..) => self.node(Is::Let, [a, b, c]),
                ExprView::Nat(NatValue::Small(n)) => {
                    let [low, high] = halves(n);
                    self.node(Is::Nat, [low, high, 0])
                }
                ExprView::MData(..) => Some(a),
                ExprView::Proj(s, i, _) => {
                    let s = self.constant(st, s)?;
                    self.node(Is::Proj, [s, i, a])
                }
                // (a free variable, a metavariable, any other literal: no release's own has one)
                _ => None,
            }?;
            self.exprs.insert(e, n);
        }
        self.exprs.get(&e).copied()
    }

    /// A constant's name, universe parameters and type.
    fn constant_val(&mut self, st: &'t Frozen, c: &ConstantVal) -> Option<[u32; 3]> {
        let name = self.name(st, c.name)?;
        if self.params != c.level_params {
            self.params.clone_from(&c.level_params);
            // (a term says something else with other parameters)
            self.exprs.clear();
            self.levels.clear();
        }
        let params = u32::try_from(self.params.len()).ok()?;
        let params = self.node(Is::Params, [params, 0, 0])?;
        Some([name, params, self.expr(st, c.ty)?])
    }

    /// The digest: of how many strings, nodes and constants named there are, and of all of them, each string after its length.
    fn digest(&self, named: &[Digest]) -> Digest {
        let mut text = Vec::with_capacity(24 + 16 * self.nodes.len() + 32 * named.len());
        for n in [self.strs.len(), self.nodes.len(), named.len()] {
            text.extend((n as u64).to_le_bytes());
        }
        for s in &self.strs {
            text.extend((s.len() as u64).to_le_bytes());
            text.extend(s.as_bytes());
        }
        (self.nodes.iter().flatten()).for_each(|n| text.extend(n.to_le_bytes()));
        named.iter().for_each(|d| text.extend(d));
        digest(&text)
    }
}

/// The digests of an environment's constants.
struct Digests<'t> {
    st: &'t Frozen,
    env: &'t Env<'t>,
    /// By constant; an inductive type's block has one, by its first type. `None`: it's being made.
    done: FxHashMap<NameId, Option<Digest>>,
    /// How many steps are left for all texts together.
    left: usize,
}

/// A constant whose digest is being made: its text, the constants that it names (`None`: those of its own block), and how many of them were asked.
struct Making<'t> {
    of: NameId,
    text: Text<'t>,
    named: Vec<Option<NameId>>,
    asked: usize,
}

impl<'t> Digests<'t> {
    fn new(st: &'t Frozen, env: &'t Env<'t>) -> Digests<'t> {
        Digests {
            st,
            env,
            done: FxHashMap::default(),
            left: MOST,
        }
    }

    fn get(&self, n: NameId) -> Option<&'t ConstantInfo> {
        self.env.get(n).map(|e| e.info)
    }

    /// The first type of the block that `n` is one of; or `n`.
    fn unit(&self, n: NameId) -> Option<NameId> {
        let all = match self.get(n)? {
            ConstantInfo::Induct(t) => &t.all,
            ConstantInfo::Rec(r) => &r.all,
            ConstantInfo::Ctor(c) => match self.get(c.induct)? {
                ConstantInfo::Induct(t) => &t.all,
                _ => return None,
            },
            _ => return Some(n),
        };
        all.first().copied()
    }

    /// The digest of `n`; `None` for what is no release's own: made of a constant that isn't there, of itself, or of one of another kind.
    fn digest(&mut self, n: NameId) -> Option<Digest> {
        let root = self.unit(n)?;
        let mut making: Vec<Making<'t>> = Vec::new();
        let mut next = Some(root);
        loop {
            if let Some(n) = next.take() {
                match self.done.get(&n) {
                    Some(Some(_)) => {}
                    Some(None) => return None,
                    None => {
                        self.done.insert(n, None);
                        let (text, named) = self.text(n)?;
                        self.left = text.left;
                        making.push(Making {
                            of: n,
                            text,
                            named,
                            asked: 0,
                        });
                    }
                }
            }
            let Some(last) = making.last_mut() else {
                return self.done.get(&root).copied().flatten();
            };
            if let Some(&n) = last.named.get(last.asked) {
                last.asked += 1;
                next = n;
                continue;
            }
            let of = |n: &Option<NameId>| match n {
                Some(n) => self.done.get(n).copied().flatten(),
                None => Some(Digest::default()),
            };
            let named: Vec<Digest> = last.named.iter().map(of).collect::<Option<_>>()?;
            self.done.insert(last.of, Some(last.text.digest(&named)));
            making.pop();
        }
    }

    /// The text of `n`, which is a block's first type or in none; and the constants that it names, each by its block, none for those of its own.
    fn text(&self, n: NameId) -> Option<(Text<'t>, Vec<Option<NameId>>)> {
        let st = self.st;
        let mut text = Text {
            left: self.left,
            ..Text::default()
        };
        match self.get(n)? {
            ConstantInfo::Defn(d) if d.safety == DefinitionSafety::Safe => {
                let [name, params, ty] = text.constant_val(st, &d.cval)?;
                let value = text.expr(st, d.value)?;
                let says = text.list(&[params, ty, value])?;
                text.node(Is::Definition, [name, says, 0])?;
            }
            ConstantInfo::Thm(t) => {
                let says = text.constant_val(st, &t.cval)?;
                text.node(Is::Theorem, says)?;
            }
            ConstantInfo::Induct(first) => {
                let mut types = Vec::new();
                for &t in &first.all {
                    let ConstantInfo::Induct(t) = self.get(t)? else {
                        return None;
                    };
                    let mut ctors = Vec::new();
                    for &c in &t.ctors {
                        let ConstantInfo::Ctor(c) = self.get(c)? else {
                            return None;
                        };
                        let says = text.constant_val(st, &c.cval)?;
                        ctors.push(text.node(Is::Ctor, says)?);
                    }
                    if t.is_unsafe {
                        return None;
                    }
                    let [name, params, ty] = text.constant_val(st, &t.cval)?;
                    let ctors = text.list(&ctors)?;
                    let says = text.list(&[params, ty, ctors])?;
                    types.push(text.node(Is::Type, [name, t.num_params, says])?);
                }
                let types = text.list(&types)?;
                text.node(Is::Block, [types, 0, 0])?;
            }
            _ => return None,
        }
        let named = text.named.iter().map(|&c| {
            let unit = self.unit(c)?;
            Some((unit != n).then_some(unit))
        });
        let named = named.collect::<Option<_>>()?;
        Some((text, named))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slean_base::random::Random;
    use slean_olean::ndjson::{Export, read_bytes};
    use std::collections::{BTreeMap, BTreeSet};
    use std::path::Path;

    /// Every constant that the table has.
    fn names() -> BTreeSet<&'static str> {
        RELEASES
            .lines()
            .filter_map(|l| l.split('\t').next())
            .collect()
    }

    /// The digests of an export's constants of these names, and in how many steps they were made.
    fn digests(export: &Export) -> (BTreeSet<(String, String)>, usize) {
        let env = crate::build_env(&export.store, &export.decls).expect("the constants' names");
        let mut all = Digests::new(&export.store, &env);
        let (names, mut made) = (names(), BTreeSet::new());
        for e in env.iter() {
            let (id, name) = (e.info.name(), export.store.name_to_string(e.info.name()));
            if names.contains(name.as_str())
                && let Some(d) = all.digest(id)
            {
                made.insert((name, hex(&d)));
            }
        }
        (made, MOST - all.left)
    }

    /// What the stock toolchain at `dir` has of the table's constants, with all that they're made of, in the format of `leanexport`.
    fn written_by(dir: &Path) -> String {
        let mut lean = slean_test_env::tools::users_command(dir.join("bin/lean"));
        let exporter = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/own.lean");
        let out = lean.args(["--run", exporter]).args(names()).output();
        let out = out.expect("run stock Lean");
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).expect("text")
    }

    fn read(text: &str) -> Export {
        read_bytes(text.as_bytes()).expect("an export")
    }

    /// spec 014 FR63: the table is what stock Lean's releases have, asked of the one that slean targets and of each that elan has here and that a
    /// line names. Where a line is missing or another one, the error has the lines that such a release would have.
    #[test]
    fn the_table_is_the_releases_own() {
        let target = slean_test_env::LEAN_VERSION;
        let mut releases: BTreeSet<&str> = (RELEASES.lines())
            .filter_map(|l| l.split('\t').nth(2)?.strip_prefix('v'))
            .collect();
        releases.insert(target);
        for release in releases {
            let dir = match release == target {
                true => slean_test_env::stock_lean(),
                false => slean_test_env::stock_that_elan_has(release),
            };
            let Some(dir) = dir else { continue };
            let (made, steps) = digests(&read(&written_by(&dir)));
            assert!(steps <= MOST / 2, "{release}: {steps} steps");
            for (name, digest) in &made {
                assert!(
                    is_a_release_s(name, digest),
                    "not in own.tsv: {name}\t{digest}\tv{release}"
                );
            }
            let named = RELEASES
                .lines()
                .filter_map(|l| l.strip_suffix(&format!("\tv{release}")));
            for line in named {
                let made = made
                    .iter()
                    .any(|(name, digest)| line == format!("{name}\t{digest}"));
                assert!(made, "in own.tsv, and v{release} has another: {line}");
            }
        }
    }

    /// spec 014 FR63: a digest says of a level what it is, not how it's put, and nothing of what the universe parameters are called: with the two sides of
    /// each `max` the other way round, or with other names for the parameters, the definitions that stock Lean writes are its own as before. (GitHub #69: with one
    /// `max` turned round, `2 ^ 8388610 % 3` was worked out by unfolding, in more than 6 GB.)
    #[test]
    fn a_digest_goes_by_what_a_level_is() {
        let Some(dir) = slean_test_env::stock_lean() else {
            return;
        };
        let text = written_by(&dir);
        let (right, _) = digests(&read(&text));
        let turned: Vec<String> = text.lines().map(turned_round).collect();
        let other = turned.join("\n");
        assert!(turned.iter().zip(text.lines()).any(|(a, b)| a != b));
        assert_eq!(digests(&read(&other)).0, right, "each `max` turned round");
        let params = params(&text);
        let renamed = |l: &str| match params
            .iter()
            .any(|p| l.starts_with(&format!("{{\"in\":{p},")))
        {
            true => l.replace("\"str\":\"", "\"str\":\"another_"),
            false => l.to_owned(),
        };
        let other: Vec<String> = text.lines().map(renamed).collect();
        assert!(params.len() > 1 && other.iter().zip(text.lines()).any(|(a, b)| a != b));
        assert_eq!(
            digests(&read(&other.join("\n"))).0,
            right,
            "other parameters' names"
        );
    }

    /// The line of an export with a `max` in it, its two sides the other way round; another line as it is.
    fn turned_round(line: &str) -> String {
        let sides = line.split_once("\"max\":[").and_then(|(to, rest)| {
            let (sides, end) = rest.split_once(']')?;
            let (a, b) = sides.split_once(',')?;
            Some(format!("{to}\"max\":[{b},{a}]{end}"))
        });
        sides.unwrap_or_else(|| line.to_owned())
    }

    /// The names, by their numbers, that are universe parameters in an export.
    fn params(text: &str) -> BTreeSet<&str> {
        let param = |l: &'_ str| -> Option<(usize, usize)> {
            let at = l.find("\"param\":")? + 8;
            Some((
                at,
                at + l[at..].bytes().take_while(u8::is_ascii_digit).count(),
            ))
        };
        (text.lines())
            .filter_map(|l| param(l).map(|(from, to)| &l[from..to]))
            .collect()
    }

    /// spec 014 FR63, spec 006 FR19: what's written of a level is what `proofs/kernel-levels` proves to be one text for two levels if and only if they're the same
    /// universe for all values of the parameters (`Meaning.lean`): its model says the same of each of these levels, made at random; and two of them have one number
    /// in a constant's text if and only if that's the same.
    #[test]
    fn a_level_is_written_as_the_proof_says() {
        let store = Store::new();
        let (mut levels, mut asked) = (vec![LevelId::ZERO], Vec::new());
        let mut nodes = String::from("level 0 0 zero\n");
        let mut names = Vec::new();
        {
            let mut s = store.builder();
            for i in 0..5 {
                names.push(s.mk_name_from_dotted(&format!("u{i}")));
            }
            for case in 0..300 {
                let r = &mut Random::of_case(69, case);
                let mut made = vec![LevelId::ZERO];
                for _ in 0..2 + r.below(24) {
                    let (a, b) = (*r.pick(&made), *r.pick(&made));
                    let (l, node) = match r.below(9) {
                        0..=2 => (s.mk_succ(a), format!("succ {}", a.0)),
                        3..=4 => (s.mk_max(a, b), format!("max {} {}", a.0, b.0)),
                        5..=6 => (s.mk_imax(a, b), format!("imax {} {}", a.0, b.0)),
                        _ => {
                            let i = r.below(names.len());
                            (s.mk_param(names[i]), format!("param {i}"))
                        }
                    };
                    if !levels.contains(&l) {
                        levels.push(l);
                        let has_param = u8::from(s.level(l).has_param());
                        nodes += &format!("level {} {has_param} {node}\n", l.0);
                    }
                    made.push(l);
                }
                // (now and then one twice, or one of the level's isn't among them)
                let params: Vec<usize> = (0..r.below(5)).map(|_| r.below(names.len())).collect();
                asked.push((params, made));
            }
        }
        let st = store.freeze();
        let (mut one, mut two) = (0, 0);
        for (params, made) in asked {
            let mut text = Text {
                left: MOST,
                params: params.iter().map(|&i| names[i]).collect(),
                ..Text::default()
            };
            let mut before: Vec<(Vec<Parts>, u32)> = Vec::new();
            for l in made {
                nodes += &format!("meaning {}", l.0);
                params.iter().for_each(|i| nodes += &format!(" {i}"));
                nodes += " says";
                let (is, n) = (text.meaning(&st, l), text.level(&st, l));
                let Some((is, n)) = is.zip(n) else {
                    nodes += " none\n";
                    continue;
                };
                for p in &is {
                    let plus = p.plus.iter().enumerate();
                    let plus = plus.filter_map(|(i, k)| Some(format!("{i}+{}", (*k)?)));
                    nodes += &format!(" {}/{}", p.number, plus.collect::<Vec<_>>().join(","));
                }
                nodes += "\n";
                for (other, m) in &before {
                    assert_eq!(*other == is, *m == n, "{l:?} with {params:?}");
                    *if *m == n { &mut one } else { &mut two } += 1;
                }
                before.push((is, n));
            }
        }
        let (theorems, said) = slean_test_env::tied("kernel-levels", &nodes);
        assert!(
            theorems.iter().any(|t| t.contains("meaning_iff")),
            "{theorems:?}"
        );
        println!("{said}{one} pairs have one text, {two} have two");
        assert!(said.ends_with("; 0 differ\n"), "{said}");
        assert!(one > 500 && two > 500, "{one}, {two}");
    }

    /// spec 014 FR63: a digest says all that a constant means. What stock Lean writes is changed in one place at a time that means something: in a
    /// constant's name, a level, a term, a type, a value, a universe parameter, a constructor. (All 15,500 of them take 90 s; one in [`EACH`] is asked here.)
    #[test]
    fn a_digest_sees_every_change() {
        const EACH: usize = 11;
        let Some(dir) = slean_test_env::stock_lean() else {
            return;
        };
        let text = written_by(&dir);
        let (right, _) = digests(&read(&text));
        let lines: Vec<&str> = text.lines().collect();
        // (behind the last definition only the types' own lines say something that a digest has)
        let params = params(&text);
        let is_definition = |l: &&str| l.starts_with("{\"def\"") || l.starts_with("{\"thm\"");
        let last = lines.iter().rposition(is_definition).expect("a definition");
        let (before, behind) = lines.split_at(last + 1);
        let behind = behind.iter().filter(|l| l.starts_with("{\"inductive\""));
        // (what a universe parameter is called says nothing)
        let is_params = |l: &&&str| {
            let mut of = params.iter();
            of.any(|p| l.starts_with(&format!("{{\"in\":{p},")))
        };
        let changes: Vec<_> = (before.iter().chain(behind))
            .filter(|l| !is_params(l))
            .flat_map(|line| changes(line).into_iter().map(move |to| (*line, to)))
            .collect();
        let levels = spelled_levels(&text);
        let (mut seen, mut same) = (0, 0);
        for (line, to) in changes.iter().step_by(EACH) {
            // (a line of another number, or a name that's there already: no export)
            let Ok(export) = read_bytes(text.replacen(line, to, 1).as_bytes()) else {
                continue;
            };
            if crate::build_env(&export.store, &export.decls).is_err() {
                continue;
            }
            if says_the_same(&levels, &spelled_levels(&text.replacen(line, to, 1))) {
                same += 1;
                continue;
            }
            assert_ne!(digests(&export).0, right, "{line} was changed to {to}");
            seen += 1;
        }
        assert!(same < seen / 100, "{same} of {seen} change no level");
        // (at least half of those that are asked: a release's file has more or fewer of them)
        assert!(
            2 * seen > changes.len() / EACH,
            "{seen} of {} changes",
            changes.len()
        );
    }

    /// A level as it's written in an export, with its parameters' names.
    #[derive(Clone, PartialEq, Debug)]
    enum Spelled {
        Zero,
        Succ(Box<Spelled>),
        Max(Box<[Spelled; 2]>),
        IMax(Box<[Spelled; 2]>),
        Param(String),
    }

    impl Spelled {
        /// The universe that it is, where the parameters have these values.
        fn is(&self, values: &BTreeMap<&str, u32>) -> u32 {
            match self {
                Spelled::Zero => 0,
                Spelled::Succ(a) => a.is(values) + 1,
                Spelled::Max(ab) => ab[0].is(values).max(ab[1].is(values)),
                Spelled::IMax(ab) => match ab[1].is(values) {
                    0 => 0,
                    b => ab[0].is(values).max(b),
                },
                Spelled::Param(n) => values[n.as_str()],
            }
        }
        fn params<'a>(&'a self, out: &mut BTreeSet<&'a str>) {
            match self {
                Spelled::Zero => {}
                Spelled::Succ(a) => a.params(out),
                Spelled::Max(ab) | Spelled::IMax(ab) => ab.iter().for_each(|a| a.params(out)),
                Spelled::Param(n) => {
                    out.insert(n);
                }
            }
        }
    }

    /// The levels of an export that its terms name, in the terms' order.
    fn spelled_levels(text: &str) -> Vec<Spelled> {
        let mut levels: BTreeMap<String, Spelled> = [("0".to_owned(), Spelled::Zero)].into();
        let mut named = Vec::new();
        let list = |l: &str, key: &str| -> Option<Vec<String>> {
            let rest = l.split_once(&format!("\"{key}\":["))?.1.split_once(']')?.0;
            Some(
                rest.split(',')
                    .filter(|n| !n.is_empty())
                    .map(str::to_owned)
                    .collect(),
            )
        };
        let one = |l: &str, key: &str| -> Option<String> {
            let rest = l.split_once(&format!("\"{key}\":"))?.1;
            Some(rest.chars().take_while(char::is_ascii_digit).collect())
        };
        for l in text.lines() {
            if let Some(id) = l.starts_with("{\"il\":").then(|| one(l, "il")).flatten() {
                let two =
                    |ab: Vec<String>| Box::new([levels[&ab[0]].clone(), levels[&ab[1]].clone()]);
                let is = match (
                    list(l, "max"),
                    list(l, "imax"),
                    one(l, "succ"),
                    one(l, "param"),
                ) {
                    (Some(ab), ..) => Spelled::Max(two(ab)),
                    (_, Some(ab), ..) => Spelled::IMax(two(ab)),
                    (_, _, Some(a), _) => Spelled::Succ(Box::new(levels[&a].clone())),
                    (.., n) => Spelled::Param(n.expect("a parameter's name")),
                };
                levels.insert(id, is);
            } else if let Some(us) = list(l, "us").or_else(|| Some(vec![one(l, "sort")?])) {
                named.extend(us.iter().filter_map(|u| levels.get(u).cloned()));
            }
        }
        named
    }

    /// Whether the terms of two exports name the same universes, one by one, whatever the parameters are, and not in the same words: for each value up to 5 of each
    /// parameter, which is more than these levels add to one.
    fn says_the_same(a: &[Spelled], b: &[Spelled]) -> bool {
        let same = |a: &Spelled, b: &Spelled| {
            let mut params = BTreeSet::new();
            (a.params(&mut params), b.params(&mut params));
            let all = 6usize.pow(params.len() as u32);
            a == b
                || (0..all).all(|mut n| {
                    let value = |p| {
                        let v = (n % 6) as u32;
                        n /= 6;
                        (p, v)
                    };
                    let values = params.iter().copied().map(value).collect();
                    a.is(&values) == b.is(&values)
                })
        };
        a != b && a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b))
    }

    /// `line` with one of its places changed, for each place that means something.
    fn changes(line: &str) -> Vec<String> {
        // What stands at these says nothing: a line's own number, a bound variable's name, what the kernel works out itself (a recursor whole).
        const NOTHING: [&str; 16] = [
            "in",
            "ie",
            "il",
            "binderInfo",
            "nondep",
            "all",
            "hints",
            "safety",
            "numIndices",
            "numNested",
            "cidx",
            "numFields",
            "induct",
            "isRec",
            "isUnsafe",
            "isReflexive",
        ];
        let is_binder = ["\"lam\"", "\"forallE\"", "\"letE\""]
            .iter()
            .any(|k| line.contains(k));
        let (said, ctors) = (line.split("\"recs\"").next(), line.find("\"ctors\":[{"));
        let said = said.unwrap_or_default();
        let mut out = Vec::new();
        let (mut key, mut at) = ("", 0);
        while at < said.len() {
            let rest = &said[at..];
            let c = rest.as_bytes()[0];
            if c == b'"' {
                let end = at + 2 + rest[1..].find('"').expect("an end");
                let text = &said[at + 1..end - 1];
                if said[end..].starts_with(':') {
                    key = text;
                } else if matches!(key, "str" | "natVal") {
                    out.push(format!("{}1{}", &said[..end - 1], &line[end - 1..]));
                }
                at = end;
            } else if c.is_ascii_digit() {
                let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
                let n: u64 = rest[..digits].parse().expect("a number");
                let nothing = NOTHING.contains(&key)
                    || is_binder && key == "name"
                    // a proof; a constructor's parameters are its type's
                    || key == "value" && line.contains("\"thm\"")
                    || key == "numParams" && ctors.is_some_and(|c| c < at);
                if !nothing {
                    for n in [n.checked_add(1), n.checked_sub(1)].into_iter().flatten() {
                        out.push(format!("{}{n}{}", &line[..at], &line[at + digits..]));
                    }
                }
                at += digits;
            } else {
                at += 1;
            }
        }
        out
    }

    /// spec 014 FR63: what is larger than a release's own is refused soon, whatever it's made of: definitions that name one another, a long term,
    /// one without a node of its own, and a level whose parts are the same one time and again.
    #[test]
    fn what_is_too_large_is_no_release_s_own() {
        const HEAD: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"Nat"}}
{"in":2,"str":{"pre":1,"str":"div"}}
{"ie":0,"sort":0}"#;
        let def = |name: u32, value: u32| {
            format!(
                r#"{{"def":{{"all":[{name}],"hints":"abbrev","levelParams":[],"name":{name},"safety":"safe","type":0,"value":{value}}}}}"#
            )
        };
        let mut chain = vec![HEAD.to_owned(), def(1, 0)];
        for i in 1..=50_000 {
            // (each definition names the one before it)
            let (before, name) = (if i == 1 { 1 } else { i + 1 }, i + 2);
            chain.push(format!(r#"{{"in":{name},"num":{{"i":{i},"pre":1}}}}"#));
            chain.push(format!(
                r#"{{"const":{{"name":{before},"us":[]}},"ie":{i}}}"#
            ));
            chain.push(def(if i == 50_000 { 2 } else { name }, i));
        }
        let term = |one: &dyn Fn(u32) -> String| {
            let ones = (1..=300_000).map(one);
            let all = std::iter::once(HEAD.to_owned()).chain(ones);
            all.chain([def(2, 300_000)]).collect::<Vec<_>>()
        };
        let long = term(&|i| format!(r#"{{"app":{{"arg":0,"fn":{}}},"ie":{i}}}"#, i - 1));
        let same = term(&|i| format!(r#"{{"ie":{i},"mdata":{{"data":{{}},"expr":{}}}}}"#, i - 1));
        let mut level = vec![HEAD.to_owned(), r#"{"il":1,"succ":0}"#.into()];
        level.extend((2..=31).map(|i| format!(r#"{{"il":{i},"max":[{0},{0}]}}"#, i - 1)));
        level.extend([r#"{"ie":1,"sort":31}"#.into(), def(2, 1)]);
        for text in [chain, long, same, level] {
            let time = std::time::Instant::now();
            let export = read(&text.join("\n"));
            let env = crate::build_env(&export.store, &export.decls).expect("the constants");
            let of = |n: &NameId| export.store.name_to_string(*n) == "Nat.div";
            let div = env.iter().map(|e| e.info.name()).find(of);
            let mut all = Digests::new(&export.store, &env);
            assert_eq!(all.digest(div.expect("Nat.div")), None);
            assert!(time.elapsed().as_secs() < 20, "{:?}", time.elapsed());
        }
    }
}
