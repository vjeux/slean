//! Whether a constant of an export is a Lean release's own, with all that it's made of (spec 014 FR63).
//!
//! The kernel computes `Nat.div` and its kin with machine arithmetic, and knows them by their names. In an export a name says nothing: anybody
//! can write a `Nat.div` that is right wherever a checker looks, and 0 elsewhere. So what counts is what the definition *is*: it, each constant
//! that it names, and what those name, have to be those of a Lean release. They're compared by 32 bytes, their digest, and `own.tsv` has the
//! digests of the releases' own.
//!
//! A digest says all that a constant means: its kind, its name, its universe parameters, its type, a definition's value, and all of an
//! inductive type's block that the kernel makes the recursors from. It leaves out what changes no value: a theorem's proof, the names of bound
//! variables, metadata, reducibility hints, and what else an export says of a constant that the kernel works out itself and compares. It leaves out
//! an inductive type's flags, too: the kernel refuses one that isn't true, and without one that could be there a term computes less, but nothing else.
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
    Succ,
    Max,
    IMax,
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
    /// The numbers of the store's terms that are written.
    exprs: FxHashMap<ExprId, u32>,
    /// The constants that the terms name, each once, in the order in which they come.
    named: Vec<NameId>,
    is_named: FxHashSet<NameId>,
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

    fn names(&mut self, st: &'t Frozen, all: &[NameId]) -> Option<u32> {
        let all = all.iter().map(|&n| self.name(st, n));
        let all: Vec<u32> = all.collect::<Option<_>>()?;
        self.list(&all)
    }

    /// The number of a level that is nested no deeper than `most`.
    fn level(&mut self, st: &'t Frozen, l: LevelId, most: usize) -> Option<u32> {
        self.step()?;
        let most = most.checked_sub(1)?;
        let mut two = |is, a, b| {
            let parts = [self.level(st, a, most)?, self.level(st, b, most)?, 0];
            self.node(is, parts)
        };
        match st.level_view(l) {
            LevelView::Zero => Some(0),
            LevelView::Succ(a) => two(Is::Succ, a, LevelId::ZERO),
            LevelView::Max(a, b) => two(Is::Max, a, b),
            LevelView::IMax(a, b) => two(Is::IMax, a, b),
            LevelView::Param(n) => {
                let n = self.name(st, n)?;
                self.node(Is::Param, [n, 0, 0])
            }
            LevelView::MVar(_) => None,
        }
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
                    let l = self.level(st, l, DEEPEST)?;
                    self.node(Is::Sort, [l, 0, 0])
                }
                ExprView::Const(n, ls) => {
                    let n = self.constant(st, n)?;
                    let ls = st.levels(ls).iter().map(|&l| self.level(st, l, DEEPEST));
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
        let params = self.names(st, &c.level_params)?;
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
    use slean_olean::ndjson::{Export, read_bytes};
    use std::collections::BTreeSet;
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
        read_bytes(text.as_bytes(), 1).expect("an export")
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

    /// spec 014 FR63: a digest says all that a constant means. What stock Lean writes is changed in one place at a time that means something: in a
    /// name, a level, a term, a type, a value, a universe parameter, a constructor. (All 15,500 of them take 90 s; one in [`EACH`] is asked here.)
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
        let is_definition = |l: &&str| l.starts_with("{\"def\"") || l.starts_with("{\"thm\"");
        let last = lines.iter().rposition(is_definition).expect("a definition");
        let (before, behind) = lines.split_at(last + 1);
        let behind = behind.iter().filter(|l| l.starts_with("{\"inductive\""));
        let changes: Vec<_> = (before.iter().chain(behind))
            .flat_map(|line| changes(line).into_iter().map(move |to| (*line, to)))
            .collect();
        let mut seen = 0;
        for (line, to) in changes.iter().step_by(EACH) {
            // (a line of another number, or a name that's there already: no export)
            let Ok(export) = read_bytes(text.replacen(line, to, 1).as_bytes(), 1) else {
                continue;
            };
            if crate::build_env(&export.store, &export.decls).is_ok() {
                assert_ne!(digests(&export).0, right, "{line} was changed to {to}");
                seen += 1;
            }
        }
        assert!(seen > 1_000, "{seen} of {} changes", changes.len());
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
