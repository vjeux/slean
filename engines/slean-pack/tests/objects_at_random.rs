//! spec 017 FR50: whatever a module's entries hold comes back as it was. Objects made at random, many of which look like a name, a level, an expression or an
//! expression's metadata, and some of these aren't one that Lean makes: another hash, a flag that is none, a number written in another way, a field too many.
//! What each file has to come back as is worked out without slean-pack, by slean-olean's compactor.

use slean_base::names::{self, Part as NamePart};
use slean_base::number::Natural;
use slean_base::random::Random;
use slean_base::term_data::{self, Levels};
use slean_base::{lean_release, name};
use slean_olean::image::{Image, Part};
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_pack::adapter;
use slean_pack::form::own::Official;
use slean_pack::format::Profile;
use slean_pack::raw::Pack;

type C = Child<usize>;

enum Thing {
    Ctor(u8, Vec<C>, Vec<u8>),
    Array(Vec<C>),
    Numbers(u8, Vec<u8>),
    Text(String),
    Big(bool, Vec<u64>),
    Thunk(C),
    Task(C),
}

/// Objects, each behind those that it holds, and of each how many times it's held.
struct Things {
    all: Vec<Thing>,
    held: Vec<usize>,
}

impl ObjGraph for Things {
    type Id = usize;
    fn node(&self, id: usize) -> slean_olean::Result<Node<'_, usize>> {
        Ok(match &self.all[id] {
            Thing::Ctor(tag, fields, scalars) => Node::Ctor {
                tag: *tag,
                fields: fields.clone(),
                scalars,
            },
            Thing::Array(all) => Node::Array(all.clone()),
            Thing::Numbers(size, data) => Node::ScalarArray(*size, data),
            Thing::Text(text) => Node::String(text.as_bytes(), text.chars().count() as u64),
            Thing::Big(below_0, limbs) => Node::Mpz(*below_0, limbs.clone()),
            Thing::Thunk(c) => Node::Thunk(*c),
            Thing::Task(c) => Node::Task(*c),
        })
    }
    fn held_once(&self, id: usize) -> bool {
        self.held[id] == 1
    }
}

/// Makes objects, and keeps those of a kind that it has made, with what whoever holds them goes by: a name's hash, a level's or an expression's word.
struct Maker {
    r: Random,
    things: Things,
    names: Vec<(C, u64)>,
    levels: Vec<(C, u64)>,
    exprs: Vec<(C, u64)>,
    values: Vec<C>,
}

fn boxed(n: u64) -> C {
    Child::Scalar(n << 1 | 1)
}

const TEXTS: [&str; 9] = [
    "",
    "a",
    "b",
    "Lean",
    "instMul",
    "é→∀",
    "a\0b",
    "_private",
    "a text that is longer than what fits into a word",
];

impl Things {
    fn add(&mut self, thing: Thing) -> C {
        let held: Vec<C> = match &thing {
            Thing::Ctor(_, all, _) | Thing::Array(all) => all.clone(),
            Thing::Thunk(c) | Thing::Task(c) => vec![*c],
            Thing::Numbers(..) | Thing::Text(_) | Thing::Big(..) => Vec::new(),
        };
        for c in held {
            if let Child::Obj(id) = c {
                self.held[id] += 1;
            }
        }
        self.all.push(thing);
        self.held.push(0);
        Child::Obj(self.all.len() - 1)
    }
}

impl Maker {
    fn add(&mut self, thing: Thing) -> C {
        self.things.add(thing)
    }

    /// A constructor's object as Lean makes it, or, one time in 24, another one that's like it.
    fn ctor(&mut self, mut tag: u8, mut fields: Vec<C>, mut scalars: Vec<u8>) -> C {
        if self.r.chance(1, 24) {
            match self.r.below(7) {
                0 => tag = self.r.below(14u64) as u8,
                1 => fields.push(boxed(0)),
                2 => _ = fields.pop(),
                3 => scalars.extend([0; 8]),
                4 if !scalars.is_empty() => {
                    let i = self.r.below(scalars.len());
                    scalars[i] ^= 1 << self.r.below(8u32);
                }
                5 if !fields.is_empty() => {
                    let i = self.r.below(fields.len());
                    let other = self.r.bits();
                    fields[i] = Child::Scalar(other | 1);
                }
                _ if !fields.is_empty() => {
                    let i = self.r.below(fields.len());
                    if let Some(other) =
                        (!self.values.is_empty()).then(|| *self.r.pick(&self.values))
                    {
                        fields[i] = other;
                    }
                }
                _ => {}
            }
        }
        // (a constructor without fields and scalars is no object)
        if fields.is_empty() && scalars.is_empty() {
            return boxed(u64::from(tag));
        }
        self.add(Thing::Ctor(tag, fields, scalars))
    }

    fn text(&mut self) -> (C, &'static str) {
        let text = *self.r.pick(&TEXTS);
        (self.add(Thing::Text(text.into())), text)
    }

    /// A natural number: mostly written as Lean writes it.
    fn nat(&mut self) -> (C, Natural) {
        match self.r.below(12) {
            0..=6 => {
                let n = self.r.below(40u64);
                (boxed(n), Natural::from(n))
            }
            7 => {
                let n = *self.r.pick(&[
                    1 << 20,
                    (1 << 20) - 2,
                    u64::from(u32::MAX),
                    1 << 32,
                    1 << 31,
                    (1 << 63) - 1,
                ]);
                (boxed(n), Natural::from(n))
            }
            8 | 9 => {
                let limbs = vec![self.r.bits() | 1 << 63];
                (
                    self.add(Thing::Big(false, limbs.clone())),
                    Natural::from_limbs(limbs),
                )
            }
            10 => {
                let limbs = vec![self.r.bits(), self.r.bits() | 1];
                (
                    self.add(Thing::Big(false, limbs.clone())),
                    Natural::from_limbs(limbs),
                )
            }
            // (one with a limb too many, one that has room in a word, one below zero, and 0)
            _ => {
                let limbs = self
                    .r
                    .pick(&[vec![1, 1, 0], vec![7], vec![], vec![1, 1]])
                    .clone();
                // (0 has no sign: a number has its sign with how many limbs it has)
                let below_0 = !limbs.is_empty() && self.r.chance(1, 4);
                (
                    self.add(Thing::Big(below_0, limbs.clone())),
                    Natural::from_limbs(limbs),
                )
            }
        }
    }

    fn int(&mut self) -> C {
        match self.r.below(8) {
            0..=3 => {
                let n = *self.r.pick(&[0, 5, -1, -70_000, i32::MAX, i32::MIN]);
                boxed(u64::from(n as u32))
            }
            4 => {
                let limbs = *self.r.pick(&[1u64 << 31, (1 << 31) + 1, u64::MAX]);
                let below_0 = self.r.chance(1, 2);
                self.add(Thing::Big(below_0, vec![limbs]))
            }
            5 => {
                let limbs = vec![self.r.bits(), 1];
                let below_0 = self.r.chance(1, 2);
                self.add(Thing::Big(below_0, limbs))
            }
            // (not as Lean writes them: the sign over the whole word, and a small one as an object)
            6 => boxed(-5i64 as u64),
            _ => self.add(Thing::Big(true, vec![5])),
        }
    }

    fn list(&mut self, all: Vec<C>) -> C {
        all.into_iter()
            .rev()
            .fold(boxed(0), |rest, c| self.ctor(1, vec![c, rest], vec![]))
    }

    fn name(&mut self, deep: u32) -> (C, u64) {
        if deep == 0 || self.r.chance(1, 5) {
            return (boxed(0), names::ANONYMOUS_HASH);
        }
        if !self.names.is_empty() && self.r.chance(1, 2) {
            return *self.r.pick(&self.names);
        }
        let (prefix, above) = self.name(deep - 1);
        let (tag, part, hash) = if self.r.chance(2, 3) {
            let (c, text) = self.text();
            (1, c, names::hash(above, NamePart::Str(text)))
        } else {
            let (c, n) = self.nat();
            let hash = match n.to_u64() {
                Some(n) => names::hash(above, NamePart::Num(n)),
                None => names::hash(above, NamePart::Big(&n.to_string())),
            };
            (2, c, hash)
        };
        let made = (
            self.ctor(tag, vec![prefix, part], hash.to_le_bytes().into()),
            hash,
        );
        self.names.push(made);
        made
    }

    fn level(&mut self, deep: u32) -> (C, u64) {
        if deep == 0 || self.r.chance(1, 5) {
            return (boxed(0), term_data::LEVEL_ZERO);
        }
        if !self.levels.is_empty() && self.r.chance(1, 2) {
            return *self.r.pick(&self.levels);
        }
        let tag = 1 + self.r.below(5u64) as u8;
        let (fields, word) = match tag {
            1 => {
                let (a, x) = self.level(deep - 1);
                (vec![a], term_data::level_succ(x))
            }
            2 | 3 => {
                let ((a, x), (b, y)) = (self.level(deep - 1), self.level(deep - 1));
                let of = if tag == 2 {
                    term_data::level_max
                } else {
                    term_data::level_imax
                };
                (vec![a, b], of(x, y))
            }
            _ => {
                let (n, hash) = self.name(3);
                let of = if tag == 4 {
                    term_data::level_param
                } else {
                    term_data::level_mvar
                };
                (vec![n], Ok(of(hash)))
            }
        };
        let word = word.expect("not that deep");
        let made = (self.ctor(tag, fields, word.to_le_bytes().into()), word);
        self.levels.push(made);
        made
    }

    fn expr(&mut self, deep: u32) -> (C, u64) {
        if !self.exprs.is_empty() && (deep == 0 || self.r.chance(1, 3)) {
            return *self.r.pick(&self.exprs);
        }
        let tag = match deep {
            0 => self.r.below(5u64) as u8,
            _ => self.r.below(12u64) as u8,
        };
        let mut flag = None;
        let (fields, word) = match tag {
            0 => {
                let (c, n) = self.nat();
                // (what Lean makes no word of has some other one)
                let word = n.to_u64().and_then(|n| term_data::expr_bvar(n).ok());
                (vec![c], word.unwrap_or(1234))
            }
            1 | 2 => {
                let (n, hash) = self.name(3);
                let of = if tag == 1 {
                    term_data::expr_fvar
                } else {
                    term_data::expr_mvar
                };
                (vec![n], of(hash))
            }
            3 => {
                let (l, x) = self.level(3);
                (vec![l], term_data::expr_sort(x))
            }
            4 => {
                let (n, hash) = self.name(3);
                let its: Vec<(C, u64)> = (0..self.r.below(4)).map(|_| self.level(2)).collect();
                let all = its.iter().fold(Levels::NONE, |all, (_, x)| all.and(*x));
                let its = self.list(its.into_iter().map(|l| l.0).collect());
                (vec![n, its], term_data::expr_const(hash, all))
            }
            5 => {
                let ((f, x), (a, y)) = (self.expr(deep - 1), self.expr(deep - 1));
                (vec![f, a], term_data::expr_app(x, y))
            }
            6 | 7 => {
                let ((n, _), (t, x), (b, y)) =
                    (self.name(2), self.expr(deep - 1), self.expr(deep - 1));
                let kinds = if self.r.chance(1, 8) { 6 } else { 4 };
                flag = Some(self.r.below(kinds) as u8);
                let of = if tag == 6 {
                    term_data::expr_lam
                } else {
                    term_data::expr_forall
                };
                (vec![n, t, b], of(x, y))
            }
            8 => {
                let (n, _) = self.name(2);
                let [(t, x), (v, y), (b, z)] = [0; 3].map(|_| self.expr(deep - 1));
                let kinds = if self.r.chance(1, 8) { 4 } else { 2 };
                let have = self.r.below(kinds) as u8;
                flag = Some(have);
                (vec![n, t, v, b], term_data::expr_let(x, y, z, have == 1))
            }
            9 => {
                let (tag, c, hash) = if self.r.chance(1, 2) {
                    let (c, n) = self.nat();
                    (0, c, term_data::nat_literal(n.limbs()))
                } else {
                    let (c, text) = self.text();
                    (1, c, slean_base::hash::string_hash(text.as_bytes()))
                };
                (
                    vec![self.ctor(tag, vec![c], vec![])],
                    term_data::expr_lit(hash),
                )
            }
            10 => {
                let (m, (e, x)) = (self.mdata(), self.expr(deep - 1));
                (vec![m, e], term_data::expr_mdata(x))
            }
            _ => {
                let ((s, hash), (i, n), (e, x)) = (self.name(3), self.nat(), self.expr(deep - 1));
                // (Lean has no such expression with a larger number: its word is any)
                let word = n.to_u64().map(|n| term_data::expr_proj(hash, n, x));
                (vec![s, i, e], word.unwrap_or_default())
            }
        };
        let mut scalars = word.to_le_bytes().to_vec();
        scalars.extend(flag);
        // (in whole words, or as Lean's own allocator has it)
        if flag.is_some() && self.r.chance(1, 2) {
            scalars.resize(16, 0);
        }
        let made = (self.ctor(tag, fields, scalars), word);
        self.exprs.push(made);
        made
    }

    fn mdata(&mut self) -> C {
        let mut all = Vec::new();
        for _ in 0..self.r.below(4) {
            let (key, _) = self.name(2);
            let tag = self.r.below(6u64) as u8;
            let value = match tag {
                0 => self.text().0,
                1 => {
                    let mut flag = vec![0; 8];
                    flag[0] = self.r.below(2u64) as u8;
                    let value = self.ctor(1, vec![], flag);
                    all.push(self.add(Thing::Ctor(0, vec![key, value], vec![])));
                    continue;
                }
                2 => self.name(3).0,
                3 => self.nat().0,
                4 => self.int(),
                _ => self.syntax(3),
            };
            let value = self.ctor(tag, vec![value], vec![]);
            all.push(self.ctor(0, vec![key, value], vec![]));
        }
        self.list(all)
    }

    fn substring(&mut self) -> C {
        let its = vec![self.text().0, self.nat().0, self.nat().0];
        self.ctor(0, its, vec![])
    }

    fn info(&mut self) -> C {
        match self.r.below(3) {
            0 => {
                let its = vec![
                    self.substring(),
                    self.nat().0,
                    self.substring(),
                    self.nat().0,
                ];
                self.ctor(0, its, vec![])
            }
            1 => {
                let its = vec![self.nat().0, self.nat().0];
                let mut flag = vec![0; 8];
                flag[0] = self.r.below(2u64) as u8;
                self.ctor(1, its, flag)
            }
            _ => boxed(2),
        }
    }

    fn syntax(&mut self, deep: u32) -> C {
        match self.r.below(if deep == 0 { 3 } else { 5 }) {
            0 => boxed(0),
            1 => {
                let its = vec![self.info(), self.text().0];
                self.ctor(2, its, vec![])
            }
            2 => {
                let (info, text, (name, _)) = (self.info(), self.substring(), self.name(3));
                let mut all = Vec::new();
                for _ in 0..self.r.below(3) {
                    let (name, _) = self.name(3);
                    all.push(if self.r.chance(1, 2) {
                        self.ctor(0, vec![name], vec![])
                    } else {
                        let fields = (0..self.r.below(3)).map(|_| self.text().0).collect();
                        let fields = self.list(fields);
                        self.ctor(1, vec![name, fields], vec![])
                    });
                }
                let all = self.list(all);
                self.ctor(3, vec![info, text, name, all], vec![])
            }
            _ => {
                let args = (0..self.r.below(4))
                    .map(|_| self.syntax(deep - 1))
                    .collect();
                let its = vec![self.info(), self.name(3).0, self.add(Thing::Array(args))];
                self.ctor(1, its, vec![])
            }
        }
    }

    /// An expression whose metadata has the syntax `c`.
    fn with_syntax(&mut self, c: C) -> C {
        let value = self.add(Thing::Ctor(5, vec![c], vec![]));
        let pair = self.add(Thing::Ctor(0, vec![boxed(0), value], vec![]));
        let all = self.add(Thing::Ctor(1, vec![pair, boxed(0)], vec![]));
        let below = term_data::expr_bvar(0).expect("a word");
        let e = self.add(Thing::Ctor(0, vec![boxed(0)], below.to_le_bytes().into()));
        let word = term_data::expr_mdata(below);
        self.add(Thing::Ctor(10, vec![all, e], word.to_le_bytes().into()))
    }

    fn value(&mut self, deep: u32) -> C {
        if deep == 0 && !self.values.is_empty() {
            return *self.r.pick(&self.values);
        }
        let deep = deep.saturating_sub(1);
        let made = match self.r.below(16) {
            0 => self.name(5).0,
            1 => self.level(4).0,
            2..=5 => self.expr(6).0,
            6 => self.mdata(),
            7 => self.syntax(4),
            8 => self.nat().0,
            9 => self.int(),
            10 => self.text().0,
            11 => {
                let size = *self.r.pick(&[1u8, 2, 4, 8]);
                let data = (0..u64::from(size) * self.r.below(5u64))
                    .map(|_| self.r.bits() as u8)
                    .collect();
                self.add(Thing::Numbers(size, data))
            }
            12 => {
                let c = self.value(deep);
                let thing = if self.r.chance(1, 2) {
                    Thing::Thunk(c)
                } else {
                    Thing::Task(c)
                };
                self.add(thing)
            }
            13 => {
                let all = (0..self.r.below(6)).map(|_| self.value(deep)).collect();
                self.add(Thing::Array(all))
            }
            _ => {
                let fields = (0..self.r.below(5)).map(|_| self.value(deep)).collect();
                let scalars = (0..8 * self.r.below(3))
                    .map(|_| self.r.bits() as u8)
                    .collect();
                let tag = *self.r.pick(&[0, 1, 2, 3, 100, 243]);
                self.ctor(tag, fields, scalars)
            }
        };
        self.values.push(made);
        made
    }
}

impl Maker {
    /// The constructor's object that it says.
    fn exactly(&mut self, tag: u8, fields: Vec<C>, scalars: Vec<u8>) -> C {
        self.add(Thing::Ctor(tag, fields, scalars))
    }

    /// A list of names.
    fn some_names(&mut self) -> C {
        let all = (0..self.r.below(4)).map(|_| self.name(3).0).collect();
        self.list(all)
    }

    /// A constant's `ConstantInfo`, of any kind, and its name.
    fn constant(&mut self) -> (C, C) {
        let (name, params, ty) = (self.name(3).0, self.some_names(), self.expr(3).0);
        let val = self.ctor(0, vec![name, params, ty], vec![]);
        // (a number that a constant has is one of 63 bits)
        let count = |m: &mut Maker| boxed(m.r.bits() >> (1 + m.r.below(63u32)));
        let kind = self.r.below(8u64) as u8;
        let flags = |m: &mut Maker, n: usize| {
            let mut all: Vec<u8> = (0..n).map(|_| m.r.below(2u32) as u8).collect();
            // (as they lie in memory, or by themselves)
            if m.r.chance(3, 4) {
                all.resize(8, 0);
            }
            all
        };
        let (fields, scalars) = match kind {
            0 | 4 => (vec![val], flags(self, 1)),
            1 => {
                let hints = match self.r.below(3) {
                    0 => boxed(0),
                    1 => boxed(1),
                    _ => {
                        let height = (self.r.bits() as u32).to_le_bytes().to_vec();
                        self.ctor(2, vec![], height)
                    }
                };
                (
                    vec![val, self.expr(3).0, hints, self.some_names()],
                    flags(self, 1),
                )
            }
            2 => (vec![val, self.expr(3).0, self.some_names()], vec![]),
            3 => (vec![val, self.expr(3).0, self.some_names()], flags(self, 1)),
            5 => {
                let [params, indices, nested] = [(); 3].map(|()| count(self));
                let (all, ctors) = (self.some_names(), self.some_names());
                (
                    vec![val, params, indices, all, ctors, nested],
                    flags(self, 3),
                )
            }
            6 => {
                let [at, params, fields] = [(); 3].map(|()| count(self));
                (
                    vec![val, self.name(3).0, at, params, fields],
                    flags(self, 1),
                )
            }
            _ => {
                let rule = |m: &mut Maker| {
                    let fields = vec![m.name(3).0, count(m), m.expr(3).0];
                    m.ctor(0, fields, vec![])
                };
                let rules = (0..self.r.below(3)).map(|_| rule(self)).collect();
                let (all, rules) = (self.some_names(), self.list(rules));
                let [a, b, c, d] = [(); 4].map(|()| count(self));
                (vec![val, all, a, b, c, d, rules], flags(self, 2))
            }
        };
        let of_its_kind = self.ctor(0, fields, scalars);
        (name, self.ctor(kind, vec![of_its_kind], vec![]))
    }
}

fn maker(r: Random) -> Maker {
    let things = Things {
        all: Vec::new(),
        held: Vec::new(),
    };
    let (names, levels, exprs, values) = Default::default();
    Maker {
        r,
        things,
        names,
        levels,
        exprs,
        values,
    }
}

/// The objects of `m`, and a `ModuleData` (Lean v4.37: imports, constNames, constants, extraConstNames, entries, the trees of both lists of names, then `isModule`)
/// with an extension for each of `entries`, which has these. (`none` stands for the trees: slean makes them itself, [`with_trees`] for what's to come back.)
fn module_of(m: Maker, entries: Vec<Vec<C>>) -> (Things, C) {
    module_with(m, vec![], entries, Maker::exactly)
}

/// The same with these constants, each behind its name. `make` makes the `ModuleData`.
fn module_with(
    mut m: Maker,
    constants: Vec<(C, C)>,
    entries: Vec<Vec<C>>,
    make: fn(&mut Maker, u8, Vec<C>, Vec<u8>) -> C,
) -> (Things, C) {
    let mut pairs = Vec::new();
    for its in entries {
        let text = m.add(Thing::Text("ext".into()));
        let hash = names::hash(names::ANONYMOUS_HASH, NamePart::Str("ext"));
        let ext = m.add(Thing::Ctor(
            1,
            vec![boxed(0), text],
            hash.to_le_bytes().into(),
        ));
        let its = m.add(Thing::Array(its));
        pairs.push(m.add(Thing::Ctor(0, vec![ext, its], vec![])));
    }
    let (nothing, pairs) = (m.add(Thing::Array(vec![])), m.add(Thing::Array(pairs)));
    let (names, constants) = constants.into_iter().unzip();
    let [names, constants] = [names, constants].map(|all| m.add(Thing::Array(all)));
    let root = vec![
        nothing,
        names,
        constants,
        nothing,
        pairs,
        boxed(0),
        boxed(0),
    ];
    let root = make(&mut m, 0, root, vec![0; 8]);
    (m.things, root)
}

/// A module's names, for the trees that `writeModule` puts beside its lists of them (`ModuleData.setupTries`): each with an object of it, and its place in the tree.
struct Names<'a> {
    things: &'a mut Things,
    there: std::collections::HashMap<names::Name, (C, u32)>,
}

impl Names<'_> {
    /// The name that the object `c` is; and it and all above it have an object now.
    fn read(&mut self, c: C) -> names::Name {
        let name = match c {
            Child::Scalar(_) => names::Name::default(),
            Child::Obj(id) => {
                let Thing::Ctor(_, fields, _) = &self.things.all[id] else {
                    panic!("no name")
                };
                let (above, part) = (fields[0], fields[1]);
                let above = self.read(above);
                match part {
                    Child::Scalar(n) => above.with(NamePart::Num(n >> 1)),
                    Child::Obj(id) => match &self.things.all[id] {
                        Thing::Text(text) => above.with(NamePart::Str(text)),
                        Thing::Big(false, limbs) if limbs.len() == 1 => {
                            above.with(NamePart::Num(limbs[0]))
                        }
                        Thing::Big(false, limbs) => {
                            let digits = Natural::from_limbs(limbs.clone()).to_string();
                            above.with(NamePart::Big(&digits))
                        }
                        _ => panic!("no name"),
                    },
                }
            }
        };
        self.there.entry(name.clone()).or_insert((c, 0));
        name
    }
}

impl slean_base::const_trie::Trees for Names<'_> {
    type Name = names::Name;
    type Val = C;
    type Tree = C;
    type Error = std::convert::Infallible;

    fn above(&self, name: &names::Name) -> Result<Option<names::Name>, Self::Error> {
        Ok((!name.is_anonymous()).then(|| name.prefix()))
    }

    fn hash(&self, name: &names::Name, _: u64) -> Result<u64, Self::Error> {
        Ok(name.lean_hash())
    }

    fn place(&mut self, name: &names::Name) -> &mut u32 {
        &mut self.there.get_mut(name).expect("it was read").1
    }

    fn make(&mut self, name: &names::Name, val: Option<C>, below: &[C]) -> Result<C, Self::Error> {
        let name = self.there[name].0;
        if let Some(val) = val.filter(|_| below.is_empty()) {
            return Ok(self.things.add(Thing::Ctor(0, vec![name, val], vec![])));
        }
        let below = self.things.add(Thing::Array(below.to_vec()));
        Ok(self.things.add(match val {
            Some(val) => Thing::Ctor(2, vec![name, val, below], vec![]),
            None => Thing::Ctor(1, vec![name, below], vec![]),
        }))
    }
}

/// The module of these objects, one that slean takes, with the trees of its names.
fn with_trees(mut things: Things, root: C) -> Things {
    let Child::Obj(root) = root else {
        panic!("no module")
    };
    let Thing::Ctor(_, fields, _) = &things.all[root] else {
        panic!("no module")
    };
    let fields = fields.clone();
    let array = |c: C| match c {
        Child::Obj(id) => match &things.all[id] {
            Thing::Array(all) => all.clone(),
            _ => panic!("no array"),
        },
        Child::Scalar(_) => panic!("no array"),
    };
    let (extra, constants) = (array(fields[3]), array(fields[2]));
    let of_extra = extra.into_iter().map(|name| (name, boxed(0))).collect();
    let of_constants = array(fields[1]).into_iter().zip(constants).collect();
    let trees: [Vec<(C, C)>; 2] = [of_constants, of_extra];
    for (i, named) in trees.into_iter().enumerate() {
        let mut names = Names {
            things: &mut things,
            there: Default::default(),
        };
        names.read(boxed(0));
        let named: Vec<_> = named.into_iter().map(|(n, c)| (names.read(n), c)).collect();
        let Ok(tree) = slean_base::const_trie::tree_of(&mut names, Default::default(), named);
        let some = things.add(Thing::Ctor(1, vec![tree], vec![]));
        let Thing::Ctor(_, fields, _) = &mut things.all[root] else {
            unreachable!()
        };
        fields[5 + i] = some;
    }
    things
}

/// The case `i` of `seed`.
fn case(seed: u64, i: u64) -> (Things, C) {
    let mut m = maker(Random::of_case(seed, i));
    let entries = (0..1 + m.r.below(3)).map(|_| (0..m.r.below(12)).map(|_| m.value(4)).collect());
    let entries = entries.collect();
    module_of(m, entries)
}

/// What's the first object that isn't the same in the two files, from their roots on.
fn first_difference(is: &Image, was: &Image) -> String {
    use slean_olean::image::Ptr;
    use slean_olean::writer::ImageGraph;
    let (a, b) = (ImageGraph { img: is }, ImageGraph { img: was });
    let mut todo = vec![(is.parts()[0].root(), was.parts()[0].root(), String::new())];
    let mut seen = std::collections::HashSet::new();
    let mut elsewhere = String::from("the same objects");
    let says = |n: &Node<'_, Ptr>| match n {
        Node::Ctor {
            tag,
            fields,
            scalars,
        } => format!("constructor {tag}, {} fields, {scalars:?}", fields.len()),
        Node::Array(all) => format!("array of {}", all.len()),
        Node::ScalarArray(size, data) => format!("numbers of {size}: {data:?}"),
        Node::String(b, n) => format!("{:?} of {n}", String::from_utf8_lossy(b)),
        Node::Mpz(below_0, limbs) => format!("{below_0} {limbs:?}"),
        Node::Thunk(_) => "thunk".into(),
        Node::Task(_) => "task".into(),
        _ => "something else".into(),
    };
    while let Some((x, y, at)) = todo.pop() {
        if x.is_scalar() || y.is_scalar() {
            if x.0 != y.0 {
                return format!("{at}: {:#x} for {:#x}", x.0, y.0);
            }
            continue;
        }
        if !seen.insert((x.0, y.0)) {
            continue;
        }
        let (n, m) = (a.node(x).expect("an object"), b.node(y).expect("an object"));
        if says(&n) != says(&m) {
            return format!("{at}: {} for {}", says(&n), says(&m));
        }
        if x.0 != y.0 {
            // (what's inside lies before it, and says more)
            elsewhere = format!("{at}: {} lies at {:#x} for {:#x}", says(&n), x.0, y.0);
        }
        let ptr = |c: &Child<Ptr>| match c {
            Child::Scalar(w) => Ptr(*w),
            Child::Obj(p) => *p,
        };
        for (i, (x, y)) in n.children().iter().zip(m.children()).enumerate().rev() {
            todo.push((ptr(x), ptr(y), format!("{at}.{i}")));
        }
    }
    elsewhere
}

/// The module of these objects comes back from its own file, which is the same one made of the objects themselves and of their official file. How many
/// expressions it has, and how many values. (`what`: which module it is, for whoever reads that it doesn't.)
fn comes_back(things: Things, root: C, what: &str) -> (usize, usize) {
    is_refused_or_comes_back(things, root, what).unwrap_or_else(|e| panic!("{what}: {e}"))
}

/// The same of one that slean may refuse: its reason, which is the same whichever way the objects come.
fn is_refused_or_comes_back(things: Things, root: C, what: &str) -> Result<(usize, usize), String> {
    let module = name!("M").into();
    let base =
        slean_olean::writer::base_address(names::hash(names::ANONYMOUS_HASH, NamePart::Str("M")));
    let (lean, githash, flags) = (
        lean_release::VERSION,
        lean_release::GITHASH,
        slean_olean::header::FLAG_GMP,
    );
    let bytes = Compactor::new(base).write_part(&things, root, lean, githash, flags, 4);
    let img = Part::from_vec("M.olean".into(), bytes.expect("a file")).expect("a part");
    let img = Image::from_parts(vec![img]).expect("a module");
    let file = adapter::module_pack(&module, &img, None, Vec::new()).map_err(|e| e.to_string());
    // (of the objects themselves, where nobody comes twice to one that's held once)
    let official = |level| {
        (level == 0).then(|| Official {
            level,
            version: 4,
            flags,
            base_addr: base,
            lean_version: lean.into(),
            githash: githash.into(),
            root,
        })
    };
    let own = adapter::file_of_objects(Profile::Module, &module, &things, official, &[]);
    let own = own.map_err(|(_, e)| e.to_string());
    assert!(
        own == file,
        "{what}: another file of the objects themselves: {:?} {:?}",
        own.err(),
        file.err()
    );
    let pack = Pack::of_bytes(file?).expect("a file");
    let back = adapter::module_files(&pack).unwrap_or_else(|e| panic!("{what}: {e}"));
    // (as Lean's compactor has it, with two things as slean always writes them: a constructor's scalars in whole words, and equal big numbers once)
    let mut whole = with_trees(things, root);
    for thing in &mut whole.all {
        if let Thing::Ctor(_, _, scalars) = thing {
            scalars.resize(scalars.len().next_multiple_of(8), 0);
        }
    }
    let mut to = Compactor::new(base);
    to.share_mpz = true;
    let want = to
        .write_part(&whole, root, lean, githash, flags, 4)
        .expect("a file");
    if back[0].1 != want {
        let image = |b: &Vec<u8>| {
            let part = Part::from_vec("M.olean".into(), b.clone()).expect("a part");
            Image::from_parts(vec![part]).expect("a module")
        };
        let differs = first_difference(&image(&back[0].1), &image(&want));
        panic!(
            "{what}: the file doesn't come back, {} bytes for {}: {differs}",
            back[0].1.len(),
            want.len()
        );
    }
    let terms = slean_pack::terms::TermTables::of(&pack).expect("its terms");
    let typed = (0..).take_while(|e| terms.expr(*e).is_ok()).count();
    Ok((typed, pack.values().expect("its values").len() as usize))
}

/// spec 017 FR50. (`CASES=60000 SEED=7`: more of them, others.)
#[test]
fn whatever_a_module_s_entries_hold_comes_back() {
    let asked = |what: &str, usual: u64| {
        std::env::var(what).map_or(usual, |n| n.parse().expect("a number"))
    };
    let (cases, seed) = (asked("CASES", 1500), asked("SEED", 1));
    let done = slean_base::desks::each(cases as usize, |i| {
        let (things, root) = case(seed, i as u64);
        comes_back(things, root, &format!("SEED={seed}, case {i}"))
    });
    // (there's something to it: both kinds, and many of each, in one of four)
    let some = done
        .iter()
        .filter(|(typed, others)| *typed > 5 && *others > 5)
        .count();
    assert!(some * 4 > done.len(), "{some} of {}", done.len());
}

/// spec 017 FR50: a module's constants come back as they were, whatever objects they are, and so does its `ModuleData`: slean refuses a module with one that no row can say (another tag, a
/// field too many, a byte behind its flags), and never writes a file that says less. (Dec 29, 2026: such a byte was left out, and nobody said so.)
#[test]
fn a_constant_is_refused_or_comes_back() {
    let asked = |what: &str, usual: u64| {
        std::env::var(what).map_or(usual, |n| n.parse().expect("a number"))
    };
    let (cases, seed) = (asked("CASES", 3000), asked("SEED", 1));
    let done = slean_base::desks::each(cases as usize, |i| {
        let mut m = maker(Random::of_case(seed + 1_000_000, i as u64));
        let constants = (0..1 + m.r.below(3)).map(|_| m.constant()).collect();
        let entries = vec![vec![m.value(2)]];
        let (things, root) = module_with(m, constants, entries, Maker::ctor);
        is_refused_or_comes_back(things, root, &format!("SEED={seed}, case {i}")).is_ok()
    });
    // (many of either kind)
    let accepted = done.iter().filter(|is| **is).count();
    assert!(
        accepted * 5 > done.len() && (done.len() - accepted) * 5 > done.len(),
        "{accepted} of {}",
        done.len()
    );
}

/// spec 017 FR50: how deep an entry is doesn't matter, whatever stack the thread has that writes the file: lists, arrays in arrays, names, levels, expressions
/// and a syntax in an expression's metadata, on 512 KiB; each comes back.
#[test]
fn an_entry_is_as_deep_as_it_likes() {
    let deep_one = |what: usize, n: usize| {
        let mut m = maker(Random::new(1));
        let hash = |above: u64| names::hash(above, NamePart::Num(1));
        let (mut c, mut word) = match what {
            0 | 1 => (boxed(0), 0),
            2 => (boxed(0), names::ANONYMOUS_HASH),
            3 => (boxed(0), term_data::LEVEL_ZERO),
            4 => {
                let word = term_data::expr_bvar(0).expect("a word");
                (
                    m.add(Thing::Ctor(0, vec![boxed(0)], word.to_le_bytes().into())),
                    word,
                )
            }
            _ => (boxed(0), 0),
        };
        for _ in 0..n {
            c = match what {
                0 => m.add(Thing::Ctor(1, vec![boxed(3), c], vec![])),
                1 => m.add(Thing::Array(vec![c])),
                2 => {
                    word = hash(word);
                    m.add(Thing::Ctor(2, vec![c, boxed(1)], word.to_le_bytes().into()))
                }
                3 => {
                    word = term_data::level_succ(word).expect("a word");
                    m.add(Thing::Ctor(1, vec![c], word.to_le_bytes().into()))
                }
                4 => {
                    word = term_data::expr_app(word, word);
                    m.add(Thing::Ctor(5, vec![c, c], word.to_le_bytes().into()))
                }
                _ => {
                    let args = m.add(Thing::Array(vec![c]));
                    m.add(Thing::Ctor(1, vec![boxed(2), boxed(0), args], vec![]))
                }
            };
        }
        if what == 5 {
            c = m.with_syntax(c);
        }
        module_of(m, vec![vec![c]])
    };
    for what in 0..6 {
        for n in [100, 4000, 5000, 100_000] {
            let run = move || {
                let (things, root) = deep_one(what, n);
                comes_back(things, root, &format!("kind {what}, {n} deep"));
            };
            let thread = std::thread::Builder::new().stack_size(512 << 10).spawn(run);
            thread
                .expect("a thread")
                .join()
                .unwrap_or_else(|_| panic!("kind {what}, {n} deep"));
        }
    }
}

/// spec 017 FR50: a syntax in an expression's metadata whose nodes each hold the next one twice, 60 of them: there are 2^60 ways to the last one, and each is gone through once.
#[test]
fn a_syntax_that_shares_its_parts_is_gone_through_once() {
    let mut m = maker(Random::new(1));
    let mut c = boxed(0);
    for _ in 0..60 {
        let args = m.add(Thing::Array(vec![c, c]));
        c = m.add(Thing::Ctor(1, vec![boxed(2), boxed(0), args], vec![]));
    }
    let e = m.with_syntax(c);
    let (things, root) = module_of(m, vec![vec![e]]);
    comes_back(things, root, "60 nodes");
}
