//! spec 014 FR90: what a module's files hold twice (names, hashes, computed fields, the constants of a `module`'s
//! parts) is the same both times, as Lean writes it. Whoever reads a module's constants asks [`listed`];
//! `leanchecker` asks [`check`] for all of it.

use crate::decode::{Decoder, constant_at, tag};
use crate::error::{Result, corrupt};
use crate::image::{Image, Obj, Ptr, check_child};
use crate::module::ModuleData;
use crate::term::TermsSink;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::{ANONYMOUS_HASH, BIG_NUMBER_HASH, Name, Part};
use slean_base::number::Natural;
use slean_base::term_data::{self, Levels};
use slean_term::BinderInfo;
use slean_term::decl::{DefinitionSafety, Parts};
use slean_term::form::{LevelView, NameView, View};
use slean_term::hash::{lean_mix_hash as mix_hash, lean_string_hash};

/// Checks the module in the chain `img`: every part's names, numbers, computed fields and constants, and each
/// part against the last. The error says what differs.
pub fn check(img: &Image) -> Result<()> {
    check_as(img, slean_base::lean_release::MINOR)
}

/// What [`check`] asks of each part of `img` by itself: that it lists its constants once and by their names, and that what Lean keeps
/// beside its names, numbers, levels and expressions is what these are. The parts' data. `look`: how each constant is looked at.
pub fn each_part(img: &Image, look: impl Fn(Ptr) -> Look) -> Result<Vec<ModuleData>> {
    let mut fields = Fields::new(img);
    let one = |part: &crate::image::Part| {
        let data = ModuleData::read(img, part.root())?;
        listed(img, &data)?;
        let names = data.const_names.iter().zip(&data.constants);
        let names = names.filter(|(_, c)| look(**c) != Look::Away);
        let names = names.map(|(&n, _)| Ok((fields.name(n)?, n)));
        once(img, names.collect::<Result<_>>()?)?;
        let names = data.extra_const_names.iter();
        let names = names.chain(data.imports.iter().map(|i| &i.module));
        // (an importer looks for an extension's entries by its name, too)
        for &n in names.chain(data.entries.iter().map(|(ext, _)| ext)) {
            fields.name(n)?;
        }
        let constants = data.constants.iter().copied();
        fields.constants(constants.filter(|&c| look(c) == Look::AtAll))?;
        if let Some((constants, extra)) = data.const_tries {
            let names = data.const_names.iter().copied();
            let names = names.zip(data.constants.iter().map(|&c| Some(c)));
            in_tree(&mut fields, constants, names.collect(), &look)?;
            let extras = data.extra_const_names.iter().map(|&n| (n, None));
            in_tree(&mut fields, extra, extras.collect(), &look)?;
        }
        Ok(data)
    };
    img.parts().iter().map(one).collect()
}

/// An error unless each of `names` has its own hash with it, by which Lean looks for it, and so has all that it begins with.
pub fn names_have_their_hashes(img: &Image, names: impl IntoIterator<Item = Ptr>) -> Result<()> {
    let mut fields = Fields::new(img);
    names.into_iter().try_for_each(|n| fields.name(n).map(drop))
}

/// How [`each_part`] looks at a constant.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Look {
    /// At its name in the list, and at all that it's made of.
    AtAll,
    /// At its name in the list alone: each node of the rest was asked of [`Nodes`] already.
    AtItsName,
    /// Not at all.
    Away,
}

/// [`check`] of a module of Lean's version 4.`minor`.
fn check_as(img: &Image, minor: usize) -> Result<()> {
    let parts = each_part(img, |_| Look::AtAll)?;
    let Some(whole) = parts.last() else {
        return Ok(());
    };
    let header = Header::of(img, whole)?;
    let store = slean_term::Store::new();
    let mut terms = store.builder();
    let mut sink = TermsSink(&mut terms);
    let mut dec = Decoder::new(img, &mut sink);
    // The constants of the last part, by the names it has them under.
    let mut held: Option<FxHashMap<Name, Ptr>> = None;
    for data in &parts {
        if data.ptr == whole.ptr {
            continue;
        }
        if Header::of(img, data)? != header {
            return Err(corrupt("the module's parts have different imports"));
        }
        // What an importer that reads only this part takes for a constant of the module is one.
        let held = match &held {
            Some(h) => h,
            None => {
                let named = whole.const_names.iter().zip(&whole.constants);
                let named = named.map(|(&n, &c)| Ok((img.name(n)?, c)));
                &*held.insert(named.collect::<Result<_>>()?)
            }
        };
        for (&c, &name) in data.constants.iter().zip(&data.const_names) {
            let name_of = img.name(name)?;
            let same = match held.get(&name_of) {
                Some(&of) if c == of => true,
                Some(&of) => {
                    let (part, whole) = (dec.constant(c)?, dec.constant(of)?);
                    // `f._unsafe_rec`'s `f`
                    let code = name_of.last() == Some(Part::Str("_unsafe_rec"));
                    let source = held.get(&name_of.prefix()).filter(|_| minor == 33 && code);
                    shown(&part, &whole)
                        || match source {
                            Some(&f) => code_of(&part, &whole, &dec.constant(f)?),
                            None => false,
                        }
                }
                None => false,
            };
            if !same {
                let name = img.name_string(name)?;
                let what = "is another constant in the module's last part, or none";
                return Err(corrupt(format!("{name} {what}")));
            }
        }
    }
    Ok(())
}

/// Whether each of `names` (each with its hash) is there once.
fn once(img: &Image, mut names: Vec<(u64, Ptr)>) -> Result<()> {
    names.sort_unstable();
    for (i, &(hash, n)) in names.iter().enumerate() {
        // (names of one hash are neighbours)
        for &(_, m) in names[..i].iter().rev().take_while(|m| m.0 == hash) {
            if same_name(img, m, n)? {
                let n = img.name_string(n)?;
                return Err(corrupt(format!("the constant {n} is listed twice")));
            }
        }
    }
    Ok(())
}

/// Whether the part `data` lists each of its constants under the constant's own name.
pub fn listed(img: &Image, data: &ModuleData) -> Result<()> {
    for (&c, &name) in data.constants.iter().zip(&data.const_names) {
        let own = constant_val(img, c)?.field(0)?;
        if !same_name(img, own, name)? {
            let (own, name) = (img.name_string(own)?, img.name_string(name)?);
            return Err(corrupt(format!("the constant {own} is listed as {name}")));
        }
    }
    Ok(())
}

/// Whether the module's code, its `.ir.sig` and `.ir` in the chain `code`, holds no constant.
pub fn no_constants(code: &Image) -> Result<()> {
    for part in code.parts() {
        let data = ModuleData::read(code, part.root())?;
        if let Some(&n) = data.const_names.first() {
            let n = code.name_string(n)?;
            return Err(corrupt(format!("the module's code holds the constant {n}")));
        }
    }
    Ok(())
}

/// Whether `part`, a constant of a part that shows less of its module, is the module's constant `whole`: the
/// same, or the axiom that stands for a theorem, a definition or an opaque constant whose value isn't shown
/// (`addDecl`): of its name, universe parameters and type, and unsafe unless that is safe.
pub fn shown<N: PartialEq, E: PartialEq, C: PartialEq>(
    part: &slean_term::decl::ConstantInfo<N, E, C>,
    whole: &slean_term::decl::ConstantInfo<N, E, C>,
) -> bool {
    use slean_term::decl::ConstantInfo::{Axiom, Defn, Opaque, Thm};
    let is_unsafe = match (part, whole) {
        (Axiom(_), Thm(_)) => false,
        (Axiom(_), Defn(d)) => d.safety != DefinitionSafety::Safe,
        (Axiom(_), Opaque(o)) => o.is_unsafe,
        _ => return part == whole,
    };
    part.is_unsafe() == is_unsafe && part.cval() == whole.cval()
}

/// v4.33: whether `part`, an axiom that isn't unsafe, may stand for `whole`, the `partial` definition that is the
/// code of the module's definition `of`. (Lean's own library is compiled by the Lean before it: v4.33's by one whose
/// `addDecl` made these so, as v4.33's own doesn't.) It says nothing that `of` doesn't: that its type has a value.
pub fn code_of<N: PartialEq, E: PartialEq, C>(
    part: &slean_term::decl::ConstantInfo<N, E, C>,
    whole: &slean_term::decl::ConstantInfo<N, E, C>,
    of: &slean_term::decl::ConstantInfo<N, E, C>,
) -> bool {
    use slean_term::decl::ConstantInfo::{Axiom, Defn, Opaque, Thm};
    let (safe, partial) = (DefinitionSafety::Safe, DefinitionSafety::Partial);
    let axiom = matches!(part, Axiom(a) if !a.is_unsafe);
    let is_partial = matches!(whole, Defn(d) if d.safety == partial);
    let checked = match of {
        Defn(d) => d.safety == safe,
        Opaque(o) => !o.is_unsafe,
        _ => matches!(of, Thm(_)),
    };
    let (w, o) = (whole.cval(), of.cval());
    let of_its_type = w.level_params == o.level_params && w.ty == o.ty;
    axiom && is_partial && checked && part.cval() == w && of_its_type
}

fn same_name(img: &Image, a: Ptr, b: Ptr) -> Result<bool> {
    Ok(a == b || img.name(a)? == img.name(b)?)
}

/// The `ConstantVal` of the `ConstantInfo` at `c`.
fn constant_val<'a>(img: &'a Image, c: Ptr) -> Result<Obj<'a>> {
    let info = img.ctor(c, "a ConstantInfo")?;
    let value = img.ctor(info.field(0)?, "a ConstantInfo value")?;
    img.ctor(value.field(0)?, "a ConstantVal")
}

/// What a module says of itself, in each of its parts.
#[derive(PartialEq, Eq)]
pub struct Header {
    pub is_module: bool,
    /// The modules that it imports, in their order, and of each whether by `import all`, `public import` and `meta import`.
    pub imports: Vec<(Name, [bool; 3])>,
}

impl Header {
    /// What the part `data` of the module in `img` says.
    pub fn of(img: &Image, data: &ModuleData) -> Result<Header> {
        let import = |i: &crate::module::Import| {
            let how = [i.import_all, i.is_exported, i.is_meta];
            Ok((img.name(i.module)?, how))
        };
        Ok(Header {
            is_module: data.is_module,
            imports: data.imports.iter().map(import).collect::<Result<_>>()?,
        })
    }
}

/// v4.37: whether the prefix tree in the `Option (ConstTrie _)` at `p`, which an import there reads in place of
/// the lists, holds the names of `listed` and no other, each with its value (none in the tree of extra names),
/// where a search for it finds it: its node's key is its parent's with one component more, and the children of
/// a node are in the order of their keys' hashes, which are what these names' are, and no two of them have one key: a search goes on in
/// one alone. (A constant that isn't looked at can have a name that isn't either, [`each_part`].)
fn in_tree(
    fields: &mut Fields<'_>,
    p: Ptr,
    listed: Vec<(Ptr, Option<Ptr>)>,
    look: impl Fn(Ptr) -> Look,
) -> Result<()> {
    let img = fields.nodes.0;
    if p.is_scalar() {
        // (an import takes that for a tree without any)
        let Some(&(n, _)) = listed.first() else {
            return Ok(());
        };
        let n = img.name_string(n)?;
        return Err(corrupt(format!("{n} is listed, and there is no tree")));
    }
    let mut left: FxHashMap<Vec<Component<'_>>, Option<Ptr>> = FxHashMap::default();
    // Such names, and what they begin with.
    let mut unread: FxHashSet<Ptr> = FxHashSet::default();
    for &(mut n, c) in &listed {
        left.insert(components(img, n)?, c);
        let is_unread = c.is_some_and(|c| look(c) == Look::Away);
        while is_unread && !n.is_scalar() && unread.insert(n) {
            n = img.ctor(n, "a Name")?.field(0)?;
        }
    }
    let bad = |key: Ptr| {
        let key = img.name_string(key)?;
        Err(corrupt(format!(
            "{key} is another in the tree of the module's names"
        )))
    };
    let hash = |key: Ptr| img.ctor(key, "a Name")?.scalar_u64(0);
    // (each node with its parent's key)
    let mut todo = vec![(img.ctor(p, "a ConstTrie?")?.field(0)?, None)];
    while let Some((at, parent)) = todo.pop() {
        let node = img.ctor(at, "a ConstTrie")?;
        let key = node.field(0)?;
        fields.key(key, &unread)?;
        let below = match parent {
            Some(parent) => {
                !key.is_scalar() && {
                    let above = img.ctor(key, "a Name")?.field(0)?;
                    above == parent || components(img, above)? == components(img, parent)?
                }
            }
            None => key.is_scalar(),
        };
        // (`leaf key val`, `inner key children`, `node key val children`)
        let (value, children) = match node.tag() {
            0 => (Some(node.field(1)?), None),
            1 => (None, Some(node.field(1)?)),
            _ => (Some(node.field(1)?), Some(node.field(2)?)),
        };
        if let Some(v) = value {
            let of = left.remove(&components(img, key)?);
            if of.is_none_or(|c| c.is_some_and(|c| c != v)) {
                return bad(key);
            }
        }
        if !below {
            return bad(key);
        }
        let mut before = 0;
        // (the last components of the children before this one whose hash is its own)
        let mut alike: Vec<Option<Component<'_>>> = Vec::new();
        for c in children
            .map(|a| img.array(a))
            .transpose()?
            .into_iter()
            .flatten()
        {
            check_child(at, c)?;
            let child = img.ctor(c, "a ConstTrie")?.field(0)?;
            let h = hash(child)?;
            if h != before {
                alike.clear();
            }
            let last = components(img, child)?.into_iter().next();
            if h < before || alike.contains(&last) {
                return bad(child);
            }
            before = h;
            alike.push(last);
            todo.push((c, Some(key)));
        }
    }
    if left.is_empty() {
        return Ok(());
    }
    // (the first as the module lists them: the table's order is nobody's to see, spec 010 FR81)
    for (n, _) in listed {
        if left.contains_key(&components(img, n)?) {
            let what = "is missing from the tree of the module's names";
            return Err(corrupt(format!("{} {what}", img.name_string(n)?)));
        }
    }
    Ok(())
}

/// A component of a name, whatever number it is: `unsafe` code can make one below zero, and a string that is no text.
#[derive(PartialEq, Eq, Hash)]
enum Component<'a> {
    Str(&'a [u8]),
    Num(u64),
    /// Whether it's below zero, and its digits.
    Big(bool, Vec<u64>),
}

/// Those of the `Name` at `p`, the last one first.
fn components(img: &Image, mut p: Ptr) -> Result<Vec<Component<'_>>> {
    let mut all = Vec::new();
    while p.unbox() != Some(0) {
        let name = img.ctor(p, "a Name")?;
        let (above, last) = (name.field(0)?, name.field(1)?);
        check_child(p, above)?;
        all.push(match (name.tag(), last.unbox()) {
            (1, _) => Component::Str(img.obj(last)?.str_bytes()?),
            (_, Some(n)) => Component::Num(n),
            (_, None) => {
                let (below_zero, digits) = img.obj(last)?.mpz_limbs()?;
                Component::Big(below_zero, digits)
            }
        });
        p = above;
    }
    Ok(all)
}

/// What the objects of a chain say that are names, levels and expressions, one node at a time: an error where the number that Lean keeps
/// beside one isn't what its parts' numbers make it. So where each part of an object is asked for as well, all of these numbers are right.
#[derive(Clone, Copy)]
pub struct Nodes<'a>(pub &'a Image);

/// Whether the object at `at`, a name, a level, an expression or a string, keeps the number beside its parts that they make: an error where it doesn't.
#[inline]
pub(crate) fn found(what: &str, at: Ptr, holds: u64, is: u64) -> Result<()> {
    if holds == is {
        return Ok(());
    }
    let what = format!("the {what} at {at:?} has the computed field {holds:#x}");
    Err(corrupt(format!("{what}, but it is {is:#x}")))
}

/// A name's node: its prefix, and its last part.
pub type NameNode<'a> = NameView<Ptr, &'a str, Natural>;
/// A level's node.
pub type LevelNode = LevelView<Ptr, Ptr>;
/// An expression's node: its indices and numbers are read, and so are its strings; its metadata isn't.
pub type ExprNode<'a> = View<Ptr, Ptr, Vec<Ptr>, Ptr, Ptr, Natural, Natural, &'a str, Ptr>;

impl<'a> Nodes<'a> {
    /// The object at `p`, one of the constructors of its type, which has as many fields as `fields` says of that one. (Lean finds the
    /// number beside them by how many there have to be.)
    fn ctor(self, p: Ptr, what: &str, fields: impl Fn(u8) -> Option<usize>) -> Result<Obj<'a>> {
        let o = self.0.ctor(p, what)?;
        if fields(o.tag()) != Some(o.num_objs()) {
            let found = format!("the constructor {} with {} fields", o.tag(), o.num_objs());
            return Err(corrupt(format!("expected {what} at {p:?}, found {found}")));
        }
        Ok(o)
    }

    /// The string at `p`, its length checked.
    fn str(self, p: Ptr) -> Result<&'a str> {
        let s = self.0.str(p)?;
        let chars = s.chars().count() as u64;
        let holds = self.0.obj(p)?.str_char_len()?;
        found("string", p, holds, chars)?;
        Ok(s)
    }

    /// Whether the word `p` is a constructor without a part, the first of its type: any other word is an error.
    fn is_first(self, p: Ptr) -> Result<bool> {
        match p.unbox() {
            None => Ok(false),
            Some(0) => Ok(true),
            Some(n) => Err(corrupt(format!(
                "expected a Name or a Level, found box({n})"
            ))),
        }
    }

    /// The hash that the name at `p` keeps.
    fn hash(self, p: Ptr) -> Result<u64> {
        if self.is_first(p)? {
            return Ok(ANONYMOUS_HASH);
        }
        self.0.ctor(p, "a Name")?.scalar_u64(0)
    }

    /// The name at `p`, and its hash.
    pub fn name(self, p: Ptr) -> Result<(NameNode<'a>, u64)> {
        let holds = self.hash(p)?;
        if p.is_scalar() {
            return Ok((NameView::Anonymous, holds));
        }
        let o = self.ctor(p, "a Name", |tag| matches!(tag, 1 | 2).then_some(2))?;
        let pre = o.field(0)?;
        check_child(p, pre)?;
        let (node, of) = match o.tag() {
            1 => {
                let s = self.str(o.field(1)?)?;
                (NameView::Str(pre, s), lean_string_hash(s))
            }
            _ => {
                let n = self.0.nat(o.field(1)?)?;
                let of = n.to_u64().unwrap_or(BIG_NUMBER_HASH);
                (NameView::Num(pre, n), of)
            }
        };
        found("name", p, holds, mix_hash(self.hash(pre)?, of))?;
        Ok((node, holds))
    }

    fn level_data(self, p: Ptr) -> Result<u64> {
        if self.is_first(p)? {
            return Ok(term_data::LEVEL_ZERO);
        }
        self.0.ctor(p, "a Level")?.scalar_u64(0)
    }

    /// The level at `p`.
    pub fn level(self, p: Ptr) -> Result<LevelNode> {
        if self.is_first(p)? {
            return Ok(LevelView::Zero);
        }
        let o = self.ctor(p, "a Level", |tag| match tag {
            tag::LEVEL_ZERO => Some(0),
            tag::LEVEL_SUCC | tag::LEVEL_PARAM | tag::LEVEL_MVAR => Some(1),
            tag::LEVEL_MAX | tag::LEVEL_IMAX => Some(2),
            _ => None,
        })?;
        let part = |i: usize| -> Result<(Ptr, u64)> {
            let c = o.field(i)?;
            check_child(p, c)?;
            Ok((c, self.level_data(c)?))
        };
        let (node, is) = match o.tag() {
            tag::LEVEL_ZERO => (LevelView::Zero, term_data::LEVEL_ZERO),
            tag::LEVEL_SUCC => {
                let (a, d) = part(0)?;
                (LevelView::Succ(a), term_data::level_succ(d)?)
            }
            tag::LEVEL_MAX => {
                let ((a, d), (b, e)) = (part(0)?, part(1)?);
                (LevelView::Max(a, b), term_data::level_max(d, e)?)
            }
            tag::LEVEL_IMAX => {
                let ((a, d), (b, e)) = (part(0)?, part(1)?);
                (LevelView::IMax(a, b), term_data::level_imax(d, e)?)
            }
            tag => {
                let n = o.field(0)?;
                let hash = self.hash(n)?;
                match tag {
                    tag::LEVEL_PARAM => (LevelView::Param(n), term_data::level_param(hash)),
                    _ => (LevelView::MVar(n), term_data::level_mvar(hash)),
                }
            }
        };
        found("level", p, o.scalar_u64(0)?, is)?;
        Ok(node)
    }

    /// The literal at `l`, and its hash.
    pub(crate) fn literal(self, l: Ptr) -> Result<(ExprNode<'a>, u64)> {
        let l = self.ctor(l, "a Literal", |tag| (tag < 2).then_some(1))?;
        Ok(match l.tag() {
            0 => {
                let n = self.0.nat(l.field(0)?)?;
                let of = term_data::nat_literal(n.limbs());
                (View::Nat(n), of)
            }
            _ => {
                let s = self.str(l.field(0)?)?;
                (View::Str(s), lean_string_hash(s))
            }
        })
    }

    /// The expression at `p`.
    pub fn expr(self, p: Ptr) -> Result<ExprNode<'a>> {
        let img = self.0;
        let o = self.ctor(p, "an Expr", |tag| match tag {
            tag::EXPR_BVAR | tag::EXPR_FVAR | tag::EXPR_MVAR | tag::EXPR_SORT | tag::EXPR_LIT => {
                Some(1)
            }
            tag::EXPR_CONST | tag::EXPR_APP | tag::EXPR_MDATA => Some(2),
            tag::EXPR_LAM | tag::EXPR_FORALL | tag::EXPR_PROJ => Some(3),
            tag::EXPR_LET => Some(4),
            _ => None,
        })?;
        let part = |i: usize| -> Result<(Ptr, u64)> {
            let c = o.field(i)?;
            check_child(p, c)?;
            Ok((c, img.ctor(c, "an Expr")?.scalar_u64(0)?))
        };
        let name = |i: usize| -> Result<(Ptr, u64)> {
            let n = o.field(i)?;
            Ok((n, self.hash(n)?))
        };
        let info = || -> Result<BinderInfo> {
            let info = o.scalar_u8(8)?;
            let what = || corrupt(format!("BinderInfo {info} at {p:?}"));
            BinderInfo::from_u8(info).ok_or_else(what)
        };
        let (node, is) = match o.tag() {
            tag::EXPR_BVAR => {
                let i = img.nat(o.field(0)?)?;
                let past = || corrupt("an index past 64 bits");
                let is = term_data::expr_bvar(i.to_u64().ok_or_else(past)?)?;
                (View::BVar(i), is)
            }
            tag::EXPR_FVAR => {
                let (n, h) = name(0)?;
                (View::FVar(n), term_data::expr_fvar(h))
            }
            tag::EXPR_MVAR => {
                let (n, h) = name(0)?;
                (View::MVar(n), term_data::expr_mvar(h))
            }
            tag::EXPR_SORT => {
                let l = o.field(0)?;
                (View::Sort(l), term_data::expr_sort(self.level_data(l)?))
            }
            tag::EXPR_CONST => {
                let ((n, h), ls) = (name(0)?, img.list(o.field(1)?)?);
                let mut us = Levels::NONE;
                for &l in &ls {
                    us = us.and(self.level_data(l)?);
                }
                (View::Const(n, ls), term_data::expr_const(h, us))
            }
            tag::EXPR_APP => {
                let ((f, d), (a, e)) = (part(0)?, part(1)?);
                (View::App(f, a), term_data::expr_app(d, e))
            }
            tag::EXPR_LAM => {
                let ((t, d), (b, e)) = (part(1)?, part(2)?);
                let node = View::Lam(o.field(0)?, t, b, info()?);
                (node, term_data::expr_lam(d, e))
            }
            tag::EXPR_FORALL => {
                let ((t, d), (b, e)) = (part(1)?, part(2)?);
                let node = View::Pi(o.field(0)?, t, b, info()?);
                (node, term_data::expr_forall(d, e))
            }
            tag::EXPR_LET => {
                let ((t, d), (v, e), (b, f)) = (part(1)?, part(2)?, part(3)?);
                let nondep = o.scalar_bool(8)?;
                let node = View::Let(o.field(0)?, t, v, b, nondep);
                (node, term_data::expr_let(d, e, f, nondep))
            }
            tag::EXPR_LIT => {
                let (node, of) = self.literal(o.field(0)?)?;
                (node, term_data::expr_lit(of))
            }
            tag::EXPR_MDATA => {
                let (e, d) = part(1)?;
                (View::MData(o.field(0)?, e), term_data::expr_mdata(d))
            }
            tag::EXPR_PROJ => {
                let ((s, h), i, (e, d)) = (name(0)?, img.nat(o.field(1)?)?, part(2)?);
                let of = term_data::nat_hash(i.limbs());
                (View::Proj(s, i, e), term_data::expr_proj(h, of, d))
            }
            t => return Err(corrupt(format!("expected an Expr at {p:?}, found tag {t}"))),
        };
        found("expression", p, o.scalar_u64(0)?, is)?;
        Ok(node)
    }
}

/// The computed fields of a chain's names, levels and expressions ([`Nodes`]), each object looked at once as each of these, and its parts
/// too: so all are right or one is found that isn't.
struct Fields<'a> {
    nodes: Nodes<'a>,
    seen_names: FxHashSet<u64>,
    seen_levels: FxHashSet<u64>,
    seen_exprs: FxHashSet<u64>,
}

impl<'a> Fields<'a> {
    fn new(img: &'a Image) -> Self {
        Fields {
            nodes: Nodes(img),
            seen_names: FxHashSet::default(),
            seen_levels: FxHashSet::default(),
            seen_exprs: FxHashSet::default(),
        }
    }

    /// The name at `p` checked, a tree's key. Where it's one of `unread`, what no store can hold in it isn't looked at, a number that isn't
    /// written as Lean writes it or a string that is no text, nor what comes after that.
    fn key(&mut self, p: Ptr, unread: &FxHashSet<Ptr>) -> Result<()> {
        let img = self.nodes.0;
        let (mut q, mut from) = (p, p);
        while !q.is_scalar() && unread.contains(&q) {
            let name = img.ctor(q, "a Name")?;
            let (above, last) = (name.field(0)?, name.field(1)?);
            let can_be_read = match name.tag() {
                1 => img.str(last).is_ok(),
                _ => img.nat(last).is_ok(),
            };
            if !can_be_read {
                from = above;
            }
            q = above;
        }
        self.name(from).map(drop)
    }

    /// The name at `p` checked; its hash.
    fn name(&mut self, p: Ptr) -> Result<u64> {
        let mut q = p;
        while !q.is_scalar() && self.seen_names.insert(q.0) {
            q = match self.nodes.name(q)?.0 {
                NameView::Str(pre, _) | NameView::Num(pre, _) => pre,
                NameView::Anonymous => break,
            };
        }
        self.nodes.hash(p)
    }

    /// The level at `p` checked.
    fn level(&mut self, p: Ptr) -> Result<()> {
        let mut todo = vec![p];
        while let Some(q) = todo.pop() {
            if !self.seen_levels.insert(q.0) {
                continue;
            }
            match self.nodes.level(q)? {
                LevelView::Zero => {}
                LevelView::Succ(a) => todo.push(a),
                LevelView::Max(a, b) | LevelView::IMax(a, b) => todo.extend([a, b]),
                LevelView::Param(n) | LevelView::MVar(n) => drop(self.name(n)?),
            }
        }
        Ok(())
    }

    /// The constants' names, universe parameters and terms checked.
    fn constants(&mut self, constants: impl Iterator<Item = Ptr>) -> Result<()> {
        for c in constants {
            constant_at(self.nodes.0, c)?.map(&mut &mut *self)?;
        }
        Ok(())
    }

    /// The expression at `p` checked.
    fn expr(&mut self, p: Ptr) -> Result<()> {
        let mut todo = vec![p];
        while let Some(q) = todo.pop() {
            if !self.seen_exprs.insert(q.0) {
                continue;
            }
            let node = self.nodes.expr(q)?;
            todo.extend(node.clone().subterms().into_iter().flatten());
            match node {
                View::FVar(n)
                | View::MVar(n)
                | View::Lam(n, ..)
                | View::Pi(n, ..)
                | View::Let(n, ..)
                | View::Proj(n, ..) => drop(self.name(n)?),
                View::Const(n, ls) => {
                    self.name(n)?;
                    ls.into_iter().try_for_each(|l| self.level(l))?;
                }
                View::Sort(l) => self.level(l)?,
                View::App(..) | View::BVar(_) | View::Nat(_) | View::Str(_) | View::MData(..) => {}
            }
        }
        Ok(())
    }
}

impl Parts<Ptr, Ptr, Ptr> for &mut Fields<'_> {
    type Name = ();
    type Expr = ();
    type Count = ();
    type Error = crate::error::Error;
    fn name(&mut self, n: Ptr) -> Result<()> {
        Fields::name(self, n).map(drop)
    }
    fn expr(&mut self, e: Ptr) -> Result<()> {
        Fields::expr(self, e)
    }
    fn count(&mut self, _: Ptr, _: &'static str) -> Result<()> {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode::ConstantInfo;
    use crate::encode::Encoder;
    use crate::image::Part;
    use crate::writer::Compactor;
    use slean_term::decl::{AxiomVal, ConstantVal, DefinitionVal, ReducibilityHints, TheoremVal};
    use slean_term::{ExprId, LevelId, LevelsId, NameId, Store, Terms as _, TermsMut as _};

    type Constant = ConstantInfo<NameId, ExprId>;

    /// What one part of [`written`]'s module holds: the names it lists, its constants, and v4.37's tree of
    /// them, as `tree` leaves its children (`None`: none, as before v4.37).
    struct Holds {
        names: Vec<&'static str>,
        constants: Vec<Constant>,
        imports: Vec<&'static str>,
        #[allow(clippy::type_complexity)]
        tree: Option<fn(&mut Vec<(&'static str, usize)>)>,
        /// Whether the place of the tree says that there's none.
        no_tree: bool,
    }

    /// What stands between two nodes of a tree with the key `X`.
    const NEXT_X: &str = "";

    /// The constants of the test's module `X`, all of one type and each with a term of every kind in it: a
    /// definition `p` that isn't safe, a theorem `t`, and as `p` one named as the code of a definition `t`.
    fn constants(b: &mut slean_term::Builder<'_>) -> [Constant; 3] {
        let (u, v) = (b.mk_name_from_dotted("u"), b.mk_name_from_dotted("v"));
        let (lu, lv) = (b.mk_param(u), b.mk_level_mvar(v));
        let (max, imax) = (b.mk_max(lu, lv), b.mk_imax(lv, lu));
        let up = b.mk_succ(max);
        let ls = b.intern_levels(&[up, imax]);
        let x = b.mk_name_from_dotted("x.y");
        let x = b.mk_name_num(x, 3);
        let c = b.mk_const(x, ls);
        let (one, two) = (
            b.mk_nat_small(1),
            b.mk_nat_lit(&Natural::from(2u64).pow(64)),
        );
        let (text, var) = (b.mk_str_lit("Zürich"), b.mk_bvar(1));
        let (free, meta) = (b.mk_fvar(slean_term::FVarId(x.0)), b.mk_mvar(x));
        let mut e = b.mk_app(c, var);
        for arg in [one, two, text, free, meta] {
            e = b.mk_app(e, arg);
        }
        let e = b.mk_proj(x, 1, e);
        let map = b.intern_mdata(slean_term::KVMap(vec![(
            x,
            slean_term::DataValue::Bool(true),
        )]));
        let e = b.mk_mdata(map, e);
        let ty = b.mk_sort(imax);
        let e = b.mk_let(x, ty, one, e, false);
        let e = b.mk_lam(x, ty, e, slean_term::BinderInfo::Implicit);
        let pi = b.mk_pi(x, ty, ty, slean_term::BinderInfo::Default);
        let mut val = |name: &str| ConstantVal {
            name: b.mk_name_from_dotted(name),
            level_params: vec![u],
            ty: pi,
        };
        let (p, t, code) = (val("X.p"), val("X.t"), val("X.t._unsafe_rec"));
        let partial = |cv: ConstantVal<_, _>| {
            ConstantInfo::Defn(DefinitionVal {
                all: vec![cv.name],
                cval: cv,
                value: e,
                hints: ReducibilityHints::Regular(2),
                safety: DefinitionSafety::Partial,
            })
        };
        let t = ConstantInfo::Thm(TheoremVal {
            all: vec![t.name],
            cval: t,
            value: e,
        });
        [partial(p), t, partial(code)]
    }

    /// The files of a module of the parts that `of` makes of its first two constants.
    fn written(of: impl Fn(Constant, Constant) -> Vec<Holds>) -> Vec<Vec<u8>> {
        written_of(|[p, t, _]| of(p, t))
    }

    /// [`written`] of all three.
    fn written_of(of: impl Fn([Constant; 3]) -> Vec<Holds>) -> Vec<Vec<u8>> {
        let store = Store::new();
        let mut b = store.builder();
        let all = constants(&mut b);
        let parts = of(all);
        let dotted: Vec<&str> = parts
            .iter()
            .flat_map(|h| h.names.iter().chain(&h.imports).copied())
            .chain(["X", "ext"])
            .collect();
        let ids: Vec<NameId> = dotted.iter().map(|n| b.mk_name_from_dotted(n)).collect();
        let id = |n: &str| ids[dotted.iter().position(|m| *m == n).expect("a name")];
        let mut enc = Encoder::new(&b, Compactor::<()>::new(0x1000_0000));
        let mut files = Vec::new();
        for h in &parts {
            let part = enc.to.open_part(crate::header::FORMATS[0]).unwrap();
            let consts: Vec<_> = h
                .constants
                .iter()
                .map(|c| enc.constant(c).unwrap())
                .collect();
            let list = |enc: &mut Encoder<'_, _, _>, ns: &[&str]| -> Vec<_> {
                ns.iter().map(|n| enc.name(id(n)).unwrap()).collect()
            };
            let names = list(&mut enc, &h.names);
            let imports = list(&mut enc, &h.imports);
            let imports = imports
                .into_iter()
                .map(|n| enc.ctor(0, &[n], &[0, 1, 0]).unwrap());
            let imports: Vec<_> = imports.collect();
            // (an extension that has nothing to say)
            let (ext, none) = (enc.name(id("ext")).unwrap(), enc.array(&[]).unwrap());
            let entries = enc.ctor(0, &[ext, none], &[]).unwrap();
            let arrays: [&[u64]; 5] = [&imports, &names, &consts, &[], &[entries]];
            let mut fields = arrays.map(|its| enc.array(its).unwrap()).to_vec();
            if let Some(order) = h.tree {
                // `X`'s node above a leaf for each constant; or several such nodes, where `order` puts a [`NEXT_X`] in between.
                let mut leaves: Vec<_> = h.names.iter().copied().zip(0..).collect();
                leaves.sort_by_key(|(n, _)| b.name_hash(id(n)));
                order(&mut leaves);
                let nodes = leaves.split(|(n, _)| *n == NEXT_X).map(|leaves| {
                    let leaves = leaves.iter().map(|&(n, i)| {
                        let key = enc.name(id(n)).unwrap();
                        enc.ctor(0, &[key, consts[i]], &[]).unwrap()
                    });
                    let leaves: Vec<_> = leaves.collect();
                    let (key, leaves) = (enc.name(id("X")).unwrap(), enc.array(&leaves).unwrap());
                    enc.ctor(1, &[key, leaves], &[]).unwrap()
                });
                let nodes: Vec<_> = nodes.collect();
                let top = enc.array(&nodes).unwrap();
                let root = enc.ctor(1, &[ANONYMOUS, top], &[]).unwrap();
                let extra = enc.ctor(1, &[ANONYMOUS, none], &[]).unwrap();
                let tree = enc.ctor(1, &[root], &[]).unwrap();
                fields.push(if h.no_tree { ANONYMOUS } else { tree });
                fields.push(enc.ctor(1, &[extra], &[]).unwrap());
            }
            let root = enc.ctor(0, &fields, &[1]).unwrap();
            files.push(closed(&mut enc, part, root));
        }
        files
    }

    /// The word of the anonymous name, and of any other object without a field.
    const ANONYMOUS: u64 = 1;

    /// The file of the part that `enc` writes, whose root is `root`.
    fn closed<T: crate::encode::TermRows>(
        enc: &mut Encoder<'_, T, ()>,
        part: crate::writer::PartStart,
        root: u64,
    ) -> Vec<u8> {
        use slean_base::lean_release::{GITHASH, VERSION};
        enc.to.close_part(part, root, VERSION, GITHASH, 1)
    }

    /// The one file of what `make` writes, whose root it gives.
    fn alone<T: crate::encode::TermRows>(
        terms: &T,
        make: impl FnOnce(&mut Encoder<'_, T, ()>) -> u64,
    ) -> Image {
        let mut enc = Encoder::new(terms, Compactor::new(0x1000_0000));
        let part = enc.to.open_part(crate::header::FORMATS[0]).unwrap();
        let root = make(&mut enc);
        opened(vec![closed(&mut enc, part, root)])
    }

    fn opened(files: Vec<Vec<u8>>) -> Image {
        let part = |b| Part::from_vec("X.olean".into(), b).unwrap();
        Image::from_parts(files.into_iter().map(part).collect()).unwrap()
    }

    fn said(files: Vec<Vec<u8>>) -> String {
        check(&opened(files)).map_or_else(|e| e.to_string(), |()| "right".into())
    }

    fn both(p: Constant, t: Constant) -> Holds {
        Holds {
            names: vec!["X.p", "X.t"],
            constants: vec![p, t],
            imports: vec!["Init"],
            tree: None,
            no_tree: false,
        }
    }

    /// An axiom of `c`'s type that isn't unsafe.
    fn safe(c: &Constant) -> Constant {
        let cv = c.cval().clone();
        let is_unsafe = false;
        ConstantInfo::Axiom(AxiomVal {
            cval: cv,
            is_unsafe,
        })
    }

    /// The axiom that stands for `c` where its value isn't shown.
    fn hidden(c: &Constant) -> Constant {
        let is_unsafe = matches!(c, ConstantInfo::Defn(_));
        let cv = c.cval().clone();
        ConstantInfo::Axiom(AxiomVal {
            cval: cv,
            is_unsafe,
        })
    }

    /// spec 014 FR90: a module whose exported part shows its theorem and its partial definition as axioms says
    /// nothing twice in two ways.
    #[test]
    fn a_module_that_says_the_same_twice_is_right() {
        let files = written(|p, t| vec![both(hidden(&p), hidden(&t)), both(p, t)]);
        assert_eq!(said(files), "right");
        let files = written(|p, t| vec![both(p.clone(), t.clone()), both(p, t)]);
        assert_eq!(said(files), "right", "a part that shows all");
    }

    /// spec 014 FR90: a constant listed under another's name; and one that an exported part has and the last
    /// has not, or not so: an unsafe theorem, a safe `partial` definition, a definition of another value.
    #[test]
    fn a_constant_that_is_two_is_refused() {
        let swapped = |mut h: Holds| {
            h.names.swap(0, 1);
            h
        };
        let e = said(written(|p, t| vec![swapped(both(p, t))]));
        assert!(e.contains("the constant X.p is listed as X.t"), "{e}");
        let e = said(written(|p, t| {
            vec![swapped(both(p.clone(), t.clone())), both(p, t)]
        }));
        assert!(e.contains("the constant X.p is listed as X.t"), "{e}");
        type Shows = fn(&Constant, &Constant) -> (Constant, Constant);
        let shows: [(Shows, &str); 4] = [
            (|p, t| (safe(p), hidden(t)), "X.p"),
            (
                |p, t| {
                    let ConstantInfo::Axiom(AxiomVal { cval: cv, .. }) = hidden(t) else {
                        unreachable!()
                    };
                    let is_unsafe = true;
                    (
                        hidden(p),
                        ConstantInfo::Axiom(AxiomVal {
                            cval: cv,
                            is_unsafe,
                        }),
                    )
                },
                "X.t",
            ),
            (
                |p, t| {
                    let mut p = p.clone();
                    if let ConstantInfo::Defn(DefinitionVal {
                        cval: cv, value, ..
                    }) = &mut p
                    {
                        *value = cv.ty;
                    }
                    (p, hidden(t))
                },
                "X.p",
            ),
            (
                |p, t| {
                    let (p, mut t) = (hidden(p), hidden(t));
                    if let ConstantInfo::Axiom(AxiomVal { cval: cv, .. }) = &mut t {
                        cv.level_params.clear();
                    }
                    (p, t)
                },
                "X.t",
            ),
        ];
        for (shown, name) in shows {
            let e = said(written(|p, t| {
                let (a, b) = shown(&p, &t);
                vec![both(a, b), both(p, t)]
            }));
            let what = format!("{name} is another constant in the module's last part, or none");
            assert!(e.contains(&what), "{e}");
        }
        let one = |p: Constant| Holds {
            names: vec!["X.p"],
            constants: vec![p],
            imports: vec!["Init"],
            tree: None,
            no_tree: false,
        };
        let e = said(written(|p, t| vec![both(p.clone(), t), one(p)]));
        assert!(e.contains("X.t is another constant"), "{e}");
        let e = said(written(|p, _| vec![both(p.clone(), p)]));
        assert!(e.contains("X.p is listed as X.t"), "{e}");
        let twice = |p: Constant| Holds {
            names: vec!["X.p", "X.p"],
            ..both(p.clone(), p)
        };
        let e = said(written(|p, _| vec![twice(p)]));
        assert!(e.contains("X.p is listed twice"), "{e}");
    }

    /// spec 014 FR90: in v4.33 the axiom for the code of a recursive definition may be one that isn't unsafe, when
    /// the module has the definition, checked and of the same type; in no other version, and for nothing else.
    #[test]
    fn code_stands_for_a_definition_of_its_type_only() {
        // (the theorem `X.t` in the definition's place, and the code named after it, of its type)
        type Held = fn([Constant; 3]) -> [Vec<Constant>; 2];
        let of = |names: &[&'static str], minor, held: Held| {
            let holds = |constants| Holds {
                names: names.to_vec(),
                constants,
                imports: vec!["Init"],
                tree: None,
                no_tree: false,
            };
            let files = written_of(|all| held(all).map(holds).into());
            check_as(&opened(files), minor).map_or_else(|e| e.to_string(), |()| "right".into())
        };
        let code = "X.t._unsafe_rec";
        let both: Held = |[_, t, c]| [vec![safe(&c), hidden(&t)], vec![c, t]];
        assert_eq!(of(&[code, "X.t"], 33, both), "right");
        for e in [
            of(&[code, "X.t"], 34, both),
            of(&[code], 33, |[_, _, c]| [vec![safe(&c)], vec![c]]),
            of(&[code, "X.t"], 33, |[_, t, c]| {
                [vec![safe(&c), hidden(&t)], vec![c, hidden(&t)]]
            }),
            of(&["X.p", "X.t"], 33, |[p, t, _]| {
                [vec![safe(&p), hidden(&t)], vec![p, t]]
            }),
        ] {
            assert!(
                e.contains("is another constant in the module's last part"),
                "{e}"
            );
        }
    }

    /// spec 014 FR90: a module whose parts name different imports is refused.
    #[test]
    fn parts_of_different_imports_are_refused() {
        let e = said(written(|p, t| {
            let first = Holds {
                imports: vec!["Init", "Std"],
                ..both(hidden(&p), hidden(&t))
            };
            vec![first, both(p, t)]
        }));
        assert!(e.contains("different imports"), "{e}");
    }

    /// spec 014 FR90, FR112: the hash of a name, a constant's or an extension's, the computed field of a level and of an expression, a string's length and
    /// a number's digits, each changed in every object that has one: the file is refused, for that. And whoever decodes the constants without that check (spec 014 FR119) gets
    /// none that has such an object in it.
    #[test]
    fn a_computed_field_that_is_another_is_refused() {
        // Whether all constants can be read.
        let read = |files: &[Vec<u8>]| {
            let img = opened(files.to_vec());
            let data = ModuleData::read(&img, img.root()).unwrap();
            let store = Store::new();
            let mut b = store.builder();
            let mut sink = TermsSink(&mut b);
            let mut dec = Decoder::new(&img, &mut sink);
            let all = data.constants.iter().map(|&c| dec.constant(c));
            all.map(|c| c.map(drop)).collect::<Result<()>>()
        };
        let files = written(|p, t| vec![both(p, t)]);
        let img = opened(files.clone());
        let data = ModuleData::read(&img, img.root()).unwrap();
        let mut terms = Fields::new(&img);
        terms.constants(data.constants.iter().copied()).unwrap();
        let range = img.parts()[0].object_range();
        assert!(read(&files).is_ok());
        let (mut at, mut changed) = (range.start, FxHashMap::<&str, usize>::default());
        let mut decoded = FxHashMap::<&str, usize>::default();
        while at < range.end {
            let o = img.obj(Ptr(at)).unwrap();
            let word = 8 + 8 * o.num_objs();
            // (what the object is, where its field is in it, and the bit that changes)
            let field = match (o.tag(), o.num_objs()) {
                (crate::image::TAG_STRING, _) => Some(("string", 24, 0)),
                (crate::image::TAG_MPZ, _) => Some(("number", 32, 0)),
                _ if ![&terms.seen_names, &terms.seen_levels, &terms.seen_exprs]
                    .iter()
                    .any(|seen| seen.contains(&at)) =>
                {
                    None
                }
                _ if is_level(&img, &o) => Some(("level", word, 32)),
                (1 | 2, 2) => Some(("name", word, 0)),
                _ => Some(("expression", word, 43)),
            };
            if let Some((what, offset, bit)) = field {
                let mut files = files.clone();
                let i = (at - 0x1000_0000) as usize + offset + bit / 8;
                files[0][i] ^= 1 << (bit % 8);
                // (the strings of the names of imports and of extensions are in no constant)
                let unread = read(&files).is_err();
                assert!(unread || what == "string", "{what} at {at:#x}");
                *decoded.entry(what).or_default() += usize::from(unread);
                let e = said(files);
                // (or what has it for a part, whose own field is made of this one)
                let all = ["string", "number", "name", "level", "expression"];
                let above = all.iter().skip_while(|k| **k != what);
                assert!(
                    above.clone().any(|k| e.contains(&format!("the {k} "))),
                    "{what} at {at:#x}: {e}"
                );
                *changed.entry(what).or_default() += 1;
            }
            at += o.aligned_size() as u64;
        }
        let kinds = ["name", "level", "expression", "string", "number"];
        assert!(kinds.iter().all(|k| changed.contains_key(k)), "{changed:?}");
        assert!(kinds.iter().all(|k| decoded[k] > 0), "{decoded:?}");
    }

    /// Whether `o`, a name, a level or an expression, is a level.
    fn is_level(img: &Image, o: &Obj<'_>) -> bool {
        let store = Store::new();
        let mut b = store.builder();
        let mut sink = TermsSink(&mut b);
        Decoder::new(img, &mut sink).level(o.ptr).is_ok()
    }

    /// spec 014 FR90: v4.37's tree of a part's names has each of them, with its constant, where a search finds it.
    #[test]
    fn a_tree_of_names_that_are_others_is_refused() {
        let with = |tree| {
            said(written(move |p, t| {
                vec![Holds {
                    tree: Some(tree),
                    ..both(p, t)
                }]
            }))
        };
        assert_eq!(with(|_| ()), "right");
        let e = with(|leaves| {
            let (a, b) = (leaves[0].1, leaves[1].1);
            (leaves[0].1, leaves[1].1) = (b, a);
        });
        assert!(
            e.contains("is another in the tree"),
            "a constant of another name: {e}"
        );
        let e = with(|leaves| leaves.reverse());
        assert!(e.contains("is another in the tree"), "out of order: {e}");
        let e = with(|leaves| {
            leaves.pop();
        });
        assert!(e.contains("is missing from the tree"), "{e}");
        let e = with(|leaves| leaves.push(leaves[1]));
        assert!(e.contains("is another in the tree"), "one name twice: {e}");
        // (a search goes on in one of the two)
        let e = with(|leaves| leaves.insert(1, (NEXT_X, 0)));
        assert!(e.contains("X is another in the tree"), "two nodes: {e}");
        let e = said(written(|p, t| {
            vec![Holds {
                tree: Some(|_| ()),
                no_tree: true,
                ..both(p, t)
            }]
        }));
        assert!(e.contains("X.p is listed, and there is no tree"), "{e}");
        // A key that says another hash of itself than its name has: the order would be another one.
        let files = written(|p, t| {
            vec![Holds {
                tree: Some(|_| ()),
                ..both(p, t)
            }]
        });
        let img = opened(files.clone());
        let data = ModuleData::read(&img, img.root()).unwrap();
        let (tree, _) = data.const_tries.expect("the tree");
        let listed = |look: Look| {
            let names = data.const_names.iter().zip(&data.constants);
            let names = names.map(|(&n, &c)| (n, Some(c))).collect();
            in_tree(&mut Fields::new(&img), tree, names, |_| look)
        };
        assert!(
            [Look::AtAll, Look::AtItsName, Look::Away]
                .map(listed)
                .iter()
                .all(Result::is_ok)
        );
        let mut files = files;
        let at = (data.const_names[0].0 - 0x1000_0000) as usize + 24;
        files[0][at] ^= 1;
        let e = said(files);
        assert!(e.contains("the name at"), "another hash: {e}");
        // spec 010 FR81: of several, the message says the first one listed, whatever a table's order is.
        let none = |back: bool| {
            said(written(move |p, t| {
                let mut h = Holds {
                    tree: Some(|leaves| leaves.clear()),
                    ..both(p, t)
                };
                if back {
                    h.names.reverse();
                    h.constants.reverse();
                }
                vec![h]
            }))
        };
        for (back, first) in [(false, "X.p is missing"), (true, "X.t is missing")] {
            let e = none(back);
            assert!(e.contains(first), "{first}: {e}");
        }
    }

    /// spec 014 FR90, FR98: a constant whose name no store can hold, for a number below zero in it, is in the tree under that name. It's
    /// told from the number without its sign, and only where the constant isn't to be looked at.
    #[test]
    fn a_name_below_zero_is_in_the_tree() {
        let store = Store::new();
        let b = store.builder();
        let trees: [&[usize]; 5] = [&[0, 1], &[1, 0], &[0], &[1], &[0, 0, 1]];
        let img = alone(&b, |enc| {
            let big = |below_zero| {
                let digits = crate::writer::Says::Big(below_zero, &[5, 1]);
                let digits = enc.to.add(digits, &[]).unwrap();
                let hash = mix_hash(ANONYMOUS_HASH, BIG_NUMBER_HASH);
                let hash = hash.to_le_bytes();
                enc.ctor(2, &[ANONYMOUS, digits], &hash).unwrap()
            };
            let names = [true, false].map(big);
            // (any objects)
            let constants = ["a", "b"].map(|s| enc.string(s).unwrap());
            let tree = |order: &&[usize]| {
                let leaf = |&i: &usize| enc.ctor(0, &[names[i], constants[i]], &[]).unwrap();
                let leaves: Vec<_> = order.iter().map(leaf).collect();
                let leaves = enc.array(&leaves).unwrap();
                let root = enc.ctor(1, &[ANONYMOUS, leaves], &[]).unwrap();
                enc.ctor(1, &[root], &[]).unwrap()
            };
            let mut all: Vec<_> = trees.iter().map(tree).collect();
            all.extend(names);
            all.extend(constants);
            enc.array(&all).unwrap()
        });
        let all: Vec<Ptr> = img.array(img.root()).unwrap().collect();
        let (trees, rest) = all.split_at(trees.len());
        let listed = vec![(rest[0], Some(rest[2])), (rest[1], Some(rest[3]))];
        let said = |tree: Ptr, unfit: Look| {
            let look = |c| if c == rest[2] { unfit } else { Look::AtAll };
            let r = in_tree(&mut Fields::new(&img), tree, listed.clone(), look);
            r.map_or_else(|e| e.to_string(), |()| "right".into())
        };
        // Both keys have one hash, so either may come first.
        assert_eq!(
            [0, 1].map(|i| said(trees[i], Look::Away)),
            ["right", "right"]
        );
        for (i, why) in [(2, "without 5"), (3, "without -5"), (4, "-5 twice")] {
            assert_ne!(said(trees[i], Look::Away), "right", "{why}");
        }
        for look in [Look::AtAll, Look::AtItsName] {
            let e = said(trees[0], look);
            assert!(e.contains("negative Nat"), "{e}");
        }
    }

    /// spec 014 FR20, FR78: a module's file can have a number as an object where Lean has a scalar, or with zeros above its digits: `unsafe` code makes the one, and a module of official
    /// Lean's keeps it. To Lean that's another number than the one that the digits say, so nobody who reads a file takes it for that: not in a name, nor as a literal, a variable or a
    /// field.
    #[test]
    fn a_number_in_another_form_is_refused_wherever_it_stands() {
        use crate::decode::tag::{EXPR_BVAR, EXPR_LIT, EXPR_PROJ};
        let store = Store::new();
        let mut b = store.builder();
        let c = b.mk_name_from_dotted("c");
        let c = b.mk_const(c, LevelsId::EMPTY);
        // What the image has: a name, a literal, a variable and a field of each of these, each with the number that Lean keeps beside it.
        let usual: [&[u64]; 3] = [&[1 << 63], &[u64::MAX], &[0, 1]];
        let odd: [&[u64]; 7] = [
            &[],
            &[0],
            &[5],
            &[(1 << 63) - 1],
            &[5, 0],
            &[1 << 63, 0],
            &[0, 1, 0],
        ];
        let img = alone(&b, |enc| {
            let (c, beside) = enc.expr(c).unwrap();
            let all = usual.iter().chain(&odd).flat_map(|limbs| {
                let n = Natural::from_limbs(limbs.to_vec());
                let of_name = n.to_u64().unwrap_or(BIG_NUMBER_HASH);
                let of_nat = term_data::nat_hash(n.limbs());
                let of_literal = term_data::nat_literal(n.limbs());
                let big = crate::writer::Says::Big(false, limbs);
                let big = enc.to.add(big, &[]).unwrap();
                let literal = enc.ctor(0, &[big], &[]).unwrap();
                // (Lean makes no variable of such a number: what stands beside it is never asked)
                let objects = [
                    (2, vec![ANONYMOUS, big], mix_hash(ANONYMOUS_HASH, of_name)),
                    (EXPR_LIT, vec![literal], term_data::expr_lit(of_literal)),
                    (EXPR_BVAR, vec![big], 0),
                    (
                        EXPR_PROJ,
                        vec![ANONYMOUS, big, c],
                        term_data::expr_proj(ANONYMOUS_HASH, of_nat, beside),
                    ),
                ];
                objects.map(|(tag, fields, number)| {
                    enc.ctor(tag, &fields, &u64::to_le_bytes(number)).unwrap()
                })
            });
            let all: Vec<_> = all.collect();
            enc.array(&all).unwrap()
        });
        let all: Vec<Ptr> = img.array(img.root()).unwrap().collect();
        let (terms, nodes) = (Store::new(), Nodes(&img));
        let mut terms = terms.builder();
        let mut sink = TermsSink(&mut terms);
        let mut dec = Decoder::new(&img, &mut sink);
        let (all, rest) = all.as_chunks::<4>();
        assert!(rest.is_empty() && all.len() == usual.len() + odd.len());
        for (i, &[name, literal, variable, field]) in all.iter().enumerate() {
            let said = [
                dec.name(name).map(drop),
                nodes.name(name).map(drop),
                img.name(name).map(drop),
                dec.expr(literal).map(drop),
                nodes.expr(literal).map(drop),
                nodes.expr(field).map(drop),
                dec.expr(variable).map(drop),
                nodes.expr(variable).map(drop),
                dec.expr(field).map(drop),
            ];
            let said = said.map(|r| r.map_or_else(|e| e.to_string(), |()| "right".into()));
            for (k, said) in said.iter().enumerate() {
                let is_odd = said.contains("isn't written as Lean does");
                assert_eq!(is_odd, i >= usual.len(), "{i}, {k}: {said}");
                // (a variable or a field from 2^32 on is none for the decoder, nor one from 2^20 on for Lean)
                assert!(is_odd || k >= 6 || said == "right", "{i}, {k}: {said}");
            }
        }
    }

    /// spec 014 FR90, FR98: Lean's code finds the number that it keeps beside a name, a level or a term by how many fields its constructor
    /// has to have. One that has another count of them is refused, though it's right by its own count: Lean would read a field for that
    /// number. `unsafe` code can make one, and a module of official Lean's keeps it.
    #[test]
    fn an_object_with_other_fields_than_its_constructor_is_refused() {
        let store = Store::new();
        let mut b = store.builder();
        let (u, x) = (b.mk_name_from_dotted("u"), b.mk_name_from_dotted("X.x"));
        let zero = LevelId::ZERO;
        let nat = b.mk_const(x, LevelsId::EMPTY);
        let bvar = b.mk_bvar(0);
        // Each with the number that it keeps beside it, as it should be: only a field more or less makes it wrong.
        let img = alone(&b, |enc| {
            let (name, text) = (enc.name(u).unwrap(), enc.string("s").unwrap());
            let of_name = mix_hash(b.name_hash(u), lean_string_hash("s"));
            let (level, beside) = enc.level(zero).unwrap();
            let of_level = term_data::level_succ(beside).unwrap();
            let [(f, of_f), (a, of_a)] = [nat, bvar].map(|e| enc.expr(e).unwrap());
            let of_app = term_data::expr_app(of_f, of_a);
            let of_lit = term_data::expr_lit(term_data::nat_literal(&[7]));
            // (these are the words, twice the number and one)
            let (seven, odd) = (15, 3);
            let mut all = Vec::new();
            for more in [None, Some(odd)] {
                let objects = [
                    (1, vec![name, text], of_name),
                    (1, vec![level], of_level),
                    (5, vec![f, a], of_app),
                ];
                for (tag, mut fields, number) in objects {
                    fields.extend(more);
                    all.push(enc.ctor(tag, &fields, &u64::to_le_bytes(number)).unwrap());
                }
                let literal: Vec<_> = [Some(seven), more].into_iter().flatten().collect();
                let literal = enc.ctor(0, &literal, &[]).unwrap();
                all.push(enc.ctor(9, &[literal], &u64::to_le_bytes(of_lit)).unwrap());
            }
            enc.array(&all).unwrap()
        });
        let all: Vec<Ptr> = img.array(img.root()).unwrap().collect();
        let nodes = Nodes(&img);
        let said = |of: &[Ptr]| {
            let each = [
                nodes.name(of[0]).map(drop),
                nodes.level(of[1]).map(drop),
                nodes.expr(of[2]).map(drop),
                nodes.expr(of[3]).map(drop),
            ];
            each.map(|r| r.map_or_else(|e| e.to_string(), |()| "right".into()))
        };
        let (right, odd) = all.split_at(4);
        assert_eq!(said(right), ["right"; 4]);
        let found = ["1 with 3", "1 with 2", "5 with 3", "0 with 2"];
        for (e, found) in said(odd).iter().zip(found) {
            assert!(
                e.contains(&format!("found the constructor {found} fields")),
                "{e}"
            );
        }
    }
}
