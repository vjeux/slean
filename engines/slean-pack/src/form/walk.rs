//! A module's objects, gone through once: each becomes a row of the file, its parts before it, so that the rows have the numbers of the file's own order
//! ([`super::layout::module::SHOWN`]) as they come.
//!
//! An object is a name, a level or an expression only where all that Lean keeps beside it is what its parts make of it: its hash, or its word `data`. Anything
//! else is a value like any other, and comes back as it was.

use super::gathered::Gathered;
use crate::adapter::Error;
use crate::format::{Ref, value_kind};
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::names::Part;
use slean_base::number::Natural;
use slean_base::term_data::{self, Levels};
use slean_olean::decode::tag;
use slean_olean::image::{TAG_PROMISE, TAG_REF, TAG_TASK, TAG_THUNK};
use slean_olean::layout::is_an_element;
use slean_olean::writer::{Child, Node, ObjGraph, Round};
use slean_term::{
    BinderInfo, Builder, DataValue, ExprId, ExprView, FVarId, KVMap, LevelId, LevelsId, MDataId,
    NameId, NameView, NatValue, Preresolved, SourceInfo, Substring, SyntaxId, SyntaxNode, Terms,
    TermsMut,
};

type Result<T> = std::result::Result<T, Error>;

/// What an object holds, where it's a constructor's.
type Ctor<'g, Id> = (u8, Vec<Child<Id>>, &'g [u8]);

/// What was found of a module's objects.
pub(super) struct Walk<'g, 's, G: ObjGraph> {
    pub g: &'g G,
    pub rows: Gathered<'s>,
    /// Lean's word `data` of each level and each expression, by its row.
    level_data: Vec<u64>,
    expr_data: Vec<u64>,
    /// What each object is that was asked as one of these: `None` where it's none.
    names: FxHashMap<G::Id, Option<NameId>>,
    levels: FxHashMap<G::Id, Option<LevelId>>,
    lists: FxHashMap<G::Id, Option<(LevelsId, Levels)>>,
    mdatas: FxHashMap<G::Id, Option<MDataId>>,
    syntaxes: FxHashMap<G::Id, SyntaxId>,
    exprs: FxHashMap<G::Id, ExprId>,
    /// Those that look like an expression and are none.
    no_exprs: FxHashSet<G::Id>,
    others: FxHashMap<G::Id, Ref>,
}

impl<'g, 's, G: ObjGraph> Walk<'g, 's, G> {
    pub fn new(g: &'g G, terms: Builder<'s>) -> Self {
        Walk {
            g,
            rows: Gathered::new(terms),
            level_data: vec![term_data::LEVEL_ZERO],
            expr_data: Vec::new(),
            names: FxHashMap::default(),
            levels: FxHashMap::default(),
            lists: FxHashMap::default(),
            mdatas: FxHashMap::default(),
            syntaxes: FxHashMap::default(),
            exprs: FxHashMap::default(),
            no_exprs: FxHashSet::default(),
            others: FxHashMap::default(),
        }
    }

    /// The object `c`, where it's a constructor's with so many fields.
    fn ctor(&self, c: Child<G::Id>, n: usize) -> Result<Option<Ctor<'g, G::Id>>> {
        let Child::Obj(id) = c else { return Ok(None) };
        Ok(match self.g.node(id)? {
            Node::Ctor {
                tag,
                fields,
                scalars,
            } if fields.len() == n => Some((tag, fields, scalars)),
            _ => None,
        })
    }

    /// The text that `c` is.
    fn text(&self, c: Child<G::Id>) -> Result<Option<&'g str>> {
        let Child::Obj(id) = c else { return Ok(None) };
        Ok(match self.g.node(id)? {
            Node::String(bytes, _) => std::str::from_utf8(bytes).ok(),
            _ => None,
        })
    }

    /// The natural number that `c` is, written as Lean writes it: below 2^63 in the word itself, else its digits, the last of which isn't 0.
    fn nat(&self, c: Child<G::Id>) -> Result<Option<Natural>> {
        let id = match c {
            Child::Scalar(word) => return Ok(Some(Natural::from(word >> 1))),
            Child::Obj(id) => id,
        };
        Ok(match self.g.node(id)? {
            Node::Mpz(false, limbs)
                if !matches!(limbs[..], [] | [..0x8000_0000_0000_0000] | [.., 0]) =>
            {
                Some(Natural::from_limbs(limbs))
            }
            _ => None,
        })
    }

    pub fn small(&self, c: Child<G::Id>) -> Result<Option<u64>> {
        Ok(self.nat(c)?.and_then(|n| n.to_u64()))
    }

    fn nat_value(&mut self, n: Natural) -> NatValue {
        match n.to_u64() {
            Some(n) => NatValue::Small(n),
            None => NatValue::Big(self.rows.terms.intern_big_nat(n)),
        }
    }

    /// The elements of the list that `c` is.
    fn list(&self, mut c: Child<G::Id>) -> Result<Option<Vec<Child<G::Id>>>> {
        let mut all = Vec::new();
        while c != Child::Scalar(1) {
            let Some((1, cell, [])) = self.ctor(c, 2)? else {
                return Ok(None);
            };
            all.push(cell[0]);
            c = cell[1];
        }
        Ok(Some(all))
    }

    /// The name that `c` is. (Its parts one after the other, and not by recursion: it has any number of them.)
    pub fn name(&mut self, mut c: Child<G::Id>) -> Result<Option<NameId>> {
        let mut parts = Vec::new();
        let mut so_far = loop {
            let id = match c {
                Child::Scalar(1) => break Some(NameId::ANONYMOUS),
                Child::Scalar(_) => break None,
                Child::Obj(id) => id,
            };
            if let Some(known) = self.names.get(&id) {
                break *known;
            }
            match self.ctor(c, 2)? {
                Some((tag @ 1..=2, fields, scalars)) if scalars.len() == 8 => {
                    c = fields[0];
                    parts.push((id, tag, fields[1], scalars));
                }
                _ => {
                    self.names.insert(id, None);
                    break None;
                }
            }
        };
        for (id, tag, last, hash) in parts.into_iter().rev() {
            if let Some(prefix) = so_far {
                // (its hash first: what's no name leaves no row behind)
                let above = self.rows.terms.name_hash(prefix);
                let is =
                    |part: Part<'_>| slean_base::names::hash(above, part).to_le_bytes() == *hash;
                let view = match tag {
                    1 => {
                        let text = self.text(last)?.filter(|s| is(Part::Str(s)));
                        text.map(|s| NameView::Str(prefix, self.rows.terms.intern_str(s)))
                    }
                    _ => {
                        let is = |n: &Natural| match n.to_u64() {
                            Some(n) => is(Part::Num(n)),
                            None => is(Part::Big(&n.to_string())),
                        };
                        let n = self.nat(last)?.filter(is);
                        n.map(|n| NameView::Num(prefix, self.rows.terms.mk_name_number_of(&n)))
                    }
                };
                so_far = view.map(|view| self.rows.terms.intern_name(view));
            }
            self.names.insert(id, so_far);
        }
        Ok(so_far)
    }

    fn data_of(scalars: &[u8]) -> Option<u64> {
        scalars.first_chunk().map(|b| u64::from_le_bytes(*b))
    }

    /// The level that `c` is.
    fn level(&mut self, c: Child<G::Id>) -> Result<Option<LevelId>> {
        let root = match c {
            Child::Scalar(1) => return Ok(Some(LevelId(0))),
            Child::Scalar(_) => return Ok(None),
            Child::Obj(id) => id,
        };
        let mut open: Vec<(G::Id, Ctor<'g, G::Id>, usize)> = Vec::new();
        let mut next = Some(root);
        loop {
            if let Some(id) = next.take().filter(|id| !self.levels.contains_key(id)) {
                match self.g.node(id)? {
                    Node::Ctor {
                        tag: tag @ 1..=5,
                        fields,
                        scalars,
                    } if scalars.len() == 8
                        && fields.len() == [1, 2, 2, 1, 1][usize::from(tag) - 1] =>
                    {
                        open.push((id, (tag, fields, scalars), 0));
                    }
                    _ => _ = self.levels.insert(id, None),
                }
            }
            let Some((_, (tag, fields, _), done)) = open.last_mut() else {
                break;
            };
            if *tag <= tag::LEVEL_IMAX && *done < fields.len() {
                *done += 1;
                if let Child::Obj(id) = fields[*done - 1] {
                    next = Some(id);
                }
                continue;
            }
            let (id, of, _) = open.pop().expect("the last one");
            let made = self.level_of(&of)?;
            self.levels.insert(id, made);
        }
        Ok(self.levels[&root])
    }

    fn level_of(&mut self, (tag, fields, scalars): &Ctor<'g, G::Id>) -> Result<Option<LevelId>> {
        let part = |s: &Self, i: usize| match fields[i] {
            Child::Scalar(1) => Some(LevelId(0)),
            Child::Scalar(_) => None,
            Child::Obj(id) => s.levels.get(&id).copied().flatten(),
        };
        let data = |s: &Self, l: LevelId| s.level_data[l.0 as usize];
        let (view, word) = match *tag {
            tag::LEVEL_SUCC => {
                let Some(a) = part(self, 0) else {
                    return Ok(None);
                };
                (
                    slean_term::LevelView::Succ(a),
                    term_data::level_succ(data(self, a)).ok(),
                )
            }
            tag @ (tag::LEVEL_MAX | tag::LEVEL_IMAX) => {
                let Some((a, b)) = part(self, 0).zip(part(self, 1)) else {
                    return Ok(None);
                };
                let (x, y) = (data(self, a), data(self, b));
                match tag {
                    tag::LEVEL_MAX => (
                        slean_term::LevelView::Max(a, b),
                        term_data::level_max(x, y).ok(),
                    ),
                    _ => (
                        slean_term::LevelView::IMax(a, b),
                        term_data::level_imax(x, y).ok(),
                    ),
                }
            }
            tag => {
                let Some(n) = self.name(fields[0])? else {
                    return Ok(None);
                };
                let hash = self.rows.terms.name_hash(n);
                match tag {
                    tag::LEVEL_PARAM => (
                        slean_term::LevelView::Param(n),
                        Some(term_data::level_param(hash)),
                    ),
                    _ => (
                        slean_term::LevelView::MVar(n),
                        Some(term_data::level_mvar(hash)),
                    ),
                }
            }
        };
        let Some(word) = word.filter(|word| Self::data_of(scalars) == Some(*word)) else {
            return Ok(None);
        };
        let l = self.rows.terms.intern_level(view);
        if l.0 as usize == self.level_data.len() {
            self.level_data.push(word);
        }
        Ok(Some(l))
    }

    /// The levels of the list that `c` is, and what they bring into the word of a constant.
    fn levels(&mut self, c: Child<G::Id>) -> Result<Option<(LevelsId, Levels)>> {
        if let Child::Obj(id) = c
            && let Some(known) = self.lists.get(&id)
        {
            return Ok(*known);
        }
        let made = match self.list(c)? {
            None => None,
            Some(its) => {
                let its = its
                    .into_iter()
                    .map(|l| self.level(l))
                    .collect::<Result<Option<Vec<_>>>>()?;
                its.map(|its| {
                    let word = its.iter().fold(Levels::NONE, |all, l| {
                        all.and(self.level_data[l.0 as usize])
                    });
                    (self.rows.terms.intern_levels(&its), word)
                })
            }
        };
        if let Child::Obj(id) = c {
            self.lists.insert(id, made);
        }
        Ok(made)
    }
}

/// What a flag's bytes say: one byte, alone or with the rest of its word, which is 0.
pub(super) fn flag(scalars: &[u8]) -> Option<bool> {
    let (first, rest) = scalars.split_first()?;
    let is_one = *first <= 1 && matches!(rest.len(), 0 | 7) && rest.iter().all(|b| *b == 0);
    is_one.then_some(*first == 1)
}

// ----- What an expression's metadata has -----

impl<'g, G: ObjGraph> Walk<'g, '_, G> {
    /// The metadata that `c` is.
    fn mdata(&mut self, c: Child<G::Id>) -> Result<Option<MDataId>> {
        if let Child::Obj(id) = c
            && let Some(known) = self.mdatas.get(&id)
        {
            return Ok(*known);
        }
        let pairs = self.list(c)?;
        let entries = pairs.map(|pairs| {
            pairs
                .into_iter()
                .map(|pair| self.entry(pair))
                .collect::<Result<Option<Vec<_>>>>()
        });
        let made = entries
            .transpose()?
            .flatten()
            .map(|entries| self.rows.terms.intern_mdata(KVMap(entries)));
        if let Child::Obj(id) = c {
            self.mdatas.insert(id, made);
        }
        Ok(made)
    }

    /// The key and the value that the pair `c` is.
    fn entry(&mut self, c: Child<G::Id>) -> Result<Option<(NameId, DataValue)>> {
        let Some((0, pair, [])) = self.ctor(c, 2)? else {
            return Ok(None);
        };
        let Some(key) = self.name(pair[0])? else {
            return Ok(None);
        };
        Ok(self.data_value(pair[1])?.map(|value| (key, value)))
    }

    fn data_value(&mut self, c: Child<G::Id>) -> Result<Option<DataValue>> {
        if let Some((1, _, scalars)) = self.ctor(c, 0)? {
            return Ok(flag(scalars).map(DataValue::Bool));
        }
        let Some((tag, value, [])) = self.ctor(c, 1)? else {
            return Ok(None);
        };
        Ok(match tag {
            0 => self
                .text(value[0])?
                .map(|s| DataValue::String(self.rows.terms.intern_str(s))),
            2 => self.name(value[0])?.map(DataValue::Name),
            3 => self
                .nat(value[0])?
                .map(|n| DataValue::Nat(self.nat_value(n))),
            4 => self.int(value[0])?.map(|(neg, n)| DataValue::Int {
                neg,
                mag: self.nat_value(n),
            }),
            5 => self.syntax(value[0])?.map(DataValue::Syntax),
            _ => None,
        })
    }

    /// The integer that `c` is, written as Lean writes it: one that has room in 32 bits by just these in the word itself (`lean_int64_to_int`), else its digits.
    fn int(&self, c: Child<G::Id>) -> Result<Option<(bool, Natural)>> {
        let id = match c {
            Child::Scalar(word) => {
                let Ok(bits) = u32::try_from(word >> 1) else {
                    return Ok(None);
                };
                let n = bits as i32;
                return Ok(Some((n < 0, Natural::from(u64::from(n.unsigned_abs())))));
            }
            Child::Obj(id) => id,
        };
        Ok(match self.g.node(id)? {
            Node::Mpz(neg, limbs) if limbs.last().is_some_and(|l| *l != 0) => {
                let fits = limbs[1..].is_empty() && limbs[0] <= i32::MAX as u64 + u64::from(neg);
                (!fits).then(|| (neg, Natural::from_limbs(limbs)))
            }
            _ => None,
        })
    }

    fn substring(&mut self, c: Child<G::Id>) -> Result<Option<Substring>> {
        let Some((0, its, [])) = self.ctor(c, 3)? else {
            return Ok(None);
        };
        let (text, start, stop) = (self.text(its[0])?, self.small(its[1])?, self.small(its[2])?);
        let Some(((text, start), stop)) = text.zip(start).zip(stop) else {
            return Ok(None);
        };
        Ok(Some(Substring {
            str: self.rows.terms.intern_str(text),
            start,
            stop,
        }))
    }

    fn source_info(&mut self, c: Child<G::Id>) -> Result<Option<SourceInfo>> {
        if c == Child::Scalar(2 << 1 | 1) {
            return Ok(Some(SourceInfo::None));
        }
        if let Some((0, its, [])) = self.ctor(c, 4)? {
            let (leading, pos) = (self.substring(its[0])?, self.small(its[1])?);
            let (trailing, end_pos) = (self.substring(its[2])?, self.small(its[3])?);
            let its = leading.zip(pos).zip(trailing.zip(end_pos));
            return Ok(its.map(
                |((leading, pos), (trailing, end_pos))| SourceInfo::Original {
                    leading,
                    pos,
                    trailing,
                    end_pos,
                },
            ));
        }
        let Some((1, its, canonical)) = self.ctor(c, 2)? else {
            return Ok(None);
        };
        let its = self
            .small(its[0])?
            .zip(self.small(its[1])?)
            .zip(flag(canonical));
        Ok(
            its.map(|((pos, end_pos), canonical)| SourceInfo::Synthetic {
                pos,
                end_pos,
                canonical,
            }),
        )
    }

    /// The syntax that `c` is. (Not by recursion: it's as deep as it likes. And one that somebody else holds, too, is gone through once: a few of these can hold
    /// each other so that there are 2^n ways to the last one.)
    fn syntax(&mut self, c: Child<G::Id>) -> Result<Option<SyntaxId>> {
        /// A node whose parts are gone through, those that are done in `args`.
        struct Open<Id> {
            id: Child<Id>,
            info: SourceInfo,
            kind: NameId,
            parts: Vec<Child<Id>>,
            args: Vec<SyntaxId>,
        }
        let mut open: Vec<Open<G::Id>> = Vec::new();
        let mut next = c;
        loop {
            let known = match next {
                Child::Obj(id) => self.syntaxes.get(&id).copied(),
                Child::Scalar(_) => None,
            };
            let mut made = match self.ctor(next, 3)? {
                _ if known.is_some() => known,
                Some((1, its, [])) => {
                    let (info, kind) = (self.source_info(its[0])?, self.name(its[1])?);
                    let parts = match its[2] {
                        Child::Obj(id) => self.g.node(id)?,
                        Child::Scalar(_) => return Ok(None),
                    };
                    let (Some((info, kind)), Node::Array(parts)) = (info.zip(kind), parts) else {
                        return Ok(None);
                    };
                    let args = Vec::with_capacity(parts.len());
                    open.push(Open {
                        id: next,
                        info,
                        kind,
                        parts,
                        args,
                    });
                    None
                }
                _ => {
                    let Some(leaf) = self.syntax_leaf(next)? else {
                        return Ok(None);
                    };
                    Some(self.rows.terms.intern_syntax(leaf))
                }
            };
            next = loop {
                let Some(at) = open.last_mut() else {
                    return Ok(made);
                };
                at.args.extend(made.take());
                if let Some(part) = at.parts.get(at.args.len()) {
                    break *part;
                }
                let Open {
                    id,
                    info,
                    kind,
                    args,
                    ..
                } = open.pop().expect("the last one");
                let its = self
                    .rows
                    .terms
                    .intern_syntax(SyntaxNode::Node { info, kind, args });
                if let Child::Obj(id) = id
                    && !self.g.held_once(id)
                {
                    self.syntaxes.insert(id, its);
                }
                made = Some(its);
            };
        }
    }

    /// The syntax that `c` is, where it's one without parts.
    fn syntax_leaf(&mut self, c: Child<G::Id>) -> Result<Option<SyntaxNode>> {
        if c == Child::Scalar(1) {
            return Ok(Some(SyntaxNode::Missing));
        }
        if let Some((2, its, [])) = self.ctor(c, 2)? {
            let its = self.source_info(its[0])?.zip(self.text(its[1])?);
            return Ok(its.map(|(info, val)| SyntaxNode::Atom {
                info,
                val: self.rows.terms.intern_str(val),
            }));
        }
        let Some((3, its, [])) = self.ctor(c, 4)? else {
            return Ok(None);
        };
        let (info, raw_val) = (self.source_info(its[0])?, self.substring(its[1])?);
        let (val, all) = (self.name(its[2])?, self.list(its[3])?);
        let Some(all) = all else { return Ok(None) };
        let all = all.into_iter().map(|p| self.preresolved(p));
        let preresolved = all.collect::<Result<Option<Vec<_>>>>()?;
        let its = info.zip(raw_val).zip(val.zip(preresolved));
        Ok(
            its.map(|((info, raw_val), (val, preresolved))| SyntaxNode::Ident {
                info,
                raw_val,
                val,
                preresolved,
            }),
        )
    }

    fn preresolved(&mut self, c: Child<G::Id>) -> Result<Option<Preresolved>> {
        if let Some((0, its, [])) = self.ctor(c, 1)? {
            return Ok(self.name(its[0])?.map(Preresolved::Namespace));
        }
        let Some((1, its, [])) = self.ctor(c, 2)? else {
            return Ok(None);
        };
        let (name, fields) = (self.name(its[0])?, self.list(its[1])?);
        let Some((name, fields)) = name.zip(fields) else {
            return Ok(None);
        };
        let field = |f| Ok(self.text(f)?.map(|f| self.rows.terms.intern_str(f)));
        let fields = fields
            .into_iter()
            .map(field)
            .collect::<Result<Option<Vec<_>>>>()?;
        Ok(fields.map(|fields| Preresolved::Decl(name, fields)))
    }
}

// ----- Expressions, and everything else -----

/// What an object is that somebody holds.
enum Known<'g, Id> {
    Is(Ref),
    /// One that wasn't gone through yet.
    Other(Id, Node<'g, Id>),
}

/// What has to have its row before `node` gets one: all that it holds. (Of what's no data nothing: that's an error, and a cell can hold itself.)
fn parts<'n, Id>(node: &'n Node<'_, Id>) -> &'n [Child<Id>] {
    match node {
        Node::Ref(_) | Node::Promise(_) | Node::Closure { .. } => &[],
        _ => node.children(),
    }
}

/// How many fields an expression's constructors have, by their tags, and which of these are expressions.
const EXPRS: [(usize, &[usize]); 12] = [
    (1, &[]),
    (1, &[]),
    (1, &[]),
    (1, &[]),
    (2, &[]),
    (2, &[0, 1]),
    (3, &[1, 2]),
    (3, &[1, 2]),
    (4, &[1, 2, 3]),
    (1, &[]),
    (2, &[1]),
    (3, &[2]),
];

/// An expression's object whose subterms are gone through.
struct Open<'g, Id> {
    id: Id,
    tag: u8,
    fields: Vec<Child<Id>>,
    scalars: &'g [u8],
    /// Its first part, where that isn't a subterm: a binder's or a structure's name, or the metadata. It's gone through before the subterms.
    first: u32,
    /// Its subterms so far.
    kids: [ExprId; 3],
    done: usize,
}

/// Whether an object with this tag, so many fields and these scalars can be an expression: a binder has its flag behind its word, alone or in a word of its own.
fn is_like_an_expr(tag: u8, fields: usize, scalars: &[u8]) -> bool {
    let long = match tag {
        tag::EXPR_LAM | tag::EXPR_FORALL | tag::EXPR_LET => matches!(scalars.len(), 9 | 16),
        _ => scalars.len() == 8,
    };
    EXPRS
        .get(usize::from(tag))
        .is_some_and(|(n, _)| *n == fields)
        && long
}

impl<'g, G: ObjGraph> Walk<'g, '_, G> {
    /// `id` as an expression whose subterms are still to be gone through; `None` where it's none.
    fn open(&mut self, id: G::Id) -> Result<Option<Open<'g, G::Id>>> {
        let Node::Ctor {
            tag,
            fields,
            scalars,
        } = self.g.node(id)?
        else {
            return Ok(None);
        };
        if !is_like_an_expr(tag, fields.len(), scalars) {
            return Ok(None);
        }
        let first = match tag {
            tag::EXPR_LAM | tag::EXPR_FORALL | tag::EXPR_LET | tag::EXPR_PROJ => {
                self.name(fields[0])?.map(|n| n.0)
            }
            tag::EXPR_MDATA => self.mdata(fields[0])?.map(|m| m.0),
            _ => Some(0),
        };
        let kids = [ExprId(0); 3];
        Ok(first.map(|first| Open {
            id,
            tag,
            fields,
            scalars,
            first,
            kids,
            done: 0,
        }))
    }

    /// The expression that `c` is.
    pub fn expr(&mut self, c: Child<G::Id>) -> Result<Option<ExprId>> {
        let Child::Obj(root) = c else { return Ok(None) };
        if let Some(known) = self.exprs.get(&root) {
            return Ok(Some(*known));
        }
        let mut open: Vec<Open<'g, G::Id>> = Vec::new();
        let mut next = root;
        loop {
            // What the last one is that was asked for. (One that only its parent has was come to from there alone.)
            let known = match self.g.held_once(next) {
                true => None,
                false => self.exprs.get(&next).copied(),
            };
            let mut made = match known {
                Some(known) => Some(known),
                None if self.no_exprs.contains(&next) => None,
                None => match self.open(next)? {
                    None => {
                        self.no_exprs.insert(next);
                        None
                    }
                    Some(its) => {
                        open.push(its);
                        // (it has no subterm yet)
                        Some(ExprId(u32::MAX))
                    }
                },
            };
            next = loop {
                let Some(at) = open.last_mut() else {
                    return Ok(made);
                };
                let kids = EXPRS[usize::from(at.tag)].1;
                match made {
                    Some(ExprId(u32::MAX)) => {}
                    Some(e) => {
                        at.kids[at.done] = e;
                        at.done += 1;
                    }
                    // (one whose subterm is none is none)
                    None => {
                        self.no_exprs.insert(at.id);
                        open.pop();
                        continue;
                    }
                }
                match kids.get(at.done).map(|kid| at.fields[*kid]) {
                    Some(Child::Obj(id)) => break id,
                    Some(Child::Scalar(_)) => made = None,
                    None => {
                        let at = open.pop().expect("the last one");
                        made = self.expr_of(&at)?;
                        match made {
                            None => _ = self.no_exprs.insert(at.id),
                            // (a constant's type is come to once for each official file that shows it, whoever holds it)
                            Some(e) if open.is_empty() || !self.g.held_once(at.id) => {
                                self.exprs.insert(at.id, e);
                            }
                            Some(_) => {}
                        }
                    }
                }
            };
        }
    }

    fn expr_of(&mut self, at: &Open<'g, G::Id>) -> Result<Option<ExprId>> {
        let is = |its: &(ExprView, u64)| Self::data_of(at.scalars) == Some(its.1);
        let Some((view, word)) = self.view_of(at)?.filter(is) else {
            return Ok(None);
        };
        let e = self.rows.expr(&view)?;
        if e.0 as usize == self.expr_data.len() {
            self.expr_data.push(word);
        }
        Ok(Some(e))
    }

    /// What the expression `at` says, and Lean's word for that.
    fn view_of(&mut self, at: &Open<'g, G::Id>) -> Result<Option<(ExprView, u64)>> {
        let f = &at.fields;
        let kid = |s: &Self, i: usize| (at.kids[i], s.expr_data[at.kids[i].0 as usize]);
        let name = NameId(at.first);
        Ok(match at.tag {
            tag::EXPR_BVAR => self.small(f[0])?.and_then(|i| {
                let word = term_data::expr_bvar(i).ok()?;
                Some((ExprView::BVar(u32::try_from(i).ok()?), word))
            }),
            tag::EXPR_FVAR => self.name(f[0])?.map(|n| {
                let word = term_data::expr_fvar(self.rows.terms.name_hash(n));
                (ExprView::FVar(FVarId(n.0)), word)
            }),
            tag::EXPR_MVAR => self.name(f[0])?.map(|n| {
                (
                    ExprView::MVar(n),
                    term_data::expr_mvar(self.rows.terms.name_hash(n)),
                )
            }),
            tag::EXPR_SORT => self.level(f[0])?.map(|l| {
                (
                    ExprView::Sort(l),
                    term_data::expr_sort(self.level_data[l.0 as usize]),
                )
            }),
            tag::EXPR_CONST => {
                let Some(n) = self.name(f[0])? else {
                    return Ok(None);
                };
                self.levels(f[1])?.map(|(ls, all)| {
                    (
                        ExprView::Const(n, ls),
                        term_data::expr_const(self.rows.terms.name_hash(n), all),
                    )
                })
            }
            tag::EXPR_APP => {
                let ((f, d), (a, e)) = (kid(self, 0), kid(self, 1));
                Some((ExprView::App(f, a), term_data::expr_app(d, e)))
            }
            tag @ (tag::EXPR_LAM | tag::EXPR_FORALL) => {
                let (info, rest) = (at.scalars[8], &at.scalars[9..]);
                let info = BinderInfo::from_u8(info).filter(|_| rest.iter().all(|b| *b == 0));
                let ((t, d), (b, e)) = (kid(self, 0), kid(self, 1));
                info.map(|info| match tag {
                    tag::EXPR_LAM => (ExprView::Lam(name, t, b, info), term_data::expr_lam(d, e)),
                    _ => (ExprView::Pi(name, t, b, info), term_data::expr_forall(d, e)),
                })
            }
            tag::EXPR_LET => {
                let ((t, d), (v, e), (b, g)) = (kid(self, 0), kid(self, 1), kid(self, 2));
                flag(&at.scalars[8..]).map(|have| {
                    (
                        ExprView::Let(name, t, v, b, have),
                        term_data::expr_let(d, e, g, have),
                    )
                })
            }
            tag::EXPR_LIT => match self.ctor(f[0], 1)? {
                Some((0, n, [])) => self.nat(n[0])?.map(|n| {
                    let word = term_data::expr_lit(term_data::nat_literal(n.limbs()));
                    (ExprView::Nat(self.nat_value(n)), word)
                }),
                Some((1, s, [])) => self.text(s[0])?.map(|s| {
                    let s = self.rows.terms.intern_str(s);
                    (
                        ExprView::Str(s),
                        term_data::expr_lit(self.rows.terms.str_hash(s)),
                    )
                }),
                _ => None,
            },
            tag::EXPR_MDATA => {
                let (e, d) = kid(self, 0);
                Some((
                    ExprView::MData(MDataId(at.first), e),
                    term_data::expr_mdata(d),
                ))
            }
            _ => self.small(f[1])?.and_then(|i| {
                let (e, d) = kid(self, 0);
                let word = term_data::expr_proj(self.rows.terms.name_hash(name), i, d);
                Some((ExprView::Proj(name, u32::try_from(i).ok()?, e), word))
            }),
        })
    }

    /// What refers to the object `c`, whatever it is: its row, once those of its parts are there.
    pub fn value(&mut self, c: Child<G::Id>) -> Result<Ref> {
        /// An object whose parts are gone through, those that are done in `refs`.
        struct Other<'g, Id> {
            id: Id,
            node: Node<'g, Id>,
            refs: Vec<Ref>,
        }
        let mut open: Vec<Other<'g, G::Id>> = Vec::new();
        let mut round = Round::default();
        let mut next = c;
        loop {
            let mut done = match self.known(next)? {
                Known::Is(r) => Some(r),
                Known::Other(id, node) => {
                    let refs = Vec::with_capacity(parts(&node).len());
                    open.push(Other { id, node, refs });
                    if round.is_one(open.iter().map(|at| at.id)) {
                        return Err(Error::Unstorable("an object that holds itself".into()));
                    }
                    None
                }
            };
            next = loop {
                let Some(at) = open.last_mut() else {
                    return Ok(done.expect("the first one's"));
                };
                at.refs.extend(done.take());
                if let Some(part) = parts(&at.node).get(at.refs.len()) {
                    break *part;
                }
                let at = open.pop().expect("the last one");
                let made = self.value_of(&at.node, &at.refs)?;
                if !self.g.held_once(at.id) {
                    self.others.insert(at.id, made);
                }
                done = Some(made);
            };
        }
    }

    /// What refers to `c`, where it's no object, one that was gone through before, or a name or an expression; else the object.
    fn known(&mut self, c: Child<G::Id>) -> Result<Known<'g, G::Id>> {
        let id = match c {
            Child::Scalar(word) => return Ok(Known::Is(Ref::Scalar(word >> 1))),
            Child::Obj(id) => id,
        };
        if let Some(known) = self.others.get(&id) {
            return Ok(Known::Is(*known));
        }
        let node = self.g.node(id)?;
        let typed = match &node {
            Node::Ctor {
                tag: 1..=2,
                fields,
                scalars,
            } if fields.len() == 2 && scalars.len() == 8 => self.name(c)?.map(|n| Ref::Name(n.0)),
            _ => None,
        };
        let typed = match &node {
            Node::Ctor {
                tag,
                fields,
                scalars,
            } if typed.is_none() && is_like_an_expr(*tag, fields.len(), scalars) => {
                self.expr(c)?.map(|e| Ref::Expr(e.0))
            }
            _ => typed,
        };
        Ok(match typed {
            Some(r) => {
                self.others.insert(id, r);
                Known::Is(r)
            }
            None => Known::Other(id, node),
        })
    }

    fn value_of(&mut self, node: &Node<'g, G::Id>, refs: &[Ref]) -> Result<Ref> {
        let values = &mut self.rows.values;
        Ok(match node {
            Node::Ctor { tag, scalars, .. } => {
                // (in whole words, as the small allocator's objects are: a Lean without it ends one with its last scalar)
                let mut scalars = std::borrow::Cow::Borrowed(*scalars);
                let whole = scalars.len().next_multiple_of(8);
                if scalars.len() != whole {
                    scalars.to_mut().resize(whole, 0);
                }
                Ref::Value(values.intern(value_kind::CTOR, *tag, refs, &scalars)?)
            }
            Node::Array(_) => Ref::Value(values.intern(value_kind::ARRAY, 0, refs, &[])?),
            Node::ScalarArray(elem, data) if is_an_element(*elem) => {
                Ref::Value(values.intern(value_kind::SARRAY, *elem, &[], data)?)
            }
            Node::ScalarArray(elem, _) => {
                return Err(Error::Unstorable(format!(
                    "an array of numbers of {elem} bytes"
                )));
            }
            Node::String(bytes, _) => {
                let text = std::str::from_utf8(bytes);
                let text =
                    text.map_err(|_| Error::Unstorable("a string that is no UTF-8".into()))?;
                Ref::Str(self.rows.terms.intern_str(text).0)
            }
            Node::Mpz(neg, limbs) => {
                let bytes: Vec<u8> = limbs.iter().flat_map(|l| l.to_le_bytes()).collect();
                Ref::Nat(values.intern(value_kind::NAT, u8::from(*neg), &[], &bytes)?)
            }
            Node::Thunk(_) => Ref::Value(values.intern(value_kind::THUNK, TAG_THUNK, refs, &[])?),
            Node::Task(_) => Ref::Value(values.intern(value_kind::THUNK, TAG_TASK, refs, &[])?),
            Node::Ref(_) => return Err(Error::Unstorable(crate::adapter::no_data(TAG_REF))),
            Node::Promise(_) => {
                return Err(Error::Unstorable(crate::adapter::no_data(TAG_PROMISE)));
            }
            Node::Closure { .. } => return Err(Error::Unstorable("a closure".into())),
        })
    }
}
