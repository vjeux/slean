//! spec 043 FR39: what one command of a module refers to, as the module's file keeps it: what a walk through the command's info trees found ([`super::found`]). A build that
//! gives the command back has no such trees, and has this in their place.
//!
//! It says the same wherever the command stands by then. A place is told by its command's first line: that of a `variable` further up, where it's in that one's text. A variable is
//! told by how far its number is from the first one that the command took.

use super::decl_info;
use super::found::{Around, Found, Named, One, Walk};
use crate::reuse::kept::same;
use lean_obj::{LArray, LByteArray, Nat, Obj, Shared, Value};
use lean_types::Prod;
use lean_types::init::meta_types::NameGenerator;
use lean_types::init::prelude::{Name, NameView, Syntax};
use lean_types::lean::elab::info_tree::types::{
    CustomInfo, Info, InfoState, InfoTree, InfoTreeView, InfoView,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_pack::form::layout::{folded, number, put_number, unfolded};

/// What a command refers to.
#[derive(Clone)]
pub struct Refs {
    /// The commands further up in whose text some of its places are, by their numbers in the file.
    pub others: Vec<usize>,
    names: Shared<LArray<Name>>,
    /// The numbers of [`Refs::of`], one after the other.
    numbers: Vec<u8>,
}

/// Where the commands of a text begin: at which line, and at which UTF-16 unit of that.
pub type Begins<'a> = &'a [[usize; 2]];

/// How a reference is told: whether it's what defines its identifier, whether a declaration is around it, whether that's the last one's, and whether it's in another command's text.
const BINDER: u64 = 1;
const PARENT: u64 = 2;
const ANOTHER: u64 = 4;

impl Refs {
    /// What was `found` in the info trees at the addresses `trees`, which are those of the command number `own`, whose fresh names go on from `fresh`; `env` is what the
    /// file leaves. An error where it can't be told for another text.
    pub fn of(
        found: &Found,
        trees: &[usize],
        (own, begins): (usize, Begins<'_>),
        fresh: &NameGenerator,
        env: &LeanEnvironment,
    ) -> Result<Refs, String> {
        let kept = found.kept.as_ref().ok_or("nobody has looked")?;
        let (mut idents, mut parents) = (Numbered::default(), Numbered::default());
        let (mut refs, mut aliases, mut count) = (Vec::new(), Vec::new(), [0, 0]);
        let mut others = Numbered::default();
        let mut line_before = 0;
        for tree in trees {
            let piece = kept
                .pieces
                .get(tree)
                .ok_or("one of its info trees is none that was reported")?;
            if piece.is_unexpected {
                return Err("its info trees have a node without a context".into());
            }
            if piece.of_linters {
                return Err("its linters refer to something".into());
            }
            for r in &found.refs[piece.refs.clone()] {
                let [line, character, end_line, end_character] =
                    r.place.each_ref().map(Nat::to_small);
                let place = (line.zip(character)).zip(end_line.zip(end_character));
                let ((line, character), (end_line, end_character)) =
                    place.ok_or("a place that's no place")?;
                let of = begins.partition_point(|begins| *begins <= [line, character]);
                let of = of.checked_sub(1).filter(|of| *of <= own);
                let of = of.ok_or("it refers to something in front of it that's no command")?;
                let first = begins[of][0];
                let another = (of != own).then(|| others.number(of));
                let parent = r.parent.map(|parent| parents.number(parent));
                let how = if r.is_binder { BINDER } else { 0 }
                    | if parent.is_some() { PARENT } else { 0 }
                    | if another.is_some() { ANOTHER } else { 0 };
                put_number(&mut refs, idents.number(r.ident) as u64);
                put_number(&mut refs, how);
                let line = line - first;
                [another, parent]
                    .into_iter()
                    .flatten()
                    .for_each(|n| put_number(&mut refs, n as u64));
                put_number(&mut refs, folded(line as i64 - line_before));
                put_number(&mut refs, character as u64);
                put_number(&mut refs, (end_line - first - line) as u64);
                put_number(&mut refs, end_character as u64);
                line_before = line as i64;
                count[0] += 1;
            }
            for [id, base] in &found.aliases[piece.aliases.clone()] {
                put_number(&mut aliases, idents.number(*id) as u64);
                put_number(&mut aliases, idents.number(*base) as u64);
                count[1] += 1;
            }
        }
        let mut names = Vec::new();
        let mut numbers = Vec::new();
        put_number(&mut numbers, parents.all.len() as u64);
        for parent in parents.all {
            let (name, info) = found.parent(parent);
            let now = decl_info(env, name);
            let is_so = match (&now, info) {
                (Some(now), Some(was)) => same(now.as_obj(), was.as_obj()),
                (now, was) => now.is_none() && was.is_none(),
            };
            if !is_so {
                return Err("a declaration of it is elsewhere in the end".into());
            }
            names.push(name.clone());
        }
        put_number(&mut numbers, idents.all.len() as u64);
        for ident in idents.all {
            match &kept.named[ident] {
                Named::Constant { module, name } => {
                    let now = super::get_module_containing_decl_q(env, name);
                    if now.get() != Some(module) {
                        return Err(
                            "a constant that it refers to is another module's in the end".into(),
                        );
                    }
                    put_number(&mut numbers, 0);
                    names.push(name.clone());
                }
                Named::Variable(name) => match numbers_of(name, fresh) {
                    Some(own) => {
                        put_number(&mut numbers, own.len() as u64 + 1);
                        own.into_iter().for_each(|n| put_number(&mut numbers, n));
                    }
                    None => {
                        put_number(&mut numbers, 1);
                        names.push(name.clone());
                    }
                },
            }
        }
        for (count, its) in count.into_iter().zip([refs, aliases]) {
            put_number(&mut numbers, count);
            numbers.extend(its);
        }
        Ok(Refs {
            others: others.all,
            names: Shared::new(LArray::from_vec(names)),
            numbers,
        })
    }

    /// Of a command that refers to nothing.
    pub fn none() -> Refs {
        Refs {
            others: Vec::new(),
            names: Shared::new(LArray::new()),
            numbers: vec![0; 4],
        }
    }

    /// The names and the numbers, for a file.
    pub fn parts(&self) -> [Obj; 2] {
        let numbers = LByteArray::from_slice(&self.numbers);
        [self.names.get().clone().into_obj(), numbers.into_obj()]
    }

    /// What has these parts.
    pub fn of_parts(others: Vec<usize>, names: LArray<Name>, numbers: Vec<u8>) -> Refs {
        Refs {
            others,
            names: Shared::new(names),
            numbers,
        }
    }

    /// An info tree for the command in a text where it begins on the first of `lines`, and those of `others` on the rest of them; its fresh names go on from `fresh`, and it leaves
    /// `env`. Nobody but [`Walk`] can do anything with it.
    pub fn tree(
        &self,
        lines: Vec<usize>,
        fresh: &NameGenerator,
        env: &LeanEnvironment,
    ) -> InfoTree {
        let lines = lines
            .into_iter()
            .map(|line| Nat::from_u64(line as u64))
            .collect();
        let [names, numbers] = self.parts();
        let its: LArray<Obj> = LArray::from_vec(vec![
            names,
            numbers,
            LArray::<Nat>::from_vec(lines).into_obj(),
            fresh.clone().into_obj(),
            env.clone().into_obj(),
        ]);
        let value = Prod::<Name, Obj>::new(type_name(), its.into_obj()).into_obj();
        let info = Info::of_custom_info(CustomInfo::mk(Syntax::missing(), value));
        use slean_rt::containers::persistent_array::PersistentArrayExt as _;
        let nothing = lean_types::lean::data::persistent_array::PersistentArray::empty();
        InfoTree::node(info, nothing)
    }
}

/// The name of what's in a tree of [`Refs::tree`], which is no type's of Lean's.
fn type_name() -> Name {
    Name::str(Name::anonymous(), lean_obj::LString::new("slean.Refs"))
}

/// What [`Refs::tree`] has put into `t`, if it's one of its.
pub fn given_in(t: &InfoTree) -> Option<&LArray<Obj>> {
    let InfoTreeView::Node { i, .. } = t.view() else {
        return None;
    };
    let InfoView::OfCustomInfo { i } = i.view() else {
        return None;
    };
    let value = Prod::<Name, Obj>::cast_ref(i.value());
    (*value.fst() == type_name()).then(|| Value::cast_ref(value.snd()))
}

impl<'a> Walk<'a> {
    /// The references of a command that's given back ([`Refs::tree`]). `None`: that's none of its trees.
    pub(super) fn given(&mut self, its: &'a LArray<Obj>) -> Option<()> {
        let [names, numbers, lines, fresh, env] = its.as_slice() else {
            return None;
        };
        let names = LArray::<Name>::cast_ref(names).as_slice();
        let numbers = LByteArray::cast_ref(numbers).as_slice();
        let lines = LArray::<Nat>::cast_ref(lines);
        let lines: Vec<usize> = lines.iter().map(Nat::to_small).collect::<Option<_>>()?;
        let (fresh, env) = (
            NameGenerator::cast_ref(fresh),
            LeanEnvironment::cast_ref(env),
        );
        let mut names = names.iter();
        let mut at = 0;
        let mut next = || number(numbers, &mut at);
        let around = |parent| Around {
            env,
            cmd_env: Some(env),
            parent,
        };
        let mut parents = Vec::new();
        for _ in 0..next()? {
            parents.push(self.parent(&around(Some(names.next()?)))?);
        }
        let mut idents = Vec::new();
        for _ in 0..next()? {
            let ident = match next()? {
                0 => self.constant(&around(None), names.next()?),
                1 => self.variable(&around(None), names.next()?),
                count => {
                    let own = (1..count).map(|_| next()).collect::<Option<Vec<_>>>()?;
                    self.variable(&around(None), &named(&own, fresh))
                }
            };
            idents.push(ident?);
        }
        let mut line_before = 0;
        for _ in 0..next()? {
            let ident = *idents.get(next()? as usize)?;
            let how = next()?;
            let first = match how & ANOTHER {
                0 => *lines.first()?,
                _ => *lines.get(next()? as usize + 1)?,
            };
            let parent = match how & PARENT {
                0 => None,
                _ => Some(*parents.get(next()? as usize)?),
            };
            let line = line_before + unfolded(next()?);
            line_before = line;
            let line = first as u64 + line as u64;
            let (character, end_line, end_character) = (next()?, line + next()?, next()?);
            let place = [line, character, end_line, end_character].map(Nat::from_u64);
            self.found.refs.push(One {
                ident,
                is_binder: how & BINDER != 0,
                place,
                parent,
            });
        }
        for _ in 0..next()? {
            let [id, base] = [next()?, next()?].map(|n| idents.get(n as usize).copied());
            self.found.aliases.push([id?, base?]);
        }
        Some(())
    }
}

/// Of a variable that was named from `fresh` on, the numbers in its name, the first by how far behind that one it is.
fn numbers_of(name: &Name, fresh: &NameGenerator) -> Option<Vec<u64>> {
    let mut numbers = Vec::new();
    let mut at = name;
    while at != fresh.name_prefix() {
        let NameView::Num { pre, i } = at.view() else {
            return None;
        };
        numbers.push(i.to_u64()?);
        at = pre;
    }
    numbers.reverse();
    let first = numbers.first_mut()?;
    *first = first.checked_sub(fresh.idx().to_u64()?)?;
    Some(numbers)
}

/// The name that [`numbers_of`] told `own` of.
fn named(own: &[u64], fresh: &NameGenerator) -> Name {
    let mut first = Some(fresh.idx().clone());
    own.iter().fold(fresh.name_prefix().clone(), |name, n| {
        let n = Nat::from_u64(*n);
        Name::num(
            name,
            first
                .take()
                .map_or_else(|| n.clone(), |first| first.add(&n)),
        )
    })
}

/// Things that got numbers one after the other, each once.
#[derive(Default)]
struct Numbered {
    numbers: FxHashMap<usize, usize>,
    all: Vec<usize>,
}

impl Numbered {
    fn number(&mut self, of: usize) -> usize {
        let new = self.all.len();
        let its = *self.numbers.entry(of).or_insert(new);
        if its == new {
            self.all.push(of);
        }
        its
    }
}

/// Whether the linters of a command that is given back, which ran on `left` and have ended, left any info tree, in which something may be referred to.
pub fn has_any_tree(left: &InfoState) -> bool {
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let left = crate::elab::info_tree::basic::info_state_substitute_lazy(left.clone());
    let is_empty = |t: &InfoTree| match t.view() {
        InfoTreeView::Node { i, children } => {
            crate::elab::info_tree::basic::is_linter_info_group(i)
                && children.foldl(true, |_, _| false)
        }
        _ => false,
    };
    !left.get().trees().foldl(true, |all, t| all && is_empty(t))
}
