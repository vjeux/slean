//! What a text's info trees refer to, as an `.ilean` and the language server have it: `findModuleRefs` (Lean/Server/References.lean) and what
//! `toLspModuleRefs` makes of that. Nobody asks for the one without the other.
//!
//! Lean makes a `Reference` of each name in the trees, with its syntax and what stands around it, and tells identifiers apart by their texts: it makes
//! two texts for each, and hashes and compares them in five maps, one after another. Here an identifier has a number (`classes.rs`), which a name gets
//! once, and a reference is that number, a place and the number of the declaration that it's in. They're sorted once, by what they refer to and by
//! place, and of several at one place the first stays. `proofs/ReferencesOnce.lean` proves that this gives what Lean's maps do.

use super::classes::Classes;
use super::kept::given_in;
use super::moved::{Below, Numbers, numbers_of};
use super::{Decls, LspModuleRefs, decl_info, get_module_containing_decl_q};
use crate::data::data::lsp_utf16::Positions;
use crate::elab::info_tree::basic::{is_linter_info_group, merge_into_outer_q};
use crate::server::server::watchdog::cmp_str;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::Option as LOption;
use lean_types::Prod;
use lean_types::init::prelude::{Name, PosRaw, SourceInfoView, Syntax};
use lean_types::lean::data::lsp::basic_aux::{Position, Range};
use lean_types::lean::data::lsp::internal::{
    DeclInfo, Location as RefLocation, LocationApi as _, RefIdent, RefIdentApi as _,
    RefInfo as LspRefInfo, RefInfoApi as _,
};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::types::{
    FVarAliasInfoApi as _, Info, InfoTree, InfoTreeView, InfoView, PartialContextInfo,
    PartialContextInfoView,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::expr::ExprView;
use lean_types::lean_std::data::tree_map::basic::TreeMap;
use lean_types::prelude::*;
use slean_base::hash::table::FxHashMap;
use slean_init::core_data::init::data::to_string::name::name_to_string;
use slean_init::core_data::init::prelude::{syntax_head_info, syntax_tail_pos};
use slean_rt::containers::persistent_array::PersistentArrayExt;
use slean_rt::containers::tree_map::TreeMapExt;
use std::ops::Range as Span;

/// A `Lsp.Range`: the lines and columns of its two ends. They're in the order in which Lean compares ranges (`instOrdRange`).
pub(super) type Place = [Nat; 4];

fn place_of(r: &Range) -> Place {
    let [start, end] = [r.start(), r.end()];
    [start.line(), start.character(), end.line(), end.character()].map(Nat::clone)
}

fn range_of([line, character, end_line, end_character]: Place) -> Range {
    let end = Position::mk(end_line, end_character);
    Range::mk(Position::mk(line, character), end)
}

/// A reference: to which identifier, whether it's what defines that, where it stands, and in which of the declarations.
pub(super) struct One {
    pub ident: usize,
    pub is_binder: bool,
    pub place: Place,
    pub parent: Option<usize>,
}

/// A declaration with references in it: its name and that one's text, that text's number, and where it is, if the environment behind its command says so.
struct Parent {
    decl: Name,
    name: LString,
    text: usize,
    info: Option<DeclInfo>,
}

/// What stands around a node of an info tree, as far as a reference needs it (`ContextInfo`).
#[derive(Clone, Copy)]
pub(super) struct Around<'t> {
    pub env: &'t LeanEnvironment,
    pub cmd_env: Option<&'t LeanEnvironment>,
    pub parent: Option<&'t Name>,
}

/// What a run that keeps its commands knows of the references beside ([`super::kept`]).
#[derive(Default)]
pub(super) struct Kept {
    /// The identifiers, by their numbers.
    pub named: Vec<Named>,
    /// What came of each tree, by its address.
    pub pieces: FxHashMap<usize, Piece>,
}

pub(super) enum Named {
    Constant { module: Name, name: Name },
    Variable(Name),
}

/// What was found in one tree.
pub(super) struct Piece {
    pub refs: Span<usize>,
    pub aliases: Span<usize>,
    /// Whether some of it is in what the command's linters left.
    pub of_linters: bool,
    /// Whether Lean's walk panics about it.
    pub is_unexpected: bool,
}

/// The references that were found so far, in the order in which Lean's walks find them.
#[derive(Default)]
pub struct Found {
    classes: Classes,
    pub(super) refs: Vec<One>,
    /// The variables that the trees say are one, two by two (`FVarAliasInfo`).
    pub(super) aliases: Vec<[usize; 2]>,
    parents: Vec<Parent>,
    texts: FxHashMap<Box<[u8]>, usize>,
    /// What Lean's walk panics about: a part of a context that has none around it, or a node without a context.
    unexpected: Vec<Option<PartialContextInfo>>,
    /// Something of the commands below an edit isn't known: a place in the edited commands or a variable of theirs.
    is_unknown: bool,
    /// Whether what the commands' linters left has references.
    of_linters: bool,
    /// Where the run keeps its commands.
    pub(super) kept: Option<Kept>,
}

/// A walk through the info trees of one text, in the order in which `findReferences` has them.
pub struct Walk<'a> {
    pub(super) found: Found,
    positions: Positions<'a>,
    /// Where these are commands below an edit: what became of them, and the text now.
    below: Option<(&'a Below, &'a FileMap)>,
    /// The numbers that the variables of the tree's command have now, where it was given back below an edit that moved them.
    moved: Option<Numbers>,
    /// The numbers that names have got, by what else an identifier goes by: which module a constant is of, the environment's imports say.
    constants: FxHashMap<([usize; 2], Name), Option<usize>>,
    variables: FxHashMap<(usize, Name), Option<usize>>,
    /// By the environment behind the command and the declaration's name, both alive as long as the trees.
    parents: FxHashMap<(usize, usize), usize>,
}

impl<'a> Walk<'a> {
    /// Through the trees of `text`, behind what was `found` in others'. `below`: they're of commands below an edit, and this is the text that they're
    /// in now.
    pub fn new(
        found: Found,
        text: &'a FileMap,
        below: Option<(&'a Below, &'a FileMap)>,
    ) -> Walk<'a> {
        Walk {
            found,
            positions: Positions::of(text),
            below,
            moved: None,
            constants: FxHashMap::default(),
            variables: FxHashMap::default(),
            parents: FxHashMap::default(),
        }
    }

    /// Whoever asks for the references wants to know what each command's are, too ([`super::kept`]).
    pub fn keeps(&mut self) {
        self.found.kept = Some(Kept::default());
    }

    /// The next tree. (Each is there until the walk is over: names and environments are known again by where they lie.)
    pub fn tree(&mut self, t: &'a InfoTree) {
        let from = [
            self.found.refs.len(),
            self.found.aliases.len(),
            self.found.unexpected.len(),
        ];
        self.found.of_linters = false;
        self.its(t);
        let found = &mut self.found;
        if let Some(kept) = &mut found.kept {
            let piece = Piece {
                refs: from[0]..found.refs.len(),
                aliases: from[1]..found.aliases.len(),
                of_linters: found.of_linters,
                is_unexpected: from[2] != found.unexpected.len(),
            };
            kept.pieces.insert(t.as_obj().addr(), piece);
        }
    }

    fn its(&mut self, t: &'a InfoTree) {
        if let Some(given) = given_in(t) {
            self.moved = None;
            self.variables.clear();
            if self.given(given).is_none() {
                self.found.is_unknown = true;
            }
            return;
        }
        let moved = numbers_of(t);
        if moved != self.moved {
            // (what has one name in two commands may be two variables)
            self.variables.clear();
            self.moved = moved;
        }
        self.visit(None, t);
    }

    pub fn is_over(self) -> Found {
        self.found
    }

    pub fn so_far(&self) -> &Found {
        &self.found
    }
}

impl Walk<'_> {
    /// `InfoTree.visitM'`: each node with what's around it, after its children.
    fn visit(&mut self, around: Option<Around<'_>>, t: &InfoTree) {
        match t.view() {
            InfoTreeView::Context { i, t } => {
                let around = self.within(i, around);
                self.visit(around, t);
            }
            InfoTreeView::Node { i, children } => {
                if around.is_none() {
                    return self.found.unexpected.push(None);
                }
                // (`updateContext?` changes nothing of what a reference needs)
                let before = self.found.refs.len();
                children.foldl((), |(), child| self.visit(around, child));
                if self.found.refs.len() != before && is_linter_info_group(i) {
                    self.found.of_linters = true;
                }
                self.node(&around.expect("looked at above"), i);
            }
            InfoTreeView::Hole { .. } => {}
            _ => unreachable!(),
        }
    }

    /// `PartialContextInfo.mergeIntoOuter?`
    fn within<'t>(
        &mut self,
        inner: &'t PartialContextInfo,
        outer: Option<Around<'t>>,
    ) -> Option<Around<'t>> {
        match (inner.view(), outer) {
            (PartialContextInfoView::CommandCtx { info }, outer) => Some(Around {
                env: info.env(),
                cmd_env: outer
                    .and_then(|o| o.cmd_env)
                    .or_else(|| info.cmd_env_q().get()),
                parent: outer.and_then(|o| o.parent),
            }),
            (_, None) => {
                self.found.unexpected.push(Some(inner.clone()));
                None
            }
            (PartialContextInfoView::ParentDeclCtx { parent_decl }, Some(outer)) => Some(Around {
                parent: Some(parent_decl),
                ..outer
            }),
            (_, outer) => outer,
        }
    }

    /// The reference that a node is, if it is one: `identOf`, a range that's canonical, and syntax that stands in the text itself.
    fn node(&mut self, around: &Around<'_>, i: &Info) {
        let (stx, name, is_constant, is_binder) = match i.view() {
            InfoView::OfTermInfo { i } => {
                let stx = i.to_elab_info().stx();
                match i.expr().view() {
                    ExprView::Const { decl_name, .. } => (stx, decl_name, true, i.is_binder()),
                    ExprView::Fvar { fvar_id } => (stx, fvar_id.name(), false, i.is_binder()),
                    _ => return,
                }
            }
            InfoView::OfFieldInfo { i } => (i.stx(), i.proj_name(), true, false),
            InfoView::OfOptionInfo { i } => (i.stx(), i.decl_name(), true, false),
            InfoView::OfDocElabInfo { i } => (i.to_elab_info().stx(), i.name(), true, false),
            InfoView::OfFVarAliasInfo { i } => {
                let [id, base] = [i.id(), i.base_id()].map(|id| self.variable(around, id.name()));
                match (id, base) {
                    (Some(id), Some(base)) => self.found.aliases.push([id, base]),
                    _ => self.found.is_unknown = true,
                }
                return;
            }
            _ => return,
        };
        let Some([start, end]) = where_it_stands(stx) else {
            return;
        };
        let ident = match is_constant {
            true => self.constant(around, name),
            false => self.variable(around, name),
        };
        let Some(ident) = ident else {
            // (a constant whose module has no name is no reference)
            self.found.is_unknown |= !is_constant;
            return;
        };
        let mut place = self.positions.both([start, end]);
        if let Some((below, text)) = self.below {
            match below.place(&range_of(place), [start, end], text) {
                Some(now) => place = place_of(&now),
                None => return self.found.is_unknown = true,
            }
        }
        let parent = self.parent(around);
        self.found.refs.push(One {
            ident,
            is_binder,
            place,
            parent,
        });
    }

    /// The number of a constant, `RefIdent.const`. `None`: its module has no name.
    pub(super) fn constant(&mut self, around: &Around<'_>, name: &Name) -> Option<usize> {
        let env = around.env;
        let make = || {
            let module = get_module_containing_decl_q(env, name).get()?.clone();
            let texts = [&module, name].map(|n| name_to_string(n.clone(), true));
            let [text_of_module, text] = texts;
            let ident = RefIdent::r#const(text_of_module, text);
            let name = name.clone();
            Some((self.found).number(&ident, || Named::Constant { module, name }))
        };
        let key = (crate::env::environment::modules_id(env), name.clone());
        *self.constants.entry(key).or_insert_with(make)
    }

    /// The number of a variable, `RefIdent.fvar`. `None`: it's one of the commands that an edit replaced.
    pub(super) fn variable(&mut self, around: &Around<'_>, name: &Name) -> Option<usize> {
        let main = crate::env::environment::header_ref(around.env).main_module();
        let make = || {
            let [module, id] = [main, name].map(|n| name_to_string(n.clone(), true));
            let id = match &self.moved {
                Some(moved) => moved.now(&id)?,
                None => id,
            };
            let ident = RefIdent::fvar(module, id);
            let ident = match self.below {
                Some((below, _)) => below.ident(&ident)?,
                None => ident,
            };
            let named = || Named::Variable(name.clone());
            Some(self.found.number(&ident, named))
        };
        let key = (main.as_obj().addr(), name.clone());
        *self.variables.entry(key).or_insert_with(make)
    }

    /// The number of the declaration that's around.
    pub(super) fn parent(&mut self, around: &Around<'_>) -> Option<usize> {
        let name = around.parent?;
        let behind = around.cmd_env.map_or(0, |env| env.as_obj().addr());
        let new = self.found.parents.len();
        let number = *(self.parents.entry((behind, name.as_obj().addr()))).or_insert(new);
        if number == new {
            let info = (around.cmd_env).and_then(|env| decl_info(env, name));
            let info = match self.below {
                Some((below, _)) => info.and_then(|was| below.decl_info(&was, name)),
                None => info,
            };
            let (decl, name) = (name.clone(), name_to_string(name.clone(), true));
            let more = self.found.texts.len();
            let text = *(self.found.texts.entry(name.as_bytes().into())).or_insert(more);
            self.found.parents.push(Parent {
                decl,
                name,
                text,
                info,
            });
        }
        Some(number)
    }
}

/// Where syntax of the text itself starts and ends (`Info.range?` and `Syntax.getHeadInfo`, which has to be `original`).
fn where_it_stands(stx: &Syntax) -> Option<[&PosRaw; 2]> {
    let SourceInfoView::Original { pos, .. } = syntax_head_info(stx)?.view() else {
        return None;
    };
    Some([pos, syntax_tail_pos(stx, true)?])
}

impl Found {
    /// The number of `ident`, which is `named` this.
    fn number(&mut self, ident: &RefIdent, named: impl FnOnce() -> Named) -> usize {
        let number = self.classes.number(ident);
        if let Some(kept) = &mut self.kept
            && kept.named.len() == number
        {
            kept.named.push(named());
        }
        number
    }

    /// The declaration with this number, and where it is.
    pub(super) fn parent(&self, number: usize) -> (&Name, Option<&DeclInfo>) {
        let its = &self.parents[number];
        (&its.decl, its.info.as_ref())
    }

    /// `combineIdents`, `dedupReferences`, `ModuleRefs.addRef` for each, and `toLspModuleRefs`; without `local_vars` the constants alone. `None`:
    /// something of the commands below an edit isn't known.
    pub fn into_lsp(self, local_vars: bool) -> Option<Prod<LspModuleRefs, Decls>> {
        let Found {
            mut classes,
            refs,
            aliases,
            parents,
            texts,
            unexpected,
            is_unknown,
            of_linters: _,
            kept: _,
        } = self;
        // (Lean goes through the trees twice, the second time for the aliases)
        for part in unexpected.iter().chain(&unexpected) {
            match part.clone() {
                None => super::no_context(),
                Some(part) => drop(merge_into_outer_q(part, LOption::none())),
            }
        }
        if is_unknown {
            return None;
        }
        // What defines something at a place is the last that does.
        let binders = refs.iter().filter(|r| r.is_binder);
        let binders: FxHashMap<&Place, usize> = binders.map(|r| (&r.place, r.ident)).collect();
        for r in &refs {
            if let Some(id) = binders.get(&r.place) {
                classes.join(*id, r.ident);
            }
        }
        aliases
            .iter()
            .for_each(|[id, base]| classes.join(*id, *base));
        let mut order: Vec<(usize, &Place, usize)> = Vec::new();
        let (becomes, idents) = classes.in_leans_order(local_vars);
        for (i, r) in refs.iter().enumerate() {
            if let Some(ident) = becomes[r.ident] {
                order.push((ident, &r.place, i));
            }
        }
        order.sort_unstable();
        order.dedup_by_key(|(ident, place, _)| (*ident, *place));
        let nobody = LString::new("");
        // By a declaration's text: which of `parents` has said last where that is.
        let mut said: Vec<Option<usize>> = vec![None; texts.len()];
        let (mut out, mut decls): (LspModuleRefs, Decls) = (TreeMap::empty(), TreeMap::empty());
        for one in order.chunk_by(|a, b| a.0 == b.0) {
            let its = || one.iter().map(|(_, _, i)| &refs[*i]);
            let mut location = |r: &One| {
                let parent = r.parent.map(|number| (number, &parents[number]));
                if let Some((number, p)) = parent
                    && let Some(info) = &p.info
                    && said[p.text].replace(number) != Some(number)
                {
                    let all = std::mem::replace(&mut decls, TreeMap::empty());
                    decls = all.insert(cmp_str, p.name.clone(), info.clone());
                }
                let [line, character, end_line, end_character] = r.place.clone();
                let parent = parent.map_or(&nobody, |(_, p)| &p.name).clone();
                RefLocation::mk(line, character, end_line, end_character, parent)
            };
            let definition = its().find(|r| r.is_binder).map(&mut location);
            let usages = its().filter(|r| !r.is_binder).map(location).collect();
            let info = LspRefInfo::mk(LOption::from_option(definition), LArray::from_vec(usages));
            out = out.insert(super::cmp_ref_ident, idents[one[0].0].clone(), info);
        }
        Some(Prod::new(out, decls))
    }
}

/// `findModuleRefs text trees localVars`, and `toLspModuleRefs` of that.
pub fn module_refs(
    text: &FileMap,
    trees: &LArray<InfoTree>,
    local_vars: bool,
) -> Prod<LspModuleRefs, Decls> {
    let mut walk = Walk::new(Found::default(), text, None);
    trees.iter().for_each(|tree| walk.tree(tree));
    let refs = walk.is_over().into_lsp(local_vars);
    refs.expect("nothing is below an edit")
}
