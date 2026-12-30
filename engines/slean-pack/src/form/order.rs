//! Which number each row gets in a file, and in which group it lies (spec 017 DEC-15): what's asked for together lies together.
//!
//! The groups are gone through in their order ([`Group`]), and each has its roots: what a reader begins with there. A root's rows are numbered behind each
//! other, a row's parts before the row, whatever has a number already left out. So a row is in the first group that comes to it, and its parts have smaller
//! numbers than the row. A row that no root comes to has no number: nobody can ask for it.

use super::layout::{Group, TABLES, Table};
use super::source::Rows;
use crate::adapter::PartInfo;
use crate::format::{ConstRow, NONE, Ref, const_kind};
use crate::raw::Error;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::name;
use slean_base::names::NameLit;
use slean_term::{DataValue, ExprView, LevelView, NameNumber, NameView, NatValue, SyntaxNode};

/// A row: its table and its number there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct At(pub Table, pub u32);

/// The number of a row that has none.
pub const UNASKED: u32 = u32::MAX;

impl<R: Rows> Asks for R {}

/// What a walk asks of a file's rows, besides.
trait Asks: Rows + Sized {
    /// `to` is told what the row `at` refers to, one after the other.
    fn refers(&self, at: At, refs: &mut Vec<Ref>, mut to: impl FnMut(At)) -> Result<(), Error> {
        let At(table, row) = at;
        match table {
            Table::Name => match self.name(row)? {
                NameView::Anonymous => {}
                NameView::Str(p, s) => {
                    to(At(Table::Name, p.0));
                    to(At(Table::Str, s.0));
                }
                NameView::Num(p, k) => {
                    to(At(Table::Name, p.0));
                    if let NameNumber::Big(digits) = k {
                        to(At(Table::Str, digits.0));
                    }
                }
            },
            Table::Level => match self.level(row)? {
                LevelView::Zero => {}
                LevelView::Succ(a) => to(At(Table::Level, a.0)),
                LevelView::Max(a, b) | LevelView::IMax(a, b) => {
                    to(At(Table::Level, a.0));
                    to(At(Table::Level, b.0));
                }
                LevelView::Param(n) | LevelView::MVar(n) => to(At(Table::Name, n.0)),
            },
            Table::Levels => {
                for l in self.levels(row)? {
                    to(At(Table::Level, l));
                }
            }
            Table::Expr => {
                let e = |x: slean_term::ExprId| At(Table::Expr, x.0);
                match self.expr(row)? {
                    ExprView::BVar(_) | ExprView::Nat(NatValue::Small(_)) => {}
                    ExprView::FVar(f) => to(At(Table::Name, f.0)),
                    ExprView::MVar(x) => to(At(Table::Name, x.0)),
                    ExprView::Sort(l) => to(At(Table::Level, l.0)),
                    ExprView::Const(c, ls) => {
                        to(At(Table::Name, c.0));
                        to(At(Table::Levels, ls.0));
                    }
                    ExprView::App(f, a) => {
                        to(e(f));
                        to(e(a));
                    }
                    ExprView::Lam(x, t, b, _) | ExprView::Pi(x, t, b, _) => {
                        to(At(Table::Name, x.0));
                        to(e(t));
                        to(e(b));
                    }
                    ExprView::Let(x, t, v, b, _) => {
                        to(At(Table::Name, x.0));
                        to(e(t));
                        to(e(v));
                        to(e(b));
                    }
                    ExprView::Nat(NatValue::Big(n)) => to(At(Table::Nat, n.0)),
                    ExprView::Str(s) => to(At(Table::Str, s.0)),
                    ExprView::MData(d, x) => {
                        to(At(Table::MData, d.0));
                        to(e(x));
                    }
                    ExprView::Proj(st, _, x) => {
                        to(At(Table::Name, st.0));
                        to(e(x));
                    }
                }
            }
            Table::MData => {
                for (k, v) in &self.mdata(row)?.0 {
                    to(At(Table::Name, k.0));
                    match v {
                        DataValue::String(s) => to(At(Table::Str, s.0)),
                        DataValue::Name(n) => to(At(Table::Name, n.0)),
                        DataValue::Nat(NatValue::Big(n))
                        | DataValue::Int {
                            mag: NatValue::Big(n),
                            ..
                        } => to(At(Table::Nat, n.0)),
                        DataValue::Syntax(s) => to(At(Table::Syntax, s.0)),
                        _ => {}
                    }
                }
            }
            Table::Syntax => syntax_refers(&self.syntax(row)?, &mut to),
            Table::Value => {
                refs.clear();
                self.value(row, refs)?;
                for r in refs {
                    match *r {
                        Ref::Scalar(_) => {}
                        Ref::Value(v) | Ref::Nat(v) => to(At(Table::Value, v)),
                        Ref::Name(n) => to(At(Table::Name, n)),
                        Ref::Level(l) => to(At(Table::Level, l)),
                        Ref::Expr(e) => to(At(Table::Expr, e)),
                        Ref::Str(s) => to(At(Table::Str, s)),
                    }
                }
            }
            Table::List => {
                for n in self.list(row)? {
                    to(At(Table::Name, n));
                }
            }
            Table::Str | Table::Nat => {}
            Table::Const
            | Table::Part
            | Table::ConstIndex
            | Table::CodeIndex
            | Table::Ilean
            | Table::IleanStr
            | Table::C
            | Table::Proof => {
                unreachable!("a table whose rows nobody refers to")
            }
        }
        Ok(())
    }

    /// What the value `v` refers to.
    fn fields(&self, v: u32) -> Result<Vec<Ref>, Error> {
        let mut refs = Vec::new();
        self.value(v, &mut refs)?;
        Ok(refs)
    }

    /// `to` is told the names in the value `v` and in the values that it refers to, but for those of the values that were `seen`.
    fn names_in(
        &self,
        v: u32,
        seen: &mut FxHashSet<u32>,
        to: &mut dyn FnMut(u32),
    ) -> Result<(), Error> {
        let (mut todo, mut refs) = (vec![v], Vec::new());
        while let Some(v) = todo.pop() {
            if !seen.insert(v) {
                continue;
            }
            let from = todo.len();
            refs.clear();
            self.value(v, &mut refs)?;
            for r in &refs {
                match *r {
                    Ref::Name(n) => to(n),
                    Ref::Value(v) => todo.push(v),
                    _ => {}
                }
            }
            todo[from..].reverse();
        }
        Ok(())
    }

    /// The pairs of the array `entries`: an extension's name, the array of its entries, and the pair's own row.
    fn entries(&self, entries: u32) -> Result<Vec<(u32, u32, u32)>, Error> {
        let (mut all, mut pair) = (Vec::new(), Vec::new());
        for row in self.fields(entries)? {
            let Ref::Value(row) = row else { continue };
            pair.clear();
            self.value(row, &mut pair)?;
            if let [Ref::Name(ext), Ref::Value(of)] = pair[..] {
                all.push((ext, of, row));
            }
        }
        Ok(all)
    }

    /// The heads of the modules' official files.
    fn heads(&self) -> Result<Vec<PartInfo>, Error> {
        (0..self.count(Table::Part)).map(|p| self.part(p)).collect()
    }
}

fn syntax_refers(s: &SyntaxNode, to: &mut impl FnMut(At)) {
    use slean_term::{Preresolved, SourceInfo};
    let info = |i: &SourceInfo, to: &mut dyn FnMut(At)| {
        if let SourceInfo::Original {
            leading, trailing, ..
        } = i
        {
            to(At(Table::Str, leading.str.0));
            to(At(Table::Str, trailing.str.0));
        }
    };
    match s {
        SyntaxNode::Missing => {}
        SyntaxNode::Node {
            info: i,
            kind,
            args,
        } => {
            info(i, to);
            to(At(Table::Name, kind.0));
            for a in args {
                to(At(Table::Syntax, a.0));
            }
        }
        SyntaxNode::Atom { info: i, val } => {
            info(i, to);
            to(At(Table::Str, val.0));
        }
        SyntaxNode::Ident {
            info: i,
            raw_val,
            val,
            preresolved,
        } => {
            info(i, to);
            to(At(Table::Str, raw_val.str.0));
            to(At(Table::Name, val.0));
            for p in preresolved {
                match p {
                    Preresolved::Namespace(n) => to(At(Table::Name, n.0)),
                    Preresolved::Decl(n, fields) => {
                        to(At(Table::Name, n.0));
                        for f in fields {
                            to(At(Table::Str, f.0));
                        }
                    }
                }
            }
        }
    }
}

/// The numbers that the rows get.
pub struct Order {
    /// Of each table the new number of each row; [`UNASKED`] where it has none.
    pub new: [Vec<u32>; TABLES],
    /// Of each table the old numbers in the new order.
    pub old: [Vec<u32>; TABLES],
    /// Of each group, in the order in which they lie in the file, how many rows of each table are numbered at its end.
    pub ends: Vec<(u8, [u32; TABLES])>,
    /// (room for the walk)
    stack: Vec<u64>,
    refs: Vec<Ref>,
}

/// The bit of an entry of the stack that says that its parts have been put there.
const OPEN: u64 = 1 << 40;

impl Order {
    fn number(&mut self, rows: &impl Rows, root: At) -> Result<(), Error> {
        let word = |At(t, r): At| (t as u64) << 32 | u64::from(r);
        if self.new[root.0 as usize][root.1 as usize] != UNASKED {
            return Ok(());
        }
        self.stack.push(word(root));
        while let Some(&top) = self.stack.last() {
            let (table, row) = ((top >> 32) as u8 as usize, top as u32);
            if self.new[table][row as usize] != UNASKED {
                self.stack.pop();
                continue;
            }
            if top & OPEN != 0 {
                self.new[table][row as usize] = self.old[table].len() as u32;
                self.old[table].push(row);
                self.stack.pop();
                continue;
            }
            let at = self.stack.len();
            self.stack[at - 1] |= OPEN;
            let (new, stack) = (&self.new, &mut self.stack);
            rows.refers(At(TABLE[table], row), &mut self.refs, |part| {
                if new[part.0 as usize][part.1 as usize] == UNASKED {
                    stack.push(word(part));
                }
            })?;
            // (the first one is done first)
            self.stack[at..].reverse();
        }
        Ok(())
    }
}

/// The tables that a row can refer to, by their numbers.
const TABLE: [Table; 10] = [
    Table::Name,
    Table::Str,
    Table::Level,
    Table::Levels,
    Table::Expr,
    Table::Nat,
    Table::MData,
    Table::Syntax,
    Table::Value,
    Table::List,
];

/// Extensions of Lean's own whose entries an import leaves to whoever asks for them (spec 017 FR59), the server and the compiler among others. They're nine tenths of those that wait; with all of
/// these here a library's file would be larger, and no import faster. slean-lean's test `what_lies_apart_in_a_library_s_file_waits_at_an_import` holds them against the extensions' functions,
/// by which an import goes. (It's no harm if one isn't here: then a reader unpacks a few pieces more.)
pub const LEFT_TO_WHO_ASKS: &[NameLit] = &[
    name!("Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt"),
    name!("Lean.Compiler.LCNF.baseExt"),
    name!("Lean.Compiler.LCNF.impureSigExt"),
    name!("Lean.Compiler.LCNF.monoExt"),
    name!("Lean.Compiler.LCNF.monoTypeExt"),
    name!("Lean.Elab.PartialFixpoint.eqnInfoExt"),
    name!("Lean.Elab.Structural.eqnInfoExt"),
    name!("Lean.Elab.WF.eqnInfoExt"),
    name!("Lean.IR.declMapExt"),
    name!("Lean.declRangeExt"),
    name!("Lean.docStringExt"),
    name!("Lean.versoDocStringExt"),
    name!("_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt"),
    name!("_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt"),
    name!("_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt"),
    name!("_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt"),
    name!("_private.Lean.DocString.Extension.0.Lean.inheritDocStringExt"),
    name!("_private.Lean.DocString.Extension.0.Lean.moduleDocExt"),
    name!("_private.Lean.DocString.Extension.0.Lean.versoModuleDocExt"),
    name!("_private.Lean.ExtraModUses.0.Lean.extraModUses"),
    name!("_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt"),
    name!("_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt"),
];

/// The names of these extensions, by their rows.
fn asked_by_name(rows: &impl Rows, heads: &[PartInfo]) -> Result<FxHashSet<u32>, Error> {
    let mut exts = FxHashSet::default();
    for p in heads {
        exts.extend(rows.entries(p.entries)?.into_iter().map(|(ext, ..)| ext));
    }
    let mut these = FxHashSet::default();
    // order: each is asked by itself, and goes into a set
    for ext in exts {
        if rows.name_parts(ext, |parts| {
            LEFT_TO_WHO_ASKS.iter().any(|n| n.is(parts.iter().copied()))
        })? {
            these.insert(ext);
        }
    }
    Ok(these)
}

/// How many modules have a term that names each constant, by its row; and the row of each name's constant, that of the highest level.
fn uses(rows: &impl Rows) -> Result<(Vec<u32>, FxHashMap<u32, u32>), Error> {
    let mut of_name: FxHashMap<u32, u32> = FxHashMap::default();
    for m in 0..rows.modules() {
        for (from, to) in rows.module(m)?.consts {
            for c in from..to {
                // (a module's levels come in order: the last one is its private one)
                of_name.insert(rows.constant(c)?.name, c);
            }
        }
    }
    let named = slean_base::desks::each(rows.modules() as usize, |m| {
        let module = rows.module(m as u32)?;
        let mut seen: FxHashSet<u32> = FxHashSet::default();
        let mut names: FxHashSet<u32> = FxHashSet::default();
        let (mut todo, mut refs) = (Vec::new(), Vec::new());
        for (from, to) in module.consts {
            for c in from..to {
                let ConstRow { ty, value, .. } = rows.constant(c)?;
                todo.extend([ty, value].into_iter().filter(|e| *e != NONE));
                while let Some(e) = todo.pop() {
                    if !seen.insert(e) {
                        continue;
                    }
                    rows.refers(
                        At(Table::Expr, e),
                        &mut refs,
                        |At(table, row)| match table {
                            Table::Expr => todo.push(row),
                            Table::Name => {
                                names.insert(row);
                            }
                            _ => {}
                        },
                    )?;
                }
            }
        }
        // (a binder's name can be a constant's, too: it counts as one of its uses then, which does no harm)
        let theirs = |n: &u32| {
            let c = *of_name.get(n)?;
            let of = rows.constant(c).ok()?.module;
            (of != m as u32).then_some(c)
        };
        Ok(names.iter().filter_map(theirs).collect::<Vec<u32>>())
    });
    let mut uses = vec![0; rows.count(Table::Const) as usize];
    for named in named {
        for c in named? {
            uses[c as usize] += 1;
        }
    }
    Ok((uses, of_name))
}

impl Order {
    /// None yet, but for what a store has under the number 0: the anonymous name, the empty string, the level 0, the empty list of levels.
    fn new(rows: &impl Rows) -> Result<Order, Error> {
        let n = |t: usize| TABLE.get(t).map_or(0, |t| rows.count(*t));
        let mut order = Order {
            new: std::array::from_fn(|t| vec![UNASKED; n(t) as usize]),
            old: std::array::from_fn(|t| Vec::with_capacity(n(t) as usize)),
            ends: Vec::new(),
            stack: Vec::new(),
            refs: Vec::new(),
        };
        for table in [Table::Name, Table::Str, Table::Level, Table::Levels] {
            if rows.count(table) > 0 {
                order.number(rows, At(table, 0))?;
            }
        }
        Ok(order)
    }

    /// All rows that are numbered by now, and aren't in a group yet, are in the group `group`.
    fn end(&mut self, group: u8) {
        let ends = std::array::from_fn(|t| self.old[t].len() as u32);
        self.ends.push((group, ends));
    }

    /// Numbers the constant `c`, all but its value.
    fn statement(&mut self, rows: &impl Rows, c: &ConstRow) -> Result<(), Error> {
        self.number(rows, At(Table::Name, c.name))?;
        self.number(rows, At(Table::List, c.level_params))?;
        self.number(rows, At(Table::Expr, c.ty))?;
        match c.extra {
            NONE => Ok(()),
            extra => self.number(rows, At(Table::Value, extra)),
        }
    }
}

/// The numbers for a library's file: what more modules use comes first.
pub(super) fn of_library(rows: &impl Rows) -> Result<Order, Error> {
    let heads = rows.heads()?;
    let mut order = Order::new(rows)?;
    let mut consts: Vec<u32> = (0..rows.count(Table::Const)).collect();
    let (uses, of_name) = uses(rows)?;
    // order: the most used first, then as they are
    consts.sort_by_key(|c| (std::cmp::Reverse(uses[*c as usize]), *c));
    // Where each name's constant is among these.
    let place: FxHashMap<u32, u32> = {
        let at: FxHashMap<u32, u32> = consts.iter().copied().zip(0..).collect();
        let its = of_name.iter().map(|(name, c)| (*name, at[c]));
        its.collect()
    };
    let is_by_name = asked_by_name(rows, &heads)?;
    // The extensions' names come first.
    for p in &heads {
        for (ext, ..) in rows.entries(p.entries)? {
            order.number(rows, At(Table::Name, ext))?;
        }
    }
    let first = by_imports(rows, &heads, &is_by_name)?;
    for (group, level) in [(Group::Import, 0), (Group::ImportAll, 2)] {
        for p in heads.iter().filter(|p| p.level == level) {
            order.number(rows, At(Table::Value, p.imports))?;
            for (ext, _, pair) in rows.entries(p.entries)? {
                if !is_by_name.contains(&ext) {
                    order.number(rows, At(Table::Value, pair))?;
                }
            }
        }
        if level == 2 {
            for function in &first.run {
                order.number(rows, At(Table::Value, *function))?;
            }
        }
        order.end(group as u8);
    }
    // (an import asks for the constants of the functions that it comes to)
    for function in first.run.iter().chain(&first.named) {
        if let Some(&Ref::Name(name)) = rows.fields(*function)?.first()
            && let Some(c) = of_name.get(&name)
        {
            order.statement(rows, &rows.constant(*c)?)?;
        }
    }
    for c in &consts {
        order.statement(rows, &rows.constant(*c)?)?;
    }
    order.end(Group::Statement as u8);
    for c in &consts {
        let c = rows.constant(*c)?;
        if c.value != NONE && c.kind != const_kind::THM {
            order.number(rows, At(Table::Expr, c.value))?;
        }
    }
    order.end(Group::Definition as u8);
    // What's asked for by name lies by the constants that it's of; but the functions that an import runs come first.
    // (their bodies are somewhere else than what's read of them)
    for function in &first.named {
        if let Some(&Ref::Value(body)) = rows.fields(*function)?.get(3) {
            order.number(rows, At(Table::Value, body))?;
        }
    }
    for function in first.named {
        order.number(rows, At(Table::Value, function))?;
    }
    for code in [false, true] {
        let mut entries: Vec<(u32, u32)> = Vec::new();
        for p in heads.iter().filter(|p| (p.level > 2) == code) {
            for (ext, of, _) in rows.entries(p.entries)? {
                if !is_by_name.contains(&ext) {
                    continue;
                }
                for e in rows.fields(of)? {
                    if let Ref::Value(e) = e {
                        let at = first_name(rows, e)?.and_then(|n| place.get(&n));
                        entries.push((at.copied().unwrap_or(u32::MAX), e));
                    }
                }
            }
        }
        entries.sort_unstable();
        entries.dedup();
        for (_, e) in entries {
            order.number(rows, At(Table::Value, e))?;
        }
        for p in heads.iter().filter(|p| (p.level > 2) == code) {
            order.number(rows, At(Table::Value, p.imports))?;
            order.number(rows, At(Table::List, p.extra))?;
            if code {
                order.number(rows, At(Table::Value, p.entries))?;
            }
        }
        order.end(if code {
            Group::Code as u8
        } else {
            Group::ByName as u8
        });
    }
    for c in &consts {
        let c = rows.constant(*c)?;
        if c.value != NONE {
            order.number(rows, At(Table::Expr, c.value))?;
        }
    }
    order.end(Group::Proof as u8);
    // The modules' arrays of entries, which name all of these, and what only a module's row names.
    for p in &heads {
        order.number(rows, At(Table::Value, p.entries))?;
    }
    for m in 0..rows.modules() {
        let m = rows.module(m)?;
        order.number(rows, At(Table::Name, m.name))?;
        order.number(rows, At(Table::Name, m.package))?;
        order.number(rows, At(Table::Value, m.imports))?;
        order.number(rows, At(Table::List, m.extra_const_names))?;
        // (its official files' ones, which have numbers: another array would be in the file, and its reader finds that nobody has it)
        for entries in m.entries.into_iter().chain(m.ir).filter(|v| *v != NONE) {
            order.number(rows, At(Table::Value, entries))?;
        }
    }
    order.end(Group::Rest as u8);
    Ok(order)
}

/// The functions that an import comes to, by what it wants of them.
#[derive(Default)]
struct ByImports {
    /// Those that it runs: what's named by the entries that it goes through and has no parameters, as a parser; the ones that initialize something; and what these
    /// name in turn of the same module and has none, as their closed terms.
    pub run: Vec<u32>,
    /// Those that it only makes a closure of, as a macro or an elaborator, or its version for boxed arguments. It reads all of them but their bodies.
    pub named: Vec<u32>,
}

/// The functions that an import comes to, module by module. (Only a guess: a function that isn't here is found all the same, with a piece more.)
fn by_imports(
    rows: &impl Rows,
    heads: &[PartInfo],
    is_by_name: &FxHashSet<u32>,
) -> Result<ByImports, Error> {
    let mut of_module = vec![Vec::new(); rows.modules() as usize];
    for p in heads {
        let its = of_module.get_mut(p.module as usize);
        its.ok_or_else(|| Error::Directory("a part of no module".into()))?
            .push(p);
    }
    let initializes = |ext: u32| match rows.name(ext)? {
        NameView::Str(_, s) => Ok::<_, Error>(rows.str(s.0)? == "regularInitAttr"),
        _ => Ok(false),
    };
    let its = slean_base::desks::each(of_module.len(), |m| {
        // Each function: its row, whether it has parameters, and that of its version for boxed arguments.
        let mut functions: FxHashMap<u32, (u32, bool)> = FxHashMap::default();
        let mut boxed: FxHashMap<u32, u32> = FxHashMap::default();
        for p in of_module[m].iter().filter(|p| p.entries != NONE) {
            let Some(its) = rows.array_of_functions(p.entries)? else {
                continue;
            };
            for f in rows.fields(its)? {
                let Ref::Value(f) = f else { continue };
                let [Ref::Name(name), Ref::Value(xs), ..] = rows.fields(f)?[..] else {
                    continue;
                };
                functions.insert(name, (f, !rows.fields(xs)?.is_empty()));
                if let NameView::Str(p, s) = rows.name(name)?
                    && rows.str(s.0)? == "_boxed"
                {
                    boxed.insert(p.0, f);
                }
            }
        }
        let mut all = ByImports::default();
        if functions.is_empty() {
            return Ok(all);
        }
        let (mut found, mut seen) = (FxHashSet::default(), FxHashSet::default());
        let mut entries = Vec::new();
        for p in &of_module[m] {
            let its = rows.entries(p.entries)?.into_iter();
            entries.extend(its.filter(|(ext, ..)| !is_by_name.contains(ext)));
        }
        // (what initializes something is run, whoever else names it)
        for is_init in [true, false] {
            for (ext, its, _) in &entries {
                if initializes(*ext)? != is_init {
                    continue;
                }
                rows.names_in(*its, &mut seen, &mut |n| {
                    let its = functions.get(&n).map(|(f, has)| (*f, *has && !is_init));
                    for (f, is_named) in its.into_iter().chain(boxed.get(&n).map(|f| (*f, true))) {
                        if found.insert(f) {
                            if is_named {
                                &mut all.named
                            } else {
                                &mut all.run
                            }
                            .push(f);
                        }
                    }
                })?;
            }
        }
        // (the list grows as it's gone through)
        let mut at = 0;
        while let Some(&f) = all.run.get(at) {
            rows.names_in(f, &mut seen, &mut |n| {
                let its = functions.get(&n).copied();
                for (f, is_named) in its.into_iter().chain(boxed.get(&n).map(|f| (*f, true))) {
                    if found.insert(f) {
                        if is_named {
                            &mut all.named
                        } else {
                            &mut all.run
                        }
                        .push(f);
                    }
                }
            })?;
            at += 1;
        }
        Ok(all)
    });
    let mut all = ByImports::default();
    for its in its {
        let its = its?;
        all.run.extend(its.run);
        all.named.extend(its.named);
    }
    Ok(all)
}

/// The first name in the value `v`: its own, or that of its first part that's a value, three deep.
fn first_name(rows: &impl Rows, mut v: u32) -> Result<Option<u32>, Error> {
    for _ in 0..3 {
        let mut next = None;
        for r in rows.fields(v)? {
            match r {
                Ref::Name(n) => return Ok(Some(n)),
                Ref::Value(v) if next.is_none() => next = Some(v),
                _ => {}
            }
        }
        let Some(n) = next else { break };
        v = n;
    }
    Ok(None)
}
