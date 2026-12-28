//! Rows of a pack's term tables put into a store when somebody asks for them, each with what it refers to: who needs a few terms of a large
//! pack doesn't wait for the others.
//!
//! What's asked for is what the row says, whoever asked for what before and in whichever order: `proofs/RowsAsked.lean`. A row that nobody
//! asks for isn't read, so nobody hears that it's damaged.

use crate::format::SectionKind;
use crate::raw::Error;
use crate::terms::{Known, TermTables};
use slean_base::hash::table::FxHashMap;
use slean_base::sync::OnceLock;
use slean_term::{Builder, ExprId, Local, NameId, TermsMut};
use std::cell::RefCell;
use std::sync::atomic::{AtomicU32, Ordering};

/// So many rows have their places in one page.
const PAGE: usize = 1 << 12;

type Page = OnceLock<Box<[AtomicU32]>>;

/// The ids that a store gave to a pack's rows by now, for all threads that fill it: how many rows each table has, and a place for each row, in
/// pages that are there once one of their rows was put into the store.
pub struct InStore([(usize, Vec<Page>); 8]);

/// Which of [`InStore`]'s tables has the rows of `table`.
fn number(table: SectionKind) -> Option<usize> {
    Some(match table {
        SectionKind::Str => 0,
        SectionKind::Nat => 1,
        SectionKind::Name => 2,
        SectionKind::Level => 3,
        SectionKind::Levels => 4,
        SectionKind::Syntax => 5,
        SectionKind::MData => 6,
        SectionKind::Expr => 7,
        _ => return None,
    })
}

impl InStore {
    /// None yet, of the rows of `tables`.
    pub fn of(tables: &TermTables<'_>) -> InStore {
        let [strs, lists, nats, mdatas, syntaxes] = tables.side_counts();
        let (names, levels, exprs) = (tables.n_names, tables.n_levels, tables.n_exprs);
        let rows = [strs, nats, names, levels, lists, syntaxes, mdatas, exprs];
        InStore(rows.map(|rows| {
            let rows = rows as usize;
            let pages = (0..rows.div_ceil(PAGE)).map(|_| Page::new());
            (rows, pages.collect())
        }))
    }

    /// The id of row `row`, if the store has it.
    fn get(&self, table: SectionKind, row: u32) -> Option<u32> {
        let (row, (_, pages)) = (row as usize, &self.0[number(table)?]);
        let page = pages.get(row / PAGE)?.get()?;
        // (whoever finds an id finds what's behind it, too: another thread may have put it there)
        let id = page.get(row % PAGE)?.load(Ordering::Acquire);
        id.checked_sub(1)
    }

    /// `row`: one that was read from `table`.
    fn set(&self, table: SectionKind, row: u32, id: u32) {
        let Some(number) = number(table) else {
            unreachable!("a table of terms");
        };
        let (row, (rows, pages)) = (row as usize, &self.0[number]);
        let page = row / PAGE;
        let its = PAGE.min(rows - page * PAGE);
        let page = pages[page].get_or_init(|| (0..its).map(|_| AtomicU32::new(0)).collect());
        // (0 is none; a store's ids end below 2^31)
        page[row % PAGE].store(id + 1, Ordering::Release);
    }
}

/// Where [`Asked`] finds and leaves the ids of rows.
pub trait Ids {
    /// The id of row `row`, if it was put into the store.
    fn get(&self, table: SectionKind, row: u32) -> Option<u32>;
    /// It's there by the id `id`.
    fn set(&mut self, table: SectionKind, row: u32, id: u32);
}

/// For a thread that fills the store, with others.
impl Ids for &InStore {
    fn get(&self, table: SectionKind, row: u32) -> Option<u32> {
        InStore::get(self, table, row)
    }
    fn set(&mut self, table: SectionKind, row: u32, id: u32) {
        InStore::set(self, table, row, id);
    }
}

/// For one question that's answered in an overlay on the store: what the store has is found there, and the rest is known until the question
/// is answered.
pub struct InOverlay<'a> {
    store: &'a InStore,
    own: FxHashMap<(SectionKind, u32), u32>,
}

impl Ids for InOverlay<'_> {
    fn get(&self, table: SectionKind, row: u32) -> Option<u32> {
        let there = self.store.get(table, row);
        there.or_else(|| self.own.get(&(table, row)).copied())
    }
    fn set(&mut self, table: SectionKind, row: u32, id: u32) {
        self.own.insert((table, row), id);
    }
}

/// The ids that a row refers to, and the rows among them that the store lacks.
struct Refers<'i, I> {
    ids: &'i I,
    lacks: RefCell<Vec<(SectionKind, u32)>>,
}

impl<I: Ids> Known for Refers<'_, I> {
    #[inline(always)]
    fn at(&self, table: SectionKind, row: u32) -> Result<u32, Error> {
        Ok(self.ids.get(table, row).unwrap_or_else(|| {
            self.lacks.borrow_mut().push((table, row));
            // (what's made with it is made again once nothing is lacking)
            0
        }))
    }
}

/// Puts rows of a pack into a store as they're asked for.
pub struct Asked<'a, 't, T, I> {
    pub rows: &'a TermTables<'t>,
    store: &'a mut T,
    ids: I,
    /// What's still to be put there: each row, and above it those that it lacks.
    open: Vec<(SectionKind, u32)>,
    lacks: Vec<(SectionKind, u32)>,
}

impl<'a, 't, 's> Asked<'a, 't, Builder<'s>, &'a InStore> {
    /// Into the store that `store` fills. `ids`: what it has of `rows`, and of no other pack's.
    pub fn into_store(
        rows: &'a TermTables<'t>,
        store: &'a mut Builder<'s>,
        ids: &'a InStore,
    ) -> Self {
        Asked::new(rows, store, ids)
    }
}

impl<'a, 't, 's> Asked<'a, 't, Local<'s>, InOverlay<'a>> {
    /// Into the overlay `store`. `ids`: what the store under it has of `rows`, which nobody fills any more.
    pub fn into_overlay(
        rows: &'a TermTables<'t>,
        store: &'a mut Local<'s>,
        ids: &'a InStore,
    ) -> Self {
        let own = FxHashMap::default();
        Asked::new(rows, store, InOverlay { store: ids, own })
    }
}

impl<'a, 't, T: TermsMut, I: Ids> Asked<'a, 't, T, I> {
    fn new(rows: &'a TermTables<'t>, store: &'a mut T, ids: I) -> Asked<'a, 't, T, I> {
        Asked {
            rows,
            store,
            ids,
            open: Vec::new(),
            lacks: Vec::new(),
        }
    }

    /// The store's id of the name at row `n`.
    pub fn name(&mut self, n: NameId) -> Result<NameId, Error> {
        self.id(SectionKind::Name, n.0).map(NameId)
    }

    /// The store's id of the expression at row `e`.
    pub fn expr(&mut self, e: ExprId) -> Result<ExprId, Error> {
        self.id(SectionKind::Expr, e.0).map(ExprId)
    }

    fn id(&mut self, table: SectionKind, row: u32) -> Result<u32, Error> {
        // (an error may have left some)
        self.open.clear();
        self.open.push((table, row));
        // A row refers to earlier ones of its own table and to tables before it (checked as it's read): so this ends, however deep a term is.
        while let Some(&(t, r)) = self.open.last() {
            if self.ids.get(t, r).is_none() {
                if let Some(id) = self.put(t, r)? {
                    self.ids.set(t, r, id);
                } else {
                    self.open.append(&mut self.lacks);
                    continue;
                }
            }
            self.open.pop();
        }
        let id = self.ids.get(table, row);
        Ok(id.unwrap_or_else(|| unreachable!("it was put there")))
    }

    /// Puts a row into the store that has all that it refers to: its id there. Else what it lacks is in `lacks`.
    fn put(&mut self, table: SectionKind, row: u32) -> Result<Option<u32>, Error> {
        let (rows, store) = (self.rows, &mut *self.store);
        let to = Refers {
            ids: &self.ids,
            lacks: RefCell::new(std::mem::take(&mut self.lacks)),
        };
        /// Puts what `$row` gives there, if nothing was lacking for it.
        macro_rules! put {
            ($row:expr, $intern:ident) => {{
                let made = $row?;
                let whole = to.lacks.borrow().is_empty();
                whole.then(|| store.$intern(made).0)
            }};
        }
        let id = match table {
            SectionKind::Str => Some(store.intern_str(rows.str(row)?).0),
            SectionKind::Nat => put!(rows.nat(row), intern_big_nat),
            SectionKind::Name => put!(rows.name_in(row, &to), intern_name),
            SectionKind::Level => put!(rows.level_in(row, &to), intern_level),
            SectionKind::Levels => {
                let made = rows.levels_in(row, &to)?;
                let whole = to.lacks.borrow().is_empty();
                whole.then(|| store.intern_levels(&made).0)
            }
            SectionKind::Syntax => put!(rows.syntax_in(row, &to), intern_syntax),
            SectionKind::MData => put!(rows.mdata_in(row, &to), intern_mdata),
            SectionKind::Expr => put!(rows.expr_in(row, &to), intern_expr),
            _ => unreachable!("a table of terms"),
        };
        self.lacks = to.lacks.into_inner();
        Ok(id)
    }
}
