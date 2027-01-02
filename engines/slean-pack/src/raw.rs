//! A pack: a file of Lean's modules, open ([`crate::form`]). Opening it checks its head and its front, and that it has one thing for each module; nothing else is
//! read. Every table view checks each row's number, reference and range where it's read (spec 017 DEC-9's three rules): a number at or past its table's length,
//! a reference within a table to a row that isn't earlier, or a range past its end is an [`Error`], never a read out of bounds.

use crate::form::layout;
use crate::form::read::{Bytes, Form, Own, References};
use crate::format::*;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_olean::file::Opened;
use slean_olean::image::{TAG_TASK, TAG_THUNK};
use slean_olean::layout::is_an_element;
use std::fmt;
use std::sync::Arc;

/// The bytes of a pack that's in memory, where it was just made.
pub type Backing = Arc<dyn AsRef<[u8]> + Send + Sync>;

/// Why a pack, or a row of it, cannot be read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    /// The file is shorter than its head or its front says.
    Truncated(&'static str),
    /// Not a pack, or a revision this reader does not know.
    Header(String),
    /// spec 017 FR73: a pack a slean with another number made.
    Made,
    /// spec 017 FR74: a pack whose contents are others than its content id names.
    Altered,
    /// spec 035 FR22: the pack of an install that doesn't say of each of its modules which package it's of.
    NoPackage,
    /// Something of the front that can't be: an array out of its place, a piece that's too long.
    Directory(String),
    /// A table this read needs is missing.
    Missing(SectionKind),
    /// A row index at or past its table's length.
    Row {
        table: SectionKind,
        id: u64,
        len: u64,
    },
    /// A reference that breaks a rule: within a table to a row that is not earlier, or an
    /// unknown space.
    Ref {
        table: SectionKind,
        id: u64,
        word: u64,
    },
    /// A row's ranges run past their section or backwards.
    Range { table: SectionKind, id: u64 },
    /// A row that is no object Lean can hold: a constructor of a tag past Lean's last, of 256
    /// fields or more, or of a scalar area of 4096 bytes or more; or a cell or a promise, which is
    /// no data, or a thunk or a task without its value.
    Shape { table: SectionKind, id: u64 },
    /// spec 017 FR71: a table to be written needs a number the pack's own cannot hold (they stay
    /// below `most`).
    Full { table: SectionKind, most: u32 },
    /// spec 017 FR71: a table larger than its numbers can say, or whose last offset is not its
    /// data's end: one written before FR71 with its numbers cut to 32 bits, or a damaged one.
    Cut { table: SectionKind },
    /// spec 014 FR90: what the file says by names isn't what its tables say.
    TwoThings(String),
    /// A piece of the file isn't what the front says that it is, or no such piece: the one of `table` that begins with the row `id` (spec 017 DEC-15).
    Piece { table: SectionKind, id: u64 },
}

impl Error {
    /// Of a file that doesn't begin as a pack ([`is_pack`]).
    pub(crate) fn no_pack() -> Error {
        Error::Header("not a slean pack".into())
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Truncated(what) => write!(f, "pack truncated: {what}"),
            Error::Header(m) => write!(f, "pack header: {m}"),
            // (stock Lean's words for an `.olean` another version wrote)
            Error::Made => write!(f, "incompatible header"),
            Error::Altered => {
                write!(f, "its contents are not those that its content id names")
            }
            Error::NoPackage => write!(f, "pack doesn't say which package its modules are of"),
            Error::Directory(m) => write!(f, "pack directory: {m}"),
            Error::Missing(k) => write!(f, "pack has no {k:?} section"),
            Error::Row { table, id, len } => {
                write!(f, "pack {table:?} row {id} is past the table's {len} rows")
            }
            Error::Ref { table, id, word } => {
                write!(
                    f,
                    "pack {table:?} row {id} holds an invalid reference {word:#x}"
                )
            }
            Error::Range { table, id } => {
                write!(f, "pack {table:?} row {id} runs past its section")
            }
            Error::Shape { table, id } => {
                write!(f, "pack {table:?} row {id} is no object Lean can hold")
            }
            Error::TwoThings(what) => write!(f, "the file says two things: {what}"),
            Error::Full { table, most } => {
                write!(
                    f,
                    "too big for a pack: the numbers of its {table:?} table stay below {most}"
                )
            }
            Error::Cut { table } => {
                write!(
                    f,
                    "pack {table:?} table: its sizes are not its data's (past 32 bits, or damaged)"
                )
            }
            Error::Piece { table, id } => {
                write!(f, "pack {table:?} table: its rows from {id} on are damaged")
            }
        }
    }
}

impl std::error::Error for Error {}

/// How a pack began before there was one form (spec 017 DEC-9), and where it said its profile: a slean from then has left it, and nobody reads it.
const BEFORE: [u8; 8] = *b"SLEANPK\x01";
const PROFILE_BEFORE: usize = 12;

/// Whether `b` begins as a pack does: one of this form ([`crate::form`]), or one from before that.
pub fn is_pack(b: &[u8]) -> bool {
    has_pieces(b) || b.get(..8) == Some(&BEFORE[..])
}

/// Whether `b` begins as a file of the one form does.
pub(crate) fn has_pieces(b: &[u8]) -> bool {
    b.get(..8) == Some(&layout::MAGIC[..])
}

/// The profile of the pack that begins with `head`.
fn profile(head: &[u8]) -> Option<u8> {
    let at = if has_pieces(head) {
        layout::KIND_AT
    } else {
        PROFILE_BEFORE
    };
    head.get(at).copied().filter(|_| is_pack(head))
}

/// Where the number of the slean is that made the pack that begins with `head` (spec 017 FR73, 16 bytes).
pub const MADE_AT: usize = layout::WRITER_AT;

/// spec 017 FR73: whether the pack that begins with `head` is a file this slean reads: a slean with its number made it.
pub fn is_ours(head: &[u8]) -> bool {
    has_pieces(head) && head.get(MADE_AT..MADE_AT + 16) == Some(&slean_base::made::number()[..])
}

/// Puts this slean's number in the place of its maker's in `bytes`, if that's a pack: that number says nothing of what it holds.
pub fn make_ours(bytes: &mut [u8]) {
    if has_pieces(bytes)
        && let Some(number) = bytes.get_mut(MADE_AT..MADE_AT + 16)
    {
        number.copy_from_slice(slean_base::made::number());
        crate::form::write::identify(bytes);
    }
}

/// Whether the pack that begins with `head` is a package's, by its profile.
pub fn is_package(head: &[u8]) -> bool {
    profile(head) == Some(Profile::Package as u8)
}

/// Whether the pack that begins with `head` holds a module's code alone, by its profile ([`Profile::Code`]).
pub fn is_code(head: &[u8]) -> bool {
    profile(head) == Some(Profile::Code as u8)
}

/// Which pack one is, in what a process keeps of packs (spec 017 FR74): the file it was read from, or the
/// bytes in memory. Two files are two packs, whatever they say of themselves: a content id is a number in
/// the header, which opening a pack doesn't compare with the contents. (It is part of the key too, for a file
/// written over in place.) Links to one file are one pack, and a pack that Lake writes its records into stays the
/// one it is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    id: [u8; 32],
    of: Of,
}

/// See [`Key`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Of {
    File(slean_base::file::Place),
    Memory(u64),
}

impl Of {
    /// Bytes in memory, which nobody else has.
    fn memory() -> Of {
        static MADE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        Of::Memory(MADE.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
    }
}

impl Key {
    /// The pack of content id `id` in the file `file`.
    pub fn of_file(id: [u8; 32], file: slean_base::file::Place) -> Key {
        let of = Of::File(file);
        Key { id, of }
    }

    /// The content id it says it has.
    pub fn content_id(&self) -> [u8; 32] {
        self.id
    }
}

/// An open pack: its head and its front, checked.
#[derive(Clone)]
pub struct Pack {
    of: Of,
    pub profile: u8,
    pub content_id: [u8; 32],
    below: slean_base::sync::OnceLock<Result<Arc<Below>, Error>>,
    /// [`Pack::is_still_at`].
    known: Option<slean_olean::file::Known>,
    /// Its tables.
    form: Arc<Form>,
}

/// See [`Pack::below`], by the package.
type Below = FxHashMap<String, FxHashSet<String>>;

impl Pack {
    /// The package that the module `row` is of, by Lake's name of it; the empty one where the pack doesn't say. (The pack of
    /// an install holds the modules of several packages, and lies in the directory of each: spec 035 FR22.)
    pub fn package_of(&self, row: u32) -> Result<&str, Error> {
        use slean_term::NameView;
        let table = SectionKind::Module;
        let tt = crate::terms::TermTables::of(self)?;
        let word = self.modules()?.get(row)?.package;
        match tt.name(word)? {
            NameView::Anonymous => Ok(""),
            NameView::Str(p, s) if p == slean_term::NameId::ANONYMOUS => tt.str(s.0),
            _ => Err(Error::Ref {
                table,
                id: row.into(),
                word: word.into(),
            }),
        }
    }

    /// The names that modules of the package `package` ([`Pack::package_of`]) are below: `Init` of `Init.Data.List`, and
    /// nothing of `Init` itself. As files, these would be the directories. `None` when it has no module of that package.
    pub fn below(&self, package: &str) -> Result<Option<&FxHashSet<String>>, Error> {
        let below = self.below.get_or_init(|| self.each_below().map(Arc::new));
        let below = below.as_ref().map_err(Error::clone)?;
        Ok(below.get(package))
    }

    fn each_below(&self) -> Result<Below, Error> {
        use slean_term::NameView;
        let (tt, modules) = (crate::terms::TermTables::of(self)?, self.modules()?);
        let mut all = Below::default();
        for row in 0..modules.len() {
            let package = self.package_of(row)?;
            if !all.contains_key(package) {
                all.insert(package.to_owned(), FxHashSet::default());
            }
            let below = all.get_mut(package).expect("it's there");
            let mut name = modules.get(row)?.name;
            let mut parts = 0;
            // (by the string's row, made a string once for each package)
            let root = loop {
                match tt.name(name)? {
                    NameView::Str(p, s) if matches!(tt.name(p.0)?, NameView::Anonymous) => {
                        break Some(s.0);
                    }
                    NameView::Str(p, _) | NameView::Num(p, _) => name = p.0,
                    NameView::Anonymous => break None,
                }
                parts += 1;
            };
            if let Some(root) = root.filter(|_| parts > 0) {
                let root = tt.str(root)?;
                if !below.contains(root) {
                    below.insert(root.to_owned());
                }
            }
        }
        Ok(all)
    }

    /// The pack whose file's bytes are `bytes`, in memory: its front checked, and nothing else read.
    ///
    /// A pack that is in a file is opened by [`crate::install::open`] alone, which knows it again. This is for one that was just made.
    pub fn open(bytes: Backing) -> Result<Pack, Error> {
        Pack::of_form(Form::open(Bytes::Memory(bytes))?, Of::memory())
    }

    /// [`Pack::open`] of a pack that was just made, and is in no file yet.
    pub fn of_bytes(bytes: Vec<u8>) -> Result<Pack, Error> {
        Pack::open(Arc::new(bytes))
    }

    /// The pack in the file `file` at `path`, which is `place`: its front checked, and nothing else read.
    pub(crate) fn of_the_file(
        path: &std::path::Path,
        file: &Arc<Opened>,
        place: slean_base::file::Place,
    ) -> Result<Pack, Error> {
        let mut head = [0; layout::KIND_AT + 1];
        let its = file.read_whole_at(&mut head, 0).ok().map(|()| &head[..]);
        // (a module's code can be in a file of its own, too)
        let of_a_module = [Profile::Module as u8, Profile::Code as u8];
        let bytes = match its
            .and_then(profile)
            .is_some_and(|its| of_a_module.contains(&its))
        {
            true => Bytes::Own(Own::new(path, file.clone())),
            false => Bytes::of_file(path, file.clone()),
        };
        let pack = Pack::of_form(Form::open(bytes)?, Of::File(place))?;
        Ok(Pack {
            known: Some(file.known()),
            ..pack
        })
    }

    /// The pack that `form` is, unless it has two things for one module.
    fn of_form(form: Form, of: Of) -> Result<Pack, Error> {
        let pack = Pack {
            of,
            profile: form.profile(),
            content_id: form.identity(),
            below: Default::default(),
            known: None,
            form: Arc::new(form),
        };
        pack.modules_are_one_each()?;
        Ok(pack)
    }

    /// Of a module's own file, which is closed with that: reads all that an import and the terms need ([`Form::hold`]).
    pub fn hold(&self) -> std::io::Result<()> {
        self.form.hold()
    }

    /// The same pack, with none of its pieces read: what's read of this one goes with this one. A module's own is held ([`Pack::hold`]).
    pub fn again(&self) -> std::io::Result<Pack> {
        self.hold()?;
        Ok(Pack {
            form: Arc::new(self.form.again()),
            ..self.clone()
        })
    }

    /// Whether it was opened as the file `file`.
    pub(crate) fn is_at(&self, file: slean_base::file::Place) -> bool {
        self.of == Of::File(file)
    }

    /// Which pack this is, for what a process keeps of it.
    pub fn key(&self) -> Key {
        Key {
            id: self.content_id,
            of: self.of,
        }
    }

    /// Whether the pack's contents are those that it says it has: every piece is read (on several threads).
    pub fn is_what_it_says(&self) -> bool {
        self.form.is_whole()
    }

    /// spec 014 FR90: an error unless its index of functions has each once.
    pub fn has_each_function_once(&self) -> Result<(), Error> {
        crate::form::agree::has_each_function_once(self)
    }

    /// spec 014 FR90: an error unless what it says by names of the module `module`, which an import goes by, is what its tables say, `parts` being that one's.
    pub fn agrees_by_names(
        &self,
        module: u32,
        parts: &[&crate::adapter::PartInfo],
    ) -> Result<(), Error> {
        crate::form::agree::agrees(self, module, parts)
    }

    /// What it is.
    pub fn is(&self) -> crate::held::Is {
        match self.profile == Profile::Package as u8 {
            true => crate::held::Is::Package,
            false => crate::held::Is::Pack,
        }
    }

    /// Whether the file at `path` is the one that this pack was read from, the same version, by one look at it. A no says nothing:
    /// [`crate::install::open`] has to be asked.
    pub fn is_still_at(&self, path: &std::path::Path) -> bool {
        self.known.as_ref().is_some_and(|known| known.is_at(path))
    }

    /// spec 017 FR74: refuses a pack that holds two things for one module: a module's own pack of another number of
    /// modules than one, a package's in which two modules have one name, a module whose parts are not those that a
    /// module has, in their order. One of a module's code ([`Profile::Code`]) holds the `.ir.sig` part, or both IR parts, and no
    /// constant.
    fn modules_are_one_each(&self) -> Result<(), Error> {
        let bad = |m: String| Err(Error::Header(m));
        if self.profile == Profile::Code as u8 {
            let (first, last) = (Level::Ir as u8, Level::Ir as u8 + 1);
            let heads = self.form.part_heads();
            let heads = heads.map(|part| part.map(|(module, level, _)| (module, level)));
            let code = match &heads.collect::<Result<Vec<_>, _>>()?[..] {
                [(0, sig)] => *sig == first,
                [(0, sig), (0, ir)] => (*sig, *ir) == (first, last),
                _ => false,
            };
            if !code || self.modules()?.len() != 1 || !self.consts()?.is_empty() {
                return bad("a pack of a module's code, of something else".into());
            }
            return Ok(());
        }
        let modules = self.modules()?.len();
        let own = self.profile == Profile::Module as u8;
        if own && modules != 1 {
            return bad(format!("a module's own pack, of {modules} modules"));
        }
        if !own && let Some(row) = crate::index::of_one_name(self)? {
            return bad(format!("module row {row}: another module has its name"));
        }
        // (its parts are looked at where somebody wants them: a module's row alone says what a module has)
        Ok(())
    }

    /// Whether each module's parts are those that a module has, in their order.
    pub(crate) fn parts_are_a_module_s(&self) -> Result<(), Error> {
        let bad = |m: String| Err(Error::Header(m));
        let modules = self.modules()?.len();
        if self.profile == Profile::Code as u8 {
            // (looked at when it was opened: [`Pack::modules_are_one_each`])
            return Ok(());
        }
        // (the module, level and module system of the part before)
        let mut before: Option<(u32, u8, bool)> = None;
        let whole =
            |(_, level, in_system): (u32, u8, bool)| level != 1 && (level != 0 || !in_system);
        for part in self.form.part_heads() {
            let part = part?;
            let (module, level, in_system) = part;
            let next = match before {
                Some((m, l, s)) if m == module => match (l, level) {
                    (0, 1) | (1, 2) => s && in_system,
                    (0, 3) => !s,
                    (2, 3) | (3, 4) => true,
                    _ => false,
                },
                // (the first part of a module, the one before it whole)
                _ => level == 0 && before.is_none_or(|b| b.0 < module && whole(b)),
            };
            if !next || module >= modules {
                return bad(format!(
                    "module row {module}: a part of level {level} out of place"
                ));
            }
            before = Some(part);
        }
        match before.filter(|&b| !whole(b)) {
            Some((m, ..)) => bad(format!("module row {m}: a part is missing")),
            None => Ok(()),
        }
    }

    /// Its tables.
    pub(crate) fn form(&self) -> &Form {
        &self.form
    }

    /// The value table.
    pub fn values(&self) -> Result<Values<'_>, Error> {
        let form = self.form();
        let len = form.rows(SectionKind::Value);
        Ok(Values { form, len })
    }

    /// The constant table.
    pub fn consts(&self) -> Result<Consts<'_>, Error> {
        let form = self.form();
        let len = form.rows(SectionKind::Const);
        Ok(Consts { form, len })
    }

    /// The module table.
    pub fn modules(&self) -> Result<Modules<'_>, Error> {
        let form = self.form();
        let len = form.rows(SectionKind::Module);
        Ok(Modules { form, len })
    }

    /// The id list table.
    pub fn lists(&self) -> Result<Lists<'_>, Error> {
        let form = self.form();
        let len = form.rows(SectionKind::List);
        Ok(Lists { form, len })
    }
}

/// The value table.
#[derive(Clone, Copy)]
pub struct Values<'a> {
    form: &'a Form,
    len: u32,
}

/// One value row, its ranges checked.
#[derive(Clone, Copy)]
pub struct ValueView<'a> {
    pub id: u32,
    pub kind: u8,
    pub tag: u8,
    refs: References<'a>,
    pub scalars: &'a [u8],
}

impl<'a> Values<'a> {
    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Whether each is an object that only says what it is from the start: a constructor's, an array or a number. (A scalar array may be given to the system, which reads
    /// it without the process's leave, and a thunk or a task is one of the runtime's.)
    pub fn are_plain(&self) -> bool {
        let is_plain =
            |kind| matches!(kind, value_kind::CTOR | value_kind::ARRAY | value_kind::NAT);
        self.form.value_kinds().all(is_plain)
    }

    /// How many bytes the objects of the values before value `id` take, one behind the other; of the one after the last, all of them. (Only the value's own piece is
    /// read for it.)
    #[inline]
    pub fn begins(&self, id: u32) -> Result<usize, Error> {
        Ok(8 * self.form.value_begins(id)?)
    }

    /// Which value's object has the byte `off` of these, and where that one begins. `None`: all of them end before it.
    pub fn at(&self, off: usize) -> Result<Option<(u32, usize)>, Error> {
        let its = self.form.value_at(off / 8)?;
        Ok(its.map(|(id, words)| (id, 8 * words)))
    }

    /// Row `id`.
    #[inline]
    pub fn get(&self, id: u32) -> Result<ValueView<'a>, Error> {
        let table = SectionKind::Value;
        if id >= self.len {
            return Err(Error::Row {
                table,
                id: id as u64,
                len: self.len as u64,
            });
        }
        let shape = || Error::Shape {
            table,
            id: id as u64,
        };
        let ([kind, tag], refs, scalars) = self.form.value(id)?;
        let n = refs.len();
        // Lean's constructor objects: a tag up to `LeanMaxCtorTag`, fewer than 256 fields, a
        // scalar area of fewer than 4096 bytes.
        if kind == value_kind::CTOR
            && (tag > value_kind::MAX_CTOR_TAG || n >= 256 || scalars.len() >= 4096)
        {
            return Err(shape());
        }
        // Lean's scalar arrays: some elements of so many bytes each.
        if kind == value_kind::SARRAY
            && !(is_an_element(tag) && scalars.len().is_multiple_of(tag.into()))
        {
            return Err(shape());
        }
        // A number refers to nothing.
        if kind == value_kind::NAT && n > 0 {
            return Err(shape());
        }
        // A thunk or a finished task, which is its value. No other object is data.
        if kind == value_kind::THUNK && !(matches!(tag, TAG_THUNK | TAG_TASK) && n == 1) {
            return Err(shape());
        }
        Ok(ValueView {
            id,
            kind,
            tag,
            refs,
            scalars,
        })
    }
}

impl<'a> ValueView<'a> {
    /// The number of references.
    pub fn len(&self) -> usize {
        self.refs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Reference `i`, checked: a value reference is to an earlier row. Indices into other tables are checked by the table that reads them.
    pub fn field(&self, i: usize) -> Result<Ref, Error> {
        let (table, id) = (SectionKind::Value, u64::from(self.id));
        self.earlier(self.refs.get(i).ok_or(Error::Range { table, id })?)
    }

    /// `r`, one of its references: another value is an earlier row.
    fn earlier(&self, r: Ref) -> Result<Ref, Error> {
        match r {
            Ref::Value(c) | Ref::Nat(c) if c >= self.id => Err(Error::Ref {
                table: SectionKind::Value,
                id: self.id as u64,
                word: c as u64,
            }),
            r => Ok(r),
        }
    }

    /// Every reference, checked.
    pub fn fields(&self) -> impl Iterator<Item = Result<Ref, Error>> + '_ {
        self.fields_from(0)
    }

    /// How many bytes its object takes, as Lean makes it.
    pub fn object_length(&self) -> usize {
        8 * layout::value::object_words(self.kind, self.len(), self.scalars.len())
    }

    /// Whether one of its references can be to a string.
    pub fn may_have_strings(&self) -> bool {
        self.refs.may_be(layout::value::STR)
    }

    /// The references from number `from` on, which is no more than there are, checked.
    #[inline(always)]
    pub fn fields_from(&self, from: usize) -> impl Iterator<Item = Result<Ref, Error>> + '_ {
        let mut one_by_one = self.refs.one_by_one_from(from);
        (from..self.len()).map(move |_| {
            let (table, id) = (SectionKind::Value, u64::from(self.id));
            self.earlier(
                one_by_one
                    .next()
                    .flatten()
                    .ok_or(Error::Range { table, id })?,
            )
        })
    }
}

/// The constant table.
#[derive(Clone, Copy)]
pub struct Consts<'a> {
    form: &'a Form,
    len: u32,
}

impl Consts<'_> {
    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Row `id`. Its indices into other tables are checked by the tables that read them.
    pub fn get(&self, id: u32) -> Result<ConstRow, Error> {
        if id >= self.len {
            return Err(Error::Row {
                table: SectionKind::Const,
                id: id as u64,
                len: self.len as u64,
            });
        }
        self.form.constant(id)
    }

    /// The row of the name of the constant `id`: no more of it is looked at.
    #[inline]
    pub fn name_row(&self, id: u32) -> Result<u32, Error> {
        self.form.name_of_constant(id)
    }
}

/// The module table.
#[derive(Clone, Copy)]
pub struct Modules<'a> {
    form: &'a Form,
    len: u32,
}

impl Modules<'_> {
    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Row `id`.
    pub fn get(&self, id: u32) -> Result<ModuleRow, Error> {
        if id >= self.len {
            return Err(Error::Row {
                table: SectionKind::Module,
                id: id as u64,
                len: self.len as u64,
            });
        }
        self.form.module(id)
    }
}

/// The id list table.
#[derive(Clone, Copy)]
pub struct Lists<'a> {
    form: &'a Form,
    len: u32,
}

impl<'a> Lists<'a> {
    pub fn len(&self) -> u32 {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// List `id`'s ids.
    pub fn get(&self, id: u32) -> Result<impl Iterator<Item = u32> + 'a, Error> {
        let table = SectionKind::List;
        if id >= self.len {
            return Err(Error::Row {
                table,
                id: id as u64,
                len: self.len as u64,
            });
        }
        let b = self.form.list(id)?;
        Ok(b.chunks_exact(4)
            .map(|c| u32::from_le_bytes(c.try_into().expect("4 bytes"))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::form::changed::{Apart, ByHand, OneValue, called};
    use crate::form::layout::{Array, Table, class, far, name, put_number, value};
    use slean_term::{Builder, NameId, TermsMut as _};

    /// A library of no module with these values, whose names are the anonymous one and as many more as `names` says.
    fn library(values: Vec<OneValue>, names: usize) -> Vec<u8> {
        let its = ByHand {
            values,
            lists: vec![vec![]],
            ..Default::default()
        };
        its.file(|b| named(b, names)).unwrap().0
    }

    fn named(b: &mut Builder<'_>, names: usize) {
        (1..names).for_each(|i| _ = b.mk_name_num(NameId::ANONYMOUS, i as u64));
    }

    /// spec 017 FR74: a pack is the file it was read from, whatever paths lead to it and whatever Lake writes into
    /// it since; another file is another pack, though it says it has the same contents, or has them. In memory,
    /// each pack opened is one.
    #[test]
    fn a_pack_is_known_by_its_file() {
        let dir = std::env::temp_dir().join(format!("slean-pack-key-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let (a, link, copy) = (dir.join("a"), dir.join("link"), dir.join("copy"));
        let module = crate::adapter::empty_module(&slean_base::name!("M").into(), Vec::new());
        std::fs::write(&a, &module).unwrap();
        std::fs::write(&copy, &module).unwrap();
        std::fs::hard_link(&a, &link).unwrap();
        let key = |path: &std::path::Path| crate::install::open(path).unwrap().key();
        let was = key(&a);
        assert_eq!(was, key(&link));
        assert_ne!(was, key(&copy));
        assert_eq!(was.content_id(), key(&copy).content_id());
        let mut more = std::fs::OpenOptions::new().append(true).open(&a).unwrap();
        std::io::Write::write_all(&mut more, b"records").unwrap();
        assert_eq!(was, key(&a), "written into");
        std::fs::rename(&copy, &a).unwrap();
        assert_ne!(was, key(&a), "replaced");
        let one = || Pack::of_bytes(module.clone()).unwrap();
        let (one, other) = (one(), one());
        assert_ne!(one.key(), other.key());
        assert_eq!(one.key(), one.clone().key());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// spec 017 FR74: a package's pack with two modules of one name doesn't open, whether one row has the name
    /// or two; nor a module's own with two modules, or none.
    #[test]
    fn a_pack_with_two_answers_for_a_module_is_refused() {
        let of = |profile: Profile, names: &[&str], twice: bool| {
            let mut its = ByHand {
                modules: vec![ModuleRow::default(); names.len()],
                values: vec![(value_kind::ARRAY, 0, vec![], vec![])],
                lists: vec![vec![]],
                ..Default::default()
            };
            let store = slean_term::Store::new();
            let mut b = store.builder();
            for (row, name) in its.modules.iter_mut().zip(names) {
                row.name = b.mk_name_from_dotted(name).0;
            }
            let named = |b: &mut Builder<'_>| {
                names
                    .iter()
                    .for_each(|name| _ = b.mk_name_from_dotted(name))
            };
            let mut file = its.file(named).unwrap().0;
            if twice {
                // (both names are the string 1 under the anonymous one, and the front says that they have one hash)
                let mut apart = Apart::of(&file).unwrap();
                let piece = apart.pieces_of(Table::Name).start;
                apart.pieces[piece] =
                    [&[0, 0][..], &[name::STR | class::ONE << 4; 2], &[1, 1]].concat();
                let (one, other) = apart
                    .entries(Array::ModulesByName, 8)
                    .unwrap()
                    .split_at_mut(8);
                other[..4].copy_from_slice(&one[..4]);
                file = apart.file();
            }
            Pack::of_bytes(called(file, profile)).map(|_| ())
        };
        assert_eq!(of(Profile::Package, &["A.B", "B", "A"], false), Ok(()));
        for (names, twice) in [(&["A.B", "B", "A.B"][..], false), (&["A", "B"], true)] {
            let two = of(Profile::Package, names, twice).unwrap_err().to_string();
            assert!(two.contains("another module has its name"), "{two}");
        }
        assert_eq!(of(Profile::Module, &["A"], false), Ok(()));
        for names in [&["A", "B"][..], &[]] {
            let e = of(Profile::Module, names, false).unwrap_err().to_string();
            assert!(e.contains("a module's own pack, of"), "{e}");
        }
    }

    /// spec 003 FR18: a constructor row no Lean object is (a tag past `LeanMaxCtorTag`, 256
    /// fields, a scalar area of 4096 bytes) is refused: its reader builds the row as it is.
    #[test]
    fn a_constructor_lean_cannot_hold_is_refused() {
        let (ctor, last) = (value_kind::CTOR, value_kind::MAX_CTOR_TAG);
        let one = Ref::Scalar(1);
        let values = vec![
            (ctor, last, vec![], vec![1]),
            (ctor, last + 1, vec![], vec![]),
            (ctor, 0, vec![one; 256], vec![]),
            (ctor, 0, vec![], vec![0; 4096]),
            (ctor, 0, vec![one; 255], vec![0; 4095]),
        ];
        let p = Pack::of_bytes(library(values, 1)).unwrap();
        let vs = p.values().unwrap();
        assert!(vs.get(0).is_ok() && vs.get(4).is_ok());
        for id in 1..4 {
            assert!(matches!(vs.get(id), Err(Error::Shape { .. })), "row {id}");
        }
    }

    /// spec 017 FR51: a scalar array is one of numbers of 1, 2, 4 or 8 bytes, as in Lean's files, and its bytes are those of some, or it's refused where it's read.
    #[test]
    fn a_scalar_array_lean_cannot_hold_is_refused() {
        let row = |size, bytes| (value_kind::SARRAY, size, vec![], vec![7; bytes]);
        let values = vec![
            row(1, 5),
            row(2, 6),
            row(4, 4),
            row(8, 0),
            row(0, 0),
            row(0, 3),
            row(2, 5),
            row(3, 3),
            row(16, 16),
            row(255, 0),
        ];
        let n = values.len() as u32;
        let p = Pack::of_bytes(library(values, 1)).unwrap();
        let vs = p.values().unwrap();
        assert!((0..4).all(|id| vs.get(id).is_ok()));
        for id in 4..n {
            assert!(matches!(vs.get(id), Err(Error::Shape { .. })), "row {id}");
        }
    }

    /// spec 017 FR51: a value row is a thunk or a finished task that has its value, or it's refused: one of a cell, a promise, a closure or an
    /// external object, and one without its value.
    #[test]
    fn a_row_of_what_is_no_data_is_refused() {
        use slean_olean::image::{TAG_CLOSURE, TAG_EXTERNAL, TAG_PROMISE, TAG_REF};
        let one = Ref::Scalar(1);
        let row = |tag, refs: &[Ref]| (value_kind::THUNK, tag, refs.to_vec(), vec![]);
        let mut values: Vec<OneValue> = [TAG_THUNK, TAG_TASK].map(|tag| row(tag, &[one])).into();
        values.extend(
            [TAG_REF, TAG_PROMISE, TAG_CLOSURE, TAG_EXTERNAL, 0].map(|tag| row(tag, &[one])),
        );
        values.extend([row(TAG_THUNK, &[]), row(TAG_TASK, &[one, one])]);
        let n = values.len() as u32;
        let p = Pack::of_bytes(library(values, 1)).unwrap();
        let vs = p.values().unwrap();
        assert!((0..2).all(|id| vs.get(id).is_ok()));
        for id in 2..n {
            assert!(matches!(vs.get(id), Err(Error::Shape { .. })), "row {id}");
        }
    }

    /// A pair of scalars, an array of it twice, and a constructor over both with a word of scalars.
    fn three() -> Vec<OneValue> {
        vec![
            (
                value_kind::CTOR,
                0,
                vec![Ref::Scalar(1), Ref::Scalar(2)],
                vec![],
            ),
            (
                value_kind::ARRAY,
                0,
                vec![Ref::Value(0), Ref::Value(0)],
                vec![],
            ),
            (
                value_kind::CTOR,
                3,
                vec![Ref::Value(0), Ref::Value(1)],
                vec![7, 0, 0, 0, 0, 0, 0, 0],
            ),
        ]
    }

    /// spec 017 FR51: rows read back as they were written, every reference checked.
    #[test]
    fn a_small_pack_reads_back() {
        let mut its = ByHand {
            values: three(),
            lists: vec![vec![4, 5]],
            ..Default::default()
        };
        its.consts.push(ConstRow {
            name: 1,
            kind: const_kind::AXIOM,
            flags: 0,
            level: 0,
            level_params: 0,
            ty: 0,
            value: NONE,
            extra: NONE,
            module: 0,
        });
        let consts = [(0, 1), (1, 1), (1, 1)];
        its.modules.push(ModuleRow {
            consts,
            ..Default::default()
        });
        let (file, _) = its.file(|b| named(b, 6)).unwrap();
        let p = Pack::of_bytes(file).unwrap();
        let v = p.values().unwrap();
        assert_eq!(v.len(), 3);
        for (id, (kind, tag, refs, scalars)) in (0..).zip(three()) {
            let its = v.get(id).unwrap();
            assert_eq!((its.kind, its.tag, its.scalars), (kind, tag, &scalars[..]));
            assert_eq!(
                its.fields().collect::<Result<Vec<_>, _>>(),
                Ok(refs.clone())
            );
            for (i, r) in refs.into_iter().enumerate() {
                assert_eq!(its.field(i), Ok(r));
            }
        }
        assert_eq!(
            p.lists().unwrap().get(0).unwrap().collect::<Vec<_>>(),
            [4, 5]
        );
        let constant = p.consts().unwrap().get(0).unwrap();
        assert_eq!(
            (constant.name, constant.kind, constant.module),
            (1, const_kind::AXIOM, 0)
        );
        assert!(matches!(v.get(3), Err(Error::Row { .. })));
        assert!(matches!(p.consts().unwrap().get(1), Err(Error::Row { .. })));
        assert!(matches!(p.lists().unwrap().get(1), Err(Error::Row { .. })));
    }

    /// spec 017 FR51: a corrupt or crafted pack is refused with an error, never read out of
    /// bounds: a file cut anywhere, one that begins otherwise, one of another slean's, and rows that refer to one that isn't earlier. (`tests/made_up.rs` makes up
    /// files of all kinds.)
    #[test]
    fn malformed_packs_are_refused() {
        let good = library(three(), 1);
        assert!(Pack::of_bytes(good.clone()).is_ok());
        for cut in 0..good.len() {
            let r = Pack::of_bytes(good[..cut].to_vec());
            assert!(r.is_err(), "a pack cut at {cut} was opened");
        }
        let mut b = good.clone();
        b[0] = b'X';
        assert_eq!(Pack::of_bytes(b).err(), Some(Error::no_pack()));
        // (one that a slean from before there was one form has left)
        let mut b = good.clone();
        b[7] = 1;
        assert!(is_pack(&b) && !is_ours(&b));
        assert_eq!(Pack::of_bytes(b).err(), Some(Error::Made));
        let mut b = good.clone();
        b[MADE_AT] ^= 1;
        assert!(is_pack(&b) && !is_ours(&b));
        assert_eq!(Pack::of_bytes(b).err(), Some(Error::Made));
        // The first value of the array: how many rows it's before that one, less one. The pair has two scalars, and no other row is said before it.
        let mut apart = Apart::of(&good).unwrap();
        let (piece, _) = apart.place(Table::Value, 1).unwrap();
        let b = &mut apart.pieces[piece];
        // (no far number, the shapes, the array's count, then the references' control bytes, each a number in itself)
        let at = 8 + 3 + 1;
        assert_eq!(b[at..at + 6], [1, 2, 0, 0, 1, 0]);
        b[at + 2] = 1;
        let p = Pack::of_bytes(apart.file()).unwrap();
        let v = p.values().unwrap();
        assert!(v.get(0).is_ok() && v.get(1).unwrap().field(1).is_ok());
        assert!(v.get(1).unwrap().field(0).is_err());
        assert!(v.get(1).unwrap().fields().next().unwrap().is_err());
    }

    /// spec 017 FR71: a scalar of more than the 63 bits a boxed one has is refused: an object made
    /// of it would hold another number.
    #[test]
    fn a_scalar_past_63_bits_is_refused() {
        let top = (1 << 63) - 1;
        let good = library(
            vec![(value_kind::CTOR, 0, vec![Ref::Scalar(top)], vec![])],
            1,
        );
        for (word, want) in [
            (top, Some(Ref::Scalar(top))),
            (1 << 63, None),
            (u64::MAX, None),
        ] {
            let mut apart = Apart::of(&good).unwrap();
            let (piece, _) = apart.place(Table::Value, 0).unwrap();
            let mut b = Vec::new();
            // One far number, a scalar, of eight bytes; the shape; and the reference: the first of the far ones.
            (0..8).for_each(|kind| put_number(&mut b, u64::from(kind == value::SCALAR)));
            b.push(far::LONG.iter().position(|long| *long == 8).unwrap() as u8);
            b.extend(word.to_le_bytes());
            b.extend([0, 3 << 4, 0]);
            if word == top {
                assert_eq!(b, apart.pieces[piece]);
            }
            apart.pieces[piece] = b;
            let p = Pack::of_bytes(apart.file()).unwrap();
            let read = p.values().unwrap().get(0).and_then(|v| v.field(0));
            assert_eq!(read.ok(), want);
            assert_eq!(Ref::scalar(word), want);
        }
    }
}
