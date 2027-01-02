//! What stands where in slean's file (spec 017 DEC-15): for who writes one ([`super::write`]) and who reads it ([`super::read`]).
//!
//! **The file** is its head ([`HEAD`] bytes), the front, the pieces one after the other, and the records behind them ([`super::behind`]), which aren't part of
//! what the file is. Nothing lies between these.
//!
//! **The head:** [`MAGIC`]; what kind of file it is ([`crate::format::Profile`], one byte), its flags (one byte, [`HAS_BIG_NUMBERS`]) and two zeros; the
//! front's length (u32); the number of the slean that wrote it (16 bytes); the BLAKE3 of these 32 bytes and the front (32 bytes). That one is the file's
//! identity, since the front has a checksum of each piece.
//!
//! **The front** says how many arrays it has (u32), then of each ([`ArrayRow`]) what it is ([`Array`]), of which table, how many entries it has and where in
//! the front it begins, a multiple of 4. They're in that order, and no two are of one kind and table. Numbers in the head and in the front are little-endian
//! and of fixed length. So nothing has to be unpacked to find something.
//!
//! **A table** ([`Table`]) is rows, numbered from 0. **A piece** is the bytes of 1, 2, 4, … rows that follow each other in one table, packed by themselves
//! (LZ4, one block; as they are where that isn't shorter). Pieces are numbered through all tables, in the order in which they lie in the file: first those
//! that an import goes through, of all tables, then the statements, and so on ([`Group`]). A table's rows are in runs ([`RunRow`]): within a run each piece
//! has the same number of rows but for the last one. A piece of more than one row is at most [`MOST_UNPACKED`] bytes long.
//!
//! **References** between rows are the rows' numbers. A row's parts in its own table have smaller numbers than the row, in whichever group they are. Whoever
//! reads a reference checks it: nothing in a file says that it's right.
//!
//! **What isn't in it:** whatever can be worked out from the rest. No hash of a name or an expression, no flags of a term, no memory address.

/// The first 8 bytes.
pub const MAGIC: [u8; 8] = *b"SLEANPK\x02";
/// The head's length.
pub const HEAD: usize = 64;
/// Where in the head the kind of the file is (one byte).
pub const KIND_AT: usize = 8;
/// Where its flags are (one byte).
pub const FLAGS_AT: usize = 9;
/// The flag of a file in which a name has a number from 2^64 on ([`name::BIG_NUM`]).
pub const HAS_BIG_NUMBERS: u8 = 1;
/// Where the front's length is (u32).
pub const FRONT_LENGTH_AT: usize = 12;
/// Where the number of the slean is that wrote the file (16 bytes).
pub const WRITER_AT: usize = 16;
/// Where the BLAKE3 of all of the head before it and of the front is (32 bytes).
pub const IDENTITY_AT: usize = 32;

/// How many bytes a piece of more than one row has at most, unpacked: LZ4 finds what repeats that far back.
pub const MOST_UNPACKED: usize = 1 << 16;
/// How many bytes one packed byte can become at most (LZ4's longest match is said by bytes of 255). Who reads a piece refuses one that says more.
pub const MOST_FROM_ONE: usize = 255;

/// The tables, by their numbers in the file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum Table {
    /// Names ([`name`]). The first one is the anonymous name, and no other is. In a library's file those of the extensions that the modules have entries of come
    /// behind it.
    Name = 0,
    /// Strings: rows of bytes ([`bytes`]), UTF-8. The first one is empty.
    Str = 1,
    /// Universe levels ([`level`]). The first one is 0.
    Level = 2,
    /// Lists of levels ([`lists`]). The first one is empty.
    Levels = 3,
    /// Expressions ([`expr`]).
    Expr = 4,
    /// Naturals from 2^64 on: rows of bytes, the lowest first, the last one not zero.
    Nat = 5,
    /// Metadata: rows of bytes ([`crate::terms::encode_mdata`]).
    MData = 6,
    /// Syntax trees: rows of bytes ([`crate::terms::encode_syntax`]).
    Syntax = 7,
    /// Values: Lean's data without closures ([`value`]).
    Value = 8,
    /// Lists of names ([`lists`]).
    List = 9,
    /// Constants ([`constant`]), each module's together and there level by level ([`module`]).
    Const = 10,
    /// The heads of a module's official files ([`part`]), each module's together: for whoever writes these.
    Part = 11,
    /// The constants by their names' hashes ([`index`]).
    ConstIndex = 12,
    /// The modules' functions by their names' hashes ([`index`]): a function's number is its place among all of them, module by module ([`module::FUNCTIONS`]).
    CodeIndex = 13,
    /// Each module's `.ilean`, by the module's number: rows of bytes, empty where there's none. The first byte is its form, the others are as
    /// [`crate::ilean`] says: 0 its own bytes, 1 its tree, whose strings are rows of [`Table::IleanStr`].
    Ilean = 14,
    /// The strings of the `.ilean`s' trees, the most used first: rows of bytes, UTF-8.
    IleanStr = 15,
    /// In a module's own file: the C of its code, one row of bytes.
    C = 16,
    /// In a module's own file: the proofs that its run keeps for later ones ([`crate::records`]), rows of bytes: a key (32 bytes), and what's kept under it, in
    /// the order of their keys.
    Proof = 17,
}

/// How many tables there are.
pub const TABLES: usize = 18;

/// All tables, by their numbers.
pub const ALL_TABLES: [Table; TABLES] = [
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
    Table::Const,
    Table::Part,
    Table::ConstIndex,
    Table::CodeIndex,
    Table::Ilean,
    Table::IleanStr,
    Table::C,
    Table::Proof,
];

/// What's read together in a library's file, in the order in which it lies there. A row is in the first group that comes to it. (Only for who writes a file, and
/// for who wants to read a group as a whole: no row's meaning depends on it.)
///
/// **A module's own file** is read as a whole. Its groups are its official files in the order of [`module::SHOWN`], each one's theorems' proofs behind the rest of
/// it: the group is twice the file's place there, and one more for the proofs; [`REST`] is what's of none of them.
///
/// **What a row refers to** is in its group or in one before it, in a library's file and in a module's own: a row gets its number once its parts have theirs, and a group
/// ends with the rows that each table has by then. So whoever wants what hangs from the rows of a group needs no more than the groups up to it. One thing is
/// otherwise: a constant's value. In a library all constants are in [`Group::Statement`], and their values in [`Group::Definition`] or [`Group::Proof`]; in a module's
/// own file a theorem's proof is in the group behind the theorem's. (A made-up file can say otherwise. Whoever reads a reference checks it, there as everywhere.)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum Group {
    /// What an import goes through: the modules' imports, their constants' names, and the entries of the extensions that aren't asked by name.
    Import = 0,
    /// The same of the private level.
    ImportAll = 1,
    /// The constants' statements.
    Statement = 2,
    /// The values of the constants that aren't theorems.
    Definition = 3,
    /// Entries that are asked for by name.
    ByName = 4,
    /// Functions' code.
    Code = 5,
    /// The theorems' proofs.
    Proof = 6,
    /// What's left: only for official files.
    Rest = 7,
}

/// How many groups there are.
pub const GROUPS: usize = 8;
/// The group of what's in a module's own file and none of its official files say.
pub const REST: u8 = u8::MAX;

/// An array of the front. (None is of the kind 8.)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(u8)]
pub enum Array {
    /// Of each table that has rows: its runs ([`RunRow`]), and one more that says where they end: how many rows the table has, and the piece behind its last.
    Runs = 0,
    /// The pieces ([`PieceRow`]). (Its table is 0.)
    Pieces = 1,
    /// Of [`Table::Str`] how many bytes, of [`Table::Levels`] how many levels the table's pieces before each of its pieces have, and all of them (u32); of
    /// [`Table::Value`] how many words of 8 bytes the objects of their values take ([`value::object_words`]).
    Begins = 2,
    /// The modules ([`module`]). (Its table is 0.)
    Modules = 3,
    /// The modules by the upper halves of their names' hashes: pairs of that and the module's number (u32 each), in order. (Its table is 0.)
    ModulesByName = 4,
    /// Of [`Table::ConstIndex`] and [`Table::CodeIndex`]: the first hash of each of its pieces (u32).
    Firsts = 5,
    /// The values' shapes ([`value::ShapeRow`]).
    Shapes = 6,
    /// The numbers of the names that two modules of the file have each a constant or a function of, in order (u32). (Its table is 0.)
    OfTwo = 7,
    /// The slean and the Lean that made the modules: pairs of texts, each its length (u32) and its bytes, padded with zeros to a multiple of 4 at the end; how
    /// many pairs is the array's count. (Its table is 0.)
    Makers = 9,
    /// In a module's own file, of each of its official files what its importers know it by ([`PartSumRow`]), in the order of [`module::SHOWN`]. (Its table
    /// is 0.)
    PartSums = 10,
}

/// An array of the front, as the front says it, 12 bytes: `{what u8, table u8, 0 u16, how many entries u32, where it begins u32}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArrayRow {
    pub what: u8,
    pub table: u8,
    pub count: u32,
    pub at: u32,
}

/// The length of an [`ArrayRow`].
pub const ARRAY_ROW: usize = 12;

/// Rows of one table whose pieces have 2^`shift` rows each, 12 bytes: `{the first row u32, the first piece u32, shift u8, group u8, 0 u16}`. The run ends
/// where the next one begins.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RunRow {
    pub row: u32,
    pub piece: u32,
    pub shift: u8,
    pub group: u8,
}

/// The length of a [`RunRow`].
pub const RUN_ROW: usize = 12;

/// A piece, 24 bytes: `{its length in the file u32, its length unpacked u32, 16 bytes}`. Where it begins is what the ones before it have in all. One whose
/// lengths are the same isn't packed. The 16 bytes are the first of the BLAKE3 of its bytes in the file and zeros behind them, [`padded`] in all: so nothing is
/// unpacked that isn't what the front says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PieceRow {
    pub length: u32,
    pub unpacked: u32,
    pub sum: [u8; 16],
}

/// The length of a [`PieceRow`].
pub const PIECE_ROW: usize = 24;

/// How many bytes of a piece of `length` are hashed, the zeros behind it included. (BLAKE3 does 16 blocks of 1 KB at once, in a third of the time that it takes
/// for 15. Of one block it does no more than there is.)
pub const fn padded(length: usize) -> usize {
    match length {
        ..=0x400 => length,
        ..=0x4000 => length.next_power_of_two(),
        _ => length.next_multiple_of(0x4000),
    }
}

/// What stands for an official file of a module, 24 bytes: `{its level u32 ([`part`]), how many of the values' shapes its rows and those before them use u32,
/// 16 bytes}`. The 16 bytes are the first of a BLAKE3 of what the front says of the pieces of that file and of those before it in [`module::SHOWN`], and of
/// their heads ([`part`]; [`super::sums`]). So it stands for all that these say, whatever else is in the file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PartSumRow {
    pub level: u32,
    pub shapes: u32,
    pub sum: [u8; 16],
}

/// The length of a [`PartSumRow`].
pub const PART_SUM_ROW: usize = 24;

// ----- Numbers in a piece -----

/// Appends `v` in groups of seven bits, the lowest first, each byte but the last with its top bit set (LEB128).
pub fn put_number(b: &mut Vec<u8>, mut v: u64) {
    while v >= 0x80 {
        b.push(v as u8 | 0x80);
        v >>= 7;
    }
    b.push(v as u8);
}

/// The number at `*at` in `b` ([`put_number`]), `*at` moved behind it. None where `b` ends in it, or where it's past 64 bits.
#[inline]
pub fn number(b: &[u8], at: &mut usize) -> Option<u64> {
    let mut v = 0u64;
    for shift in (0..64).step_by(7) {
        let byte = *b.get(*at)?;
        *at += 1;
        if shift == 63 && byte > 1 {
            return None;
        }
        v |= u64::from(byte & 0x7F) << shift;
        if byte < 0x80 {
            return Some(v);
        }
    }
    None
}

/// `v` as a number that's small where `v` is close to 0 on either side: 0, -1, 1, -2, 2, … are 0, 1, 2, 3, 4, …
pub fn folded(v: i64) -> u64 {
    (v << 1 ^ v >> 63) as u64
}

/// What [`folded`] made `v` of.
#[inline]
pub fn unfolded(v: u64) -> i64 {
    (v >> 1) as i64 ^ -((v & 1) as i64)
}

/// The far numbers of a piece: those that its rows have no room for, each once, in order. As bytes: how many there are ([`put_number`]); then for every four of them
/// a byte that says how long each is, less one, two bits each, the first one's the lowest; then the numbers, the lowest byte first: the first one, and how much more
/// than the one before it each other one is, less one. A row says the place of one in this list, in [`width`] bytes.
///
/// A number has 1, 2, 3 or 4 bytes; where a list's numbers may have more than 32 bits, 1, 2, 4 or 8 ([`LONG`]).
pub mod far {
    /// How many bytes the number has whose length is said by `how`.
    pub const SHORT: [u8; 4] = [1, 2, 3, 4];
    /// The same in a list of numbers that may have more than 32 bits: names' and boxed scalars'.
    pub const LONG: [u8; 4] = [1, 2, 4, 8];

    /// Which of the two the far numbers have that are references of the kind `kind` ([`super::value`]).
    pub const fn of_kind(kind: u8) -> [u8; 4] {
        match kind {
            super::value::SCALAR => LONG,
            _ => SHORT,
        }
    }

    /// How many bytes a place among `count` far numbers takes in a row.
    pub fn width(count: usize) -> usize {
        1 + usize::from(count > 1 << 8) + usize::from(count > 1 << 16)
    }
}

/// How a row says a number, in two bits of its control byte.
pub mod class {
    /// It's 0, and has no byte.
    pub const ZERO: u8 = 0;
    /// It's in one byte.
    pub const ONE: u8 = 1;
    /// It's in two bytes, the lower one first.
    pub const TWO: u8 = 2;
    /// It's a far number ([`super::far`]), and its place among them follows.
    pub const FAR: u8 = 3;
}

// ----- The tables -----

/// A piece of expressions: its far numbers, a control byte for each row, and the rows' numbers, row by row.
///
/// The control byte: what it is in the upper four bits, then how its first and its second number are said, two bits each ([`class`]). A subexpression is said
/// as how many rows it's before the row, less one, and where that's more than 65,535 as a far number: its own number. A name is said as a far number alone:
/// its own number with the top bit set ([`expr::NAME`]). All other numbers are said as they are.
///
/// Behind the row's first and second number come, for some kinds, more far numbers' places:
///
/// | what | first | second | then |
/// |---|---|---|---|
/// | [`expr::APP`] | the function | the argument | |
/// | [`expr::LAM`]` + b`, [`expr::PI`]` + b`, `b` the binder's kind | the binder's type | the body | the binder's name |
/// | [`expr::LET`], [`expr::HAVE`] | the type | the value | the name, then the body's own number |
/// | [`expr::CONST`] | the name | the list of levels | |
/// | [`expr::PROJ`] | the field's place | the term | the structure's name |
/// | [`expr::MDATA`] | the metadata | the term | |
/// | [`expr::OTHER`] | | | a byte before the numbers says which: |
/// | [`expr::BVAR`] | the variable's number | 0 | |
/// | [`expr::SORT`] | the level | 0 | |
/// | [`expr::NAT`] | the lower half of its 64 bits | the upper half | |
/// | [`expr::BIG_NAT`] | its row in [`Table::Nat`] | 0 | |
/// | [`expr::STR`] | the string | 0 | |
/// | [`expr::FVAR`], [`expr::MVAR`] | the name's number | 0 | |
pub mod expr {
    pub const APP: u8 = 0;
    pub const LAM: u8 = 1;
    pub const PI: u8 = 5;
    pub const LET: u8 = 9;
    pub const HAVE: u8 = 10;
    pub const CONST: u8 = 11;
    pub const PROJ: u8 = 12;
    pub const MDATA: u8 = 13;
    pub const OTHER: u8 = 15;

    pub const BVAR: u8 = 0;
    pub const SORT: u8 = 1;
    pub const NAT: u8 = 2;
    pub const BIG_NAT: u8 = 3;
    pub const STR: u8 = 4;
    pub const FVAR: u8 = 5;
    pub const MVAR: u8 = 6;

    /// What a name's number has besides among the far numbers: so names lie together there.
    pub const NAME: u32 = 1 << 31;
}

/// A piece of values: its far numbers by kind of reference, a byte for each row that says its shape, the counts of the rows whose shape doesn't say them, the
/// kinds of the references whose row's shape doesn't say them, a control byte for each reference of all rows, the references' numbers, and the rows' bytes of
/// scalars, one row's behind the other's.
///
/// **The far numbers:** for each kind of reference from 0 to 7 how many there are ([`super::put_number`]), then for each its numbers as in [`super::far`], but
/// without the count. A place is within the kind's own list.
///
/// **The shape** is a row of [`super::Array::Shapes`]: what kind of object it is and its tag ([`crate::format::value_kind`]), how many references and how many
/// bytes of scalars it has, and of which kind each reference is. Where a number is [`value::GIVEN`], it's among the counts ([`super::put_number`]), a row's
/// references before its bytes. Before both of them comes the shape's own number, for a row that says [`value::RARE`] as its shape. Where the kinds are
/// [`value::MIXED`], each reference has a byte of its own that says its kind.
///
/// **A reference's control byte:** how its number is said in bits 4 and 5 ([`super::class`]), and the number's highest four bits in the lowest; the upper two
/// are 0. So one without another byte says 0 to 15, one with a byte 0 to 4,095, one with two 0 to 1,048,575. A far number's place has these four bits too,
/// above as many bytes as [`value::width`] says for the kind that has most far numbers in the piece.
///
/// A value is said as how many rows it's before the row, less one, and where that's more than 1,048,575 as a far number: its own number. A name, an expression
/// and a string are always far numbers. All other numbers are said as they are, or as far ones.
pub mod value {
    /// A boxed scalar, below 2^63.
    pub const SCALAR: u8 = 0;
    pub const VALUE: u8 = 1;
    pub const NAME: u8 = 2;
    pub const LEVEL: u8 = 3;
    pub const EXPR: u8 = 4;
    pub const STR: u8 = 5;
    /// A natural of at least 64 bits: a row of this table too.
    pub const NAT: u8 = 6;

    /// The highest number that a control byte and `more` bytes behind it say.
    pub const fn most(more: usize) -> u64 {
        (1 << (4 + 8 * more)) - 1
    }

    /// How many bytes behind its control byte the place of a far number has, where the kind that has most of them in the piece has `most`: up to
    /// [`value::MOST_FAR`].
    pub const fn width(most: usize) -> usize {
        1 + (most > 1 << 12) as usize + (most > 1 << 20) as usize
    }
    /// How many far numbers of one kind a piece can have. (A piece of one value can have any number of references.)
    pub const MOST_FAR: usize = 1 << 28;

    /// A shape, 24 bytes: `{kind u8, tag u8, references u16, bytes of scalars u16, how the kinds are said u8, 0 u8, 16 bytes of kinds}`. The kinds of up to 32
    /// references are four bits each, the first one's the lowest.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
    pub struct ShapeRow {
        pub kind: u8,
        pub tag: u8,
        pub refs: u16,
        pub scalars: u16,
        pub how: u8,
        pub kinds: [u8; 16],
    }

    /// How many words of 8 bytes the object of a value of the kind `kind` ([`crate::format::value_kind`]) takes as Lean makes it: its header (an array's and a number's has two
    /// more than a constructor's), one for each of its `refs` references, and its `scalars` bytes.
    #[inline(always)]
    pub const fn object_words(kind: u8, refs: usize, scalars: usize) -> usize {
        let head = match kind {
            crate::format::value_kind::CTOR => 1,
            _ => 3,
        };
        head + refs + scalars.div_ceil(8)
    }

    /// The length of a [`ShapeRow`].
    pub const SHAPE_ROW: usize = 24;
    /// A count of a [`ShapeRow`] that each row says for itself.
    pub const GIVEN: u16 = u16::MAX;
    /// What a row says as its shape where that has a number from here on.
    pub const RARE: u8 = u8::MAX;

    /// [`ShapeRow::how`]: each reference has its own kind there.
    pub const EACH: u8 = 0;
    /// All references are of the first one's kind.
    pub const ALL: u8 = 1;
    /// The piece says each reference's kind.
    pub const MIXED: u8 = 2;
    /// How many kinds a shape can say.
    pub const KINDS: usize = 32;
}

/// A piece of rows of bytes: each one's length ([`super::put_number`]), then all bytes.
pub mod bytes {}

/// A piece of columns: for each column its number in each row, as how much it differs from the row before it, [`super::folded`] ([`super::put_number`]); in the
/// first row from 0.
pub mod columns {}

/// A piece of lists of numbers: how many each list has ([`super::put_number`]), then all numbers, each as how much it differs from the one before it, whichever
/// list that's in, [`super::folded`]; the first one from 0.
pub mod lists {}

/// A piece of levels, columns: what it is and two numbers, 0 where it has none: a sublevel as how many rows it's before the row, less one, a name as its number.
pub mod level {
    pub const ZERO: u8 = 0;
    pub const SUCC: u8 = 1;
    pub const MAX: u8 = 2;
    pub const IMAX: u8 = 3;
    pub const PARAM: u8 = 4;
    pub const MVAR: u8 = 5;
}

/// A piece of constants, columns: the name; the kind and what its flags say, `kind | flags << 3` ([`crate::format::const_kind`]); the list of its universe
/// parameters; the type; the value and the row of the kind's other fields, each with one more than its number, 0 where there's none. Which module and which
/// level it's of, the module says.
pub mod constant {
    pub const COLUMNS: usize = 6;
}

/// A piece of heads of official files, columns: the module; the level (`0` to `4`: `.olean`, `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`); its version,
/// its flags and whether it says that it's of the module system, `version | flags << 8 | is << 16`; which of [`Array::Makers`] made it; the address that it's
/// for; its imports (a value) and its extra names (a list). Its constants and its entries the module's row says, and nobody else: what an import goes by is
/// what whoever checks the official files sees. What a module's first official file says of the imports, the extra names and the module system is what the
/// row does, else the file is damaged; and so it is where a row has constants or entries for an official file that isn't here.
pub mod part {
    pub const COLUMNS: usize = 7;

    /// Whether a program can have a file at the address `base`. (From a higher one a file can come to the last address there is, and an object of it to 0.)
    pub fn is_an_address(base: u64) -> bool {
        base >> 48 == 0
    }
}

/// A piece of an index: for each row how much its hash is above the one before it ([`super::put_number`]; the first one: above the piece's first hash, which the
/// front has, [`Array::Firsts`]), then for each row its number: where its hash is the one before it's how much it is above that one's, else as it is. A hash is
/// the upper half of `Name.hash`; rows are in the order of their hashes, and of their numbers where these are the same. In [`Table::CodeIndex`] then each
/// row's name's number, as it is.
pub mod index {}

/// The modules in the front.
pub mod module {
    /// A module, 96 bytes: 16 numbers (u32) by the places below, then what stands for all that a module sees that imports it, and for what one sees that has it by
    /// `import all` (16 bytes each): of its own file's [`super::PartSumRow`]s that of the last official file which it sees. It says nothing of what the module
    /// itself imports.
    pub const ROW: usize = 96;
    /// Its name.
    pub const NAME: usize = 0;
    /// [`module::IS_MODULE`], [`module::HAS_ILEAN`], [`module::OUT_OF_ORDER`] and [`module::OTHER_NAMES`].
    pub const FLAGS: usize = 1;
    /// The flag of a module of the module system.
    pub const IS_MODULE: u32 = 1;
    /// The flag of one whose `.ilean` the file has.
    pub const HAS_ILEAN: u32 = 2;
    /// The flag of one that has functions in one of its official files whose names' hashes don't rise from each to the next: two of one name, or another order than Lean's writer has them in.
    /// Lean looks for one by halves (`findAtSorted?`), so there it can find another one, or none; next to no module is so.
    pub const OUT_OF_ORDER: u32 = 4;
    /// The flag of one whose `extraConstNames` aren't its functions, but for some that are constants of it, or that has two constants of one name: some program has put it together. An import that
    /// has it doesn't find its constants by their names.
    pub const OTHER_NAMES: u32 = 8;
    /// The value that is its imports.
    pub const IMPORTS: usize = 2;
    /// Its first constant.
    pub const CONSTS: usize = 3;
    /// How many constants its exported, server and private levels have, which follow each other from the first one on.
    pub const COUNTS: usize = 4;
    /// The list of its extra constant names.
    pub const EXTRA: usize = 7;
    /// The values that are its entries on each of the three levels.
    pub const ENTRIES: usize = 8;
    /// The values that are the entries of its `.ir.sig` and its `.ir`.
    pub const CODE: usize = 11;
    /// The name of the package that it's of; the anonymous one where the file doesn't say.
    pub const PACKAGE: usize = 13;
    /// Its first function's number; they end where the next module's begin, the last one's where the rows of [`super::Table::CodeIndex`] do. They're the
    /// entries of `declMapExt` in its `.ir`, for one that isn't of the module system in its `.olean`, in their order.
    pub const FUNCTIONS: usize = 14;
    /// Nothing: 0. (There's room for one number more.)
    pub const NOTHING: usize = 15;
    /// Where the two checksums begin.
    pub const SUMS_AT: usize = 64;

    /// The levels of a module's official files in the order in which its own file has them: first the ones that everybody sees who imports it (`.olean`,
    /// `.ir.sig`, `.ir`), then those that `import all` sees besides (`.olean.server`, `.olean.private`).
    pub const SHOWN: [u8; 5] = [0, 3, 4, 1, 2];
    /// How many of these everybody sees.
    pub const SHOWN_TO_ALL: usize = 3;
}

/// A piece of names: its far numbers, a control byte for each row, and the rows' numbers.
///
/// The control byte: what it is in the lowest two bits ([`name::STR`] and so on), how its prefix is said in the next two and how its component in the two above
/// them ([`class`]); the highest two are 0.
///
/// **The prefix:** [`class::ZERO`] is the same prefix as in the last row before that had one (in the piece's first one: the anonymous name); else how many rows
/// it's before the row, or a far number: its own number.
/// **The component** of a name with a string, or with the digits of a number from 2^64 on, is a string: [`class::ZERO`] is the one after the last string that a
/// row before said (in the piece's first one: string 0); else the string's number, or that as a far number. That of a name with a number is the number: 0, as it
/// is, or a far number. So whoever begins to read in the middle of a piece has to know two numbers there. The anonymous name's row says nothing else.
pub mod name {
    pub const ANONYMOUS: u8 = 0;
    pub const STR: u8 = 1;
    pub const NUM: u8 = 2;
    pub const BIG_NUM: u8 = 3;
}
