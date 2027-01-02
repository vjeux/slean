//! spec 017 FR72, spec 043 FR20: the fields slean is told of when Lean code reads them itself, with no
//! function of Lean's in between: [`ALWAYS`] and [`RECORDING`] name each, with its structure and what to
//! do. A field's read is a load, so whoever keeps something else than Lean's value in a field, or needs
//! to know that it was read, adds it here. Beside the environment, a command's file map: the text of the
//! file and where its lines begin, which its elaborator can read whole; and what says where something stands
//! in it: a syntax's bytes, a message's lines, a declaration's.
//!
//! **Who tells:** the interpreter and just-in-time code (slean-ir's `field_reads`), before the read. A
//! field here costs a comparison at every read of a field at its position, in every process. What tells its
//! structure from others of one shape ([`Field::known_by`]) is asked there too: the state of a program's
//! loop is a pair, or three or four values, and is asked at every turn.
//!
//! **What nobody tells of:** reads that native code makes, compiled from C or from its IR: a compiled
//! program's own, a plugin's, a `precompileModules` library's. Whether there is such code in the process, or is about to be, `slean_base::natives` knows:
//! where [`foreign_code`](slean_base::natives::foreign_code) says so, Lean's own value has to be in the
//! field from the start; what a process has kept elsewhere before the first library's code runs, it
//! puts there first ([`before_foreign_code`](slean_base::natives::before_foreign_code)).
//!
//! Nobody says of an object that comes here of which type it is, so each question about one is about its whole header, exactly as Lean
//! makes an object of the type, and then about what it holds. A place in the memory of an object with more fields, or with another
//! constructor's number (spec 016 FR18), isn't known by that. A program makes such an object itself, of a place that it has read
//! before: that was told of.

use crate::env::pack_read;
use lean_obj::{Kind, LArray, LString, LTask, Nat, Obj, Reads, Value as _};
use lean_types::init::prelude::{PosRaw, PosRawApi as _};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::environment::kinds;
use slean_base::hash::table::FxHashSet;
use slean_base::sync::RwLock;
use slean_record::ConstPart;
use slean_rt::containers::asked;
use slean_rt::lean::{
    Boxed, Held, LeanArray, LeanClosure, LeanExternal, LeanMPZ, LeanMaxCtorTag, LeanString,
    LeanTask, LeanThunk,
};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};

/// The constructor that an object is of: which of its type's (a structure has the one, 0), how many object fields it has, and
/// how many bytes the others take.
#[derive(Clone, Copy)]
pub struct Shape {
    pub constructor: u8,
    pub objects: u8,
    pub scalars: usize,
}

/// A field, and what to note where Lean code reads it itself.
pub struct Field {
    shape: Shape,
    /// Which of the object fields it is, in the structure's order.
    field: u32,
    /// What some fields of each such structure hold, for whoever asks to go on where they hold something else. `before_read` asks the rest.
    known_by: &'static [Held],
    /// What the field holds in such a structure: asked where the object may have lost some of its parts, and only what's read can be looked at.
    holds: fn(&Obj) -> bool,
    /// Whether that's called of a read, too, whose value only goes into the same field of a copy (`slean_ir::field_reads`).
    tells_of_moves: bool,
    /// Called on the thread that reads, before the read.
    before_read: Notes,
}

impl Field {
    /// The same, of which nobody is told where the value only moves. Lean's core context is copied wherever a program sets an option or a namespace, and the
    /// count of heartbeats that the command began with goes along; a command's own wherever a program says at which syntax something is wrong (`withRef`), and
    /// the byte that the command begins at goes along. Who reads it out of the copy is told, which can be another structure of that shape: so nothing but the field's
    /// own value may be asked, neither by [`Field::known_by`] nor by who is called.
    const fn but_not_of_moves(self) -> Field {
        assert!(matches!(self.before_read, Notes::OfValue(_)));
        Field {
            tells_of_moves: false,
            ..self
        }
    }

    /// The same, of which one knows that much more.
    const fn that_holds(self, holds: fn(&Obj) -> bool) -> Field {
        Field { holds, ..self }
    }
}

/// What's noted of a field's read, and by what.
#[derive(Clone, Copy)]
enum Notes {
    /// Called with the object. Another structure of the same shape comes here too: it looks at the object first. One that may have lost some of its
    /// parts can't be looked at, so it counts as the structure.
    OfObject(fn(&Obj)),
    /// Called with what the field holds, which says all by itself, whatever object has it.
    OfValue(fn(&Obj)),
    /// The same as `OfObject` for what an import has, which is never freed, so that it never loses a part: one that may have lost some is none of an import's.
    OfImports(fn(&Obj)),
}

/// Makes what an import left to be made in a field, given what the field holds: once it returns, Lean code finds there what it should.
/// The field may be another structure's of the same shape, in which nothing was left: that's asked of the value, not of the object. Who
/// can't tell by the value alone looks at the object as well, if anybody may (it may have lost some of its parts).
type Makes = fn(&Obj, Option<&Obj>);

/// The field `field` holds an object of the runtime's with this tag.
const fn an(field: u8, tag: u8) -> Held {
    Held {
        field,
        first: tag,
        last: tag,
        boxed: Boxed::None,
        a_files: false,
    }
}

/// It holds a string that can be the text of a file ([`a_files_text`]).
const fn a_text_of_a_file(field: u8) -> Held {
    Held {
        a_files: true,
        ..an(field, LeanString)
    }
}

/// It holds a constructor's object.
const fn a_constructor(field: u8) -> Held {
    Held {
        field,
        first: 0,
        last: LeanMaxCtorTag,
        boxed: Boxed::None,
        a_files: false,
    }
}

/// It holds a constructor's object, or the first constructor of its type, which has no fields (`none`, an anonymous name).
const fn that_or_none(field: u8) -> Held {
    Held {
        boxed: Boxed::Zero,
        ..a_constructor(field)
    }
}

/// The object field `field` of the structure `K`, known by its shape and by what it holds.
const fn of<K: Kind>(field: u32, before_read: fn(&Obj), known_by: &'static [Held]) -> Field {
    noted::<K>(field, Notes::OfObject(before_read), known_by)
}

/// The same, of which `before_read` is noted.
const fn noted<K: Kind>(field: u32, before_read: Notes, known_by: &'static [Held]) -> Field {
    let (objects, scalars) = K::STRUCTURE;
    let shape = Shape {
        constructor: 0,
        objects,
        scalars,
    };
    Field {
        shape,
        field,
        known_by,
        holds: anything,
        tells_of_moves: true,
        before_read,
    }
}

fn anything(_: &Obj) -> bool {
    true
}

/// `SourceInfo.original leading pos trailing endPos`.
const ORIGINAL: Shape = Shape {
    constructor: 0,
    objects: 4,
    scalars: 0,
};

/// `SourceInfo.synthetic pos endPos canonical`.
const SYNTHETIC: Shape = Shape {
    constructor: 1,
    objects: 2,
    scalars: 1,
};

/// `Format.tag n f`, the last of `Format`'s constructors.
const TAG: Shape = Shape {
    constructor: 7,
    objects: 2,
    scalars: 0,
};

/// `Name.num p i`, with its hash.
const NUMBERED: Shape = Shape {
    constructor: 2,
    objects: 2,
    scalars: 8,
};

/// `Expr.mdata data e`, with the word of `Expr.Data`.
const METADATA: Shape = Shape {
    constructor: 10,
    objects: 2,
    scalars: 8,
};

/// `ImportedTree.lazy key entry? children`.
const LAZY: Shape = Shape {
    constructor: 2,
    objects: 3,
    scalars: 0,
};

/// The object field `field` of a node of the imports' merged trees.
const fn of_a_tree(field: u32, before_read: Notes) -> Field {
    Field {
        shape: LAZY,
        field,
        known_by: TREES,
        holds: anything,
        tells_of_moves: true,
        before_read,
    }
}

/// The object field `field` of a constructor of `SourceInfo`'s.
const fn of_source_info(shape: Shape, field: u32, known_by: &'static [Held]) -> Field {
    Field {
        shape,
        field,
        known_by,
        holds: anything,
        tells_of_moves: true,
        before_read: Notes::OfObject(source_info),
    }
}

// What the structures below are known by: nothing that their `before_read` doesn't ask itself, or a read would be missed.
const ORIGINALS: &[Held] = &[a_constructor(0), a_constructor(2)];
const KERNEL_ENVIRONMENTS: &[Held] = &[a_constructor(0)];
const ENVIRONMENTS: &[Held] = &[a_constructor(0)];
const ASYNC_CONSTS: &[Held] = &[a_constructor(0), an(2, LeanTask)];
const MODULES: &[Held] = &[an(4, LeanArray)];
const FILE_MAPS: &[Held] = &[an(0, LeanString), an(1, LeanArray)];
const INPUTS: &[Held] = &[an(0, LeanString), an(1, LeanString), a_constructor(2)];
const PIECES: &[Held] = &[a_text_of_a_file(0)];
const PARSER_STATES: &[Held] = &[a_constructor(0), an(5, LeanArray)];
/// The byte that a command begins at ([`Field::but_not_of_moves`]).
const COMMANDS: &[Held] = &[Held {
    boxed: Boxed::Any,
    ..an(3, LeanMPZ)
}];
const MESSAGES: &[Held] = &[an(0, LeanString), a_constructor(1), an(3, LeanString)];
const RANGES: &[Held] = &[a_constructor(0), a_constructor(2)];
const WIDGETS: &[Held] = &[that_or_none(0), an(1, LeanClosure)];
const PARSER_CONTEXTS: &[Held] = &[a_constructor(2), an(3, LeanArray)];
const TOKENS: &[Held] = &[a_constructor(2)];
const KEPT_QUESTIONS: &[Held] = &[a_constructor(0), that_or_none(1)];
const KEPT_ANSWERS: &[Held] = &[that_or_none(0), that_or_none(3)];
const SNAPSHOTS: &[Held] = &[a_constructor(1), an(3, LeanTask)];
const TREES: &[Held] = &[an(2, LeanThunk)];
const INFO_STATES: &[Held] = &[a_constructor(0), a_constructor(1), a_constructor(2)];
/// The quotation contexts that are taken, a tree of names ([`Field::but_not_of_moves`]). (No tree at all is there only where the command itself has put one: its own context is among them from the start.)
const COMMAND_STATES: &[Held] = &[Held {
    last: 0,
    ..a_constructor(3)
}];
const DATA: &[Held] = &[
    an(0, LeanArray),
    an(1, LeanArray),
    an(2, LeanArray),
    an(3, LeanArray),
    an(4, LeanArray),
];
const HEADERS: &[Held] = &[an(1, LeanArray), an(2, LeanArray), an(7, LeanArray)];
const THEOREMS: &[Held] = &[a_constructor(0), a_constructor(1), that_or_none(2)];
const STATES: &[Held] = &[a_constructor(11)];
const ANY: &[Held] = &[];
/// The number of a name ([`Field::but_not_of_moves`]).
const NUMBERS: &[Held] = &[Held {
    boxed: Boxed::Any,
    ..an(1, LeanMPZ)
}];
/// The count of heartbeats: a natural number. (A `MetavarContext` has the shape, too, and a map there. A structure of a user's can have any number
/// there: [`asked::count_read`].)
const COUNTS: &[Held] = &[Held {
    boxed: Boxed::Any,
    ..an(6, LeanMPZ)
}];

/// The fields told of in every process, each with what makes what's left to be made in it.
pub static ALWAYS: [(Field, Makes); 6] = [
    // `buckets` of a hash map that's made when somebody first reads it (spec 017 FR101)
    (
        Field {
            shape: Shape {
                constructor: lean_obj::later::NUMBER,
                objects: 3,
                scalars: 0,
            },
            field: 1,
            known_by: &[an(2, LeanExternal)],
            holds: anything,
            tells_of_moves: true,
            before_read: Notes::OfImports(never_changes),
        },
        make_map,
    ),
    // `extensions` and `irBaseExts`: the imported entries an import left to be built
    (
        of::<kinds::KernelEnvironment>(3, kernel_environment_states, KERNEL_ENVIRONMENTS),
        make_states,
    ),
    (
        of::<kinds::KernelEnvironment>(4, never_changes, KERNEL_ENVIRONMENTS),
        make_states,
    ),
    // `serverBaseExts`: the same
    (
        of::<kinds::LeanEnvironment>(1, never_changes, ENVIRONMENTS),
        make_states,
    ),
    // `exts?`: the states a constant elaborated beside the file's commands left, the imported ones too
    (
        of::<kinds::AsyncConst>(1, async_const_states, ASYNC_CONSTS),
        make_states_of_a_task,
    ),
    // `entries`: this module's
    (
        of::<kinds::ModuleData>(4, never_changes, MODULES),
        make_module_entries,
    ),
];

/// The fields told of besides in a process that records what commands read.
pub static RECORDING: [Field; 42] = [
    // `constants`
    of::<kinds::KernelEnvironment>(0, kernel_environment_constants, KERNEL_ENVIRONMENTS),
    // `extGens` and `trackedGen`, and `declChangeLog`, `recordingConstGen`, `constAddedGens` and `constGen`: what Lean counts
    of::<kinds::KernelEnvironment>(5, kernel_environment_counts, KERNEL_ENVIRONMENTS),
    of::<kinds::KernelEnvironment>(6, kernel_environment_counts, KERNEL_ENVIRONMENTS),
    of::<kinds::LeanEnvironment>(9, environment_counts, ENVIRONMENTS),
    of::<kinds::LeanEnvironment>(10, environment_counts, ENVIRONMENTS),
    of::<kinds::LeanEnvironment>(11, environment_counts, ENVIRONMENTS),
    of::<kinds::LeanEnvironment>(12, environment_counts, ENVIRONMENTS),
    // `asyncConstsMap`, `localRealizationCtxMap` and `allRealizations`: a program that Lean specializes a function of its library for
    // (`realizeValue`) reads these itself
    of::<kinds::LeanEnvironment>(3, environment_parts, ENVIRONMENTS),
    of::<kinds::LeanEnvironment>(6, environment_parts, ENVIRONMENTS),
    of::<kinds::LeanEnvironment>(7, environment_parts, ENVIRONMENTS),
    // `synthCacheRaw?`: the type class answers of the commands above (who asks Lean's functions for them is told of there)
    of::<kinds::LeanEnvironment>(8, environment_parts, ENVIRONMENTS),
    // `source` and `positions`
    of::<lean_types::lean::data::position::kinds::FileMap>(0, file_map, FILE_MAPS)
        .that_holds(is_a_files_text),
    of::<lean_types::lean::data::position::kinds::FileMap>(1, file_map, FILE_MAPS)
        .that_holds(are_positions),
    // `inputString` and `endPos`: a parser has the whole text beside its file map
    of::<lean_types::lean::parser::types::kinds::InputContext>(0, input_context, INPUTS)
        .that_holds(is_a_files_text),
    of::<lean_types::lean::parser::types::kinds::InputContext>(3, input_context, INPUTS),
    // Where a syntax stands (what's before and behind it is a piece of the text, looked at by the piece's own fields)
    of_source_info(ORIGINAL, 1, ORIGINALS),
    of_source_info(ORIGINAL, 3, ORIGINALS),
    of_source_info(SYNTHETIC, 0, ANY),
    of_source_info(SYNTHETIC, 1, ANY),
    // What the pretty printer tags its output with: where the syntax that it was given stands
    Field {
        shape: TAG,
        field: 0,
        known_by: ANY,
        holds: anything,
        tells_of_moves: true,
        before_read: Notes::OfObject(tagged_format),
    },
    // `str`, which is the whole text, `startPos` and `stopPos`
    of::<lean_types::init::prelude::kinds::SubstringRaw>(0, whole_text, PIECES)
        .that_holds(is_a_files_text),
    of::<lean_types::init::prelude::kinds::SubstringRaw>(1, piece_of_text, PIECES),
    of::<lean_types::init::prelude::kinds::SubstringRaw>(2, piece_of_text, PIECES),
    // `pos`: where a parser is, and where the command begins (`cmdPos`)
    of::<lean_types::lean::parser::types::kinds::ParserState>(2, parser_state, PARSER_STATES),
    noted::<lean_types::lean::elab::command::kinds::Context>(
        3,
        Notes::OfValue(command_pos),
        COMMANDS,
    )
    .but_not_of_moves(),
    // `pos` and `endPos`: a message's, and a declaration's
    of::<lean_types::lean::message::kinds::BaseMessage<Obj>>(1, message, MESSAGES),
    of::<lean_types::lean::message::kinds::BaseMessage<Obj>>(2, message, MESSAGES),
    of::<lean_types::lean::data::declaration_range::kinds::DeclarationRange>(
        0,
        declaration_range,
        RANGES,
    ),
    of::<lean_types::lean::data::declaration_range::kinds::DeclarationRange>(
        2,
        declaration_range,
        RANGES,
    ),
    // `props`: what a widget is given, a suggestion's range among it
    of::<lean_types::lean::widget::types::kinds::WidgetInstance>(1, widget, WIDGETS),
    // `savedPos?`: where a parser noted that it was
    of::<lean_types::lean::parser::types::kinds::CacheableParserContext>(
        2,
        parser_context,
        PARSER_CONTEXTS,
    ),
    // `startPos` and `stopPos`: the token that a parser read last
    of::<lean_types::lean::parser::types::kinds::TokenCacheEntry>(0, token, TOKENS),
    of::<lean_types::lean::parser::types::kinds::TokenCacheEntry>(1, token, TOKENS),
    // `pos` and `newPos`: from where to where a parser that keeps its answers read
    of::<lean_types::lean::parser::types::kinds::ParserCacheKey>(2, kept_question, KEPT_QUESTIONS),
    of::<lean_types::lean::parser::types::kinds::ParserCacheEntry>(2, kept_answer, KEPT_ANSWERS),
    // `recoveredErrors`: each with its byte
    of::<lean_types::lean::parser::types::kinds::ParserState>(5, recovered_errors, PARSER_STATES),
    // `i` of `Name.num p i`: a fresh name's number
    Field {
        shape: NUMBERED,
        field: 1,
        known_by: NUMBERS,
        holds: anything,
        tells_of_moves: false,
        before_read: Notes::OfValue(number_of_a_name),
    },
    // `reportingRange`: where the editor shows that a task still runs
    of::<lean_types::lean::language::basic::kinds::SnapshotTask<Obj>>(1, snapshot_task, SNAPSHOTS),
    // `trees`: what the command says of each term and tactic
    noted::<lean_types::lean::elab::info_tree::types::kinds::InfoState>(
        2,
        Notes::OfValue(info_trees),
        INFO_STATES,
    ),
    // `usedQuotCtxts` of a command's state: which of them the commands above have taken
    noted::<lean_types::lean::elab::command::kinds::State>(
        3,
        Notes::OfValue(contexts_of_those_above),
        COMMAND_STATES,
    )
    .but_not_of_moves(),
    // `data`: a term's metadata, a syntax or a recursive call's byte in it
    Field {
        shape: METADATA,
        field: 0,
        known_by: ANY,
        holds: anything,
        tells_of_moves: true,
        before_read: Notes::OfObject(metadata),
    },
    // `prevLinterStates`: what the linters of the commands above hand on
    noted::<lean_types::lean::elab::command::kinds::State>(
        11,
        Notes::OfValue(linter_states),
        STATES,
    )
    .but_not_of_moves(),
];

/// An extension's state may be read from the array, and nothing says which one a command read.
fn kernel_environment_states(o: &Obj) {
    if slean_record::active() && crate::env::environment::is_kernel_env(o) {
        slean_record::record(slean_record::Read::Volatile, 0);
    }
}

/// (Imported entries only, which no edit of the file changes.)
fn never_changes(_: &Obj) {}

fn make_states(states: &Obj, _: Option<&Obj>) {
    pack_read::build_in_states(states);
    if asked::on() && pack_read::can_be_states(states) {
        asked::everything("the states of all extensions");
    }
}

/// The states that `exts?` has are a task's, which are there once the constant is elaborated. Until then only the object says whether it's
/// a constant's; and where nobody may look at that, it may be.
fn make_states_of_a_task(exts: &Obj, o: Option<&Obj>) {
    let some = exts.ctor().filter(|c| c.has_shape(1, 0));
    let Some(task) = some.map(|c| c.field(0)).filter(|t| is_task(t)) else {
        return;
    };
    match LTask::<Obj>::cast_ref(task).try_get() {
        Some(states) => make_states(states, None),
        None if o.is_none_or(is_async_const) => {
            pack_read::build_all();
            asked::everything("the states of all extensions");
        }
        None => {}
    }
}

fn make_module_entries(entries: &Obj, _: Option<&Obj>) {
    pack_read::build_module_entries(entries);
}

/// (One that waits is held by those that wait, too. So whoever reads a field of it can look at it.)
fn make_map(_: &Obj, o: Option<&Obj>) {
    o.into_iter().for_each(lean_obj::later::made);
}

fn is_task(o: &Obj) -> bool {
    o.tag() == Some(LeanTask)
}

/// What Lean counts in the environment (`slean-reuse`'s `left`): a declaration more or less moves nearly all of it,
/// and Lean's own code asks only whether an instance that was found once can be given again. So no edit is told by it, and a program that
/// asks is elaborated again after each.
fn kernel_environment_counts(o: &Obj) {
    if slean_record::active() && crate::env::environment::is_kernel_env(o) {
        read_of_the_file(Reads::Unseen);
    }
}

/// (Whoever makes another environment of it by himself reads at least three of these four.)
fn environment_counts(o: &Obj) {
    if slean_record::active() && crate::env::environment::is_env(o) {
        read_of_the_file(Reads::Unseen);
        slean_record::record(slean_record::Read::Whole, 0);
    }
}

/// Lean's own code goes through ports, which record what they read there by its name. Who loads the whole of it sees everything in it.
fn environment_parts(o: &Obj) {
    if slean_record::active() && crate::env::environment::is_env(o) {
        read_of_the_file(Reads::Unseen);
    }
}

/// Whether `o`, which has the shape, is a constant elaborated beside the file's commands: its info's signature and value are tasks, and so
/// are the constants that it had elaborated.
fn is_async_const(o: &Obj) -> bool {
    let c = o.ctor().filter(|c| is_task(c.field(2)));
    let info = c.and_then(|c| c.field(0).ctor());
    info.is_some_and(|i| i.has_shape(3, 1) && is_task(i.field(1)) && is_task(i.field(2)))
}

fn async_const_states(o: &Obj) {
    if slean_record::active() && is_async_const(o) {
        slean_record::record(slean_record::Read::Volatile, 0);
    }
}

/// What an `InfoState` has behind two maps, a persistent array: the trees. (Whoever changes them takes them out of it.)
fn info_trees(trees: &Obj) {
    let is_one =
        || trees.is_exactly(0, 4, 8) && trees.ctor().is_some_and(|c| c.field(1).is_array());
    if slean_record::active() && is_one() {
        looked_at_info_trees();
    }
}

/// The quotation contexts that the commands above and this one have taken: nobody knows by what these are others after an edit, for each goes by its command's text.
fn contexts_of_those_above(contexts: &Obj) {
    let is_one = || {
        let root = contexts.ctor().filter(|c| c.has_shape(5, 0));
        root.is_some_and(|c| is_number(c.field(0)) && is_a_name(c.field(1)))
    };
    if slean_record::active() && is_one() {
        slean_record::record(slean_record::Read::Volatile, 0);
    }
}

/// Whoever is recorded has looked at the command's info trees.
pub(crate) fn looked_at_info_trees() {
    if slean_record::active() {
        slean_record::record(slean_record::Read::InfoTrees, 0);
    }
}

/// `prevLinterStates` of a `Command.State`: a task, where there is one.
fn linter_states(its: &Obj) {
    let is = its.is_exactly(1, 1, 0) && its.ctor().is_some_and(|c| is_task(c.field(0)));
    if is && slean_record::active() {
        slean_record::record(slean_record::Read::LinterStates, 0);
    }
}

/// Every constant is there to be read, its proof too.
fn kernel_environment_constants(o: &Obj) {
    if slean_record::active() && crate::env::environment::is_kernel_env(o) {
        slean_record::record_consts(ConstPart::Body);
    }
}

/// A file map is two fields, a string and an array, which is many structures' shape: one whose positions
/// begin with 0 counts, and where that is another's, a command is elaborated again for nothing. The file's
/// text is what an edit changes first of all (spec 043 FR23).
pub(crate) fn is_file_map(o: &Obj) -> bool {
    o.ctor().is_some_and(|c| {
        o.is_exactly(0, 2, 0) && c.field(0).is_string() && are_positions(c.field(1))
    })
}

/// Whether `o` can be where a file's lines begin: an array that begins with 0.
fn are_positions(o: &Obj) -> bool {
    let first = || LArray::<Obj>::cast_ref(o).as_slice().first();
    o.is_array() && first().is_some_and(|p| p.unbox() == Some(0))
}

/// The texts of files whose commands' reads a session records, of those that no mark says it of ([`LString::is_a_files`]).
#[derive(Default)]
struct Unmarked {
    /// Persistent ones, by their addresses: of a program that runs Lean's frontend on a text of its own.
    known: FxHashSet<usize>,
    /// Whether a snapshot was loaded, whose syntaxes have a text that nobody has looked for: any one can be the file's then.
    any: bool,
}

static UNMARKED: lean_obj::session::SessionLocal<RwLock<Unmarked>> =
    lean_obj::session::SessionLocal::new();

/// The file's text is `text`, whose commands are about to be parsed or elaborated: there's one of each version, which its commands' syntaxes have, and what
/// they leave for others.
pub fn a_files_text(text: &LString) {
    if slean_record::recording_enabled() && !text.is_a_files() {
        there_is_one(|texts| _ = texts.known.insert(text.as_obj().addr()));
    }
}

/// The commands of a loaded snapshot are there from now on.
pub fn loaded_a_snapshot() {
    there_is_one(|texts| texts.any = true);
}

/// There's a text without a mark, as `f` notes.
fn there_is_one(f: impl FnOnce(&mut Unmarked)) {
    let texts = UNMARKED.get();
    f(&mut texts.write().unwrap_or_else(|e| e.into_inner()));
    LString::any_may_be_a_files();
}

/// Whether the string `o` can be a file's text.
fn is_a_files_text(o: &Obj) -> bool {
    let is_known = || {
        UNMARKED.with(|texts| {
            let texts = texts.read().unwrap_or_else(|e| e.into_inner());
            texts.any || texts.known.contains(&o.addr())
        })
    };
    slean_record::active()
        && o.is_string()
        && (LString::cast_ref(o).is_marked_as_a_files() || is_known())
}

fn file_map(o: &Obj) {
    if is_file_map(o) {
        read_of_the_file(Reads::File);
    }
}

/// A parser's context is the text, the file's name, its file map and where the text ends. Its
/// shape alone isn't rare, so the file map beside the text is what tells it: an ordinary parser
/// combinator reads neither field itself, and a custom parser that does has read the file.
fn input_context(o: &Obj) {
    let is = o.ctor().is_some_and(|c| {
        c.field(0).is_string() && c.field(1).is_string() && is_file_map(c.field(2))
    });
    if is {
        read_of_the_file(Reads::File);
    }
}

/// A place in a text by its byte, a number (`String.Pos.Raw`): none that a file has needs an object of its own.
fn is_byte(o: &Obj) -> bool {
    o.is_scalar()
}

/// Whether `o` is a piece of a text (`Substring.Raw`): the whole of it, and two places in it. Another structure of a text and
/// two numbers counts as one, too.
pub(crate) fn is_piece_of_text(o: &Obj) -> bool {
    o.tag() == Some(0)
        && o.ctor().is_some_and(|c| match c.fields() {
            [text, start, stop] => text.is_string() && is_byte(start) && is_byte(stop),
            _ => false,
        })
}

/// Whether `o` is a piece of a longer text. (A name's whole text as a piece, which `mkIdent` makes, is nobody's part.)
pub(crate) fn is_part_of_a_text(o: &Obj) -> bool {
    is_piece_of_text(o)
        && o.ctor().is_some_and(|c| {
            let len = lean_obj::LString::cast_ref(c.field(0)).as_str().len();
            c.field(1).unbox() != Some(0) || c.field(2).unbox() != Some(len)
        })
}

/// Whether `o` says where in the file something stands (`SourceInfo`, but for `none`).
pub(crate) fn is_place_of_syntax(o: &Obj) -> bool {
    o.ctor().is_some_and(|c| match (c.tag(), c.fields()) {
        (0, [before, start, behind, end]) => {
            is_piece_of_text(before) && is_byte(start) && is_piece_of_text(behind) && is_byte(end)
        }
        (1, [start, end]) => c.scalar_size() > 0 && is_byte(start) && is_byte(end),
        _ => false,
    })
}

/// Whether `o`, which says where something stands, is what the parser made of it, with what stands before and behind it.
pub(crate) fn is_original(o: &Obj) -> bool {
    o.ctor().is_some_and(|c| c.fields().len() == 4)
}

/// Whether `o` is a tagged format (`Format.tag n f`). (`MessageData.compose` has its constructor's number, and no number in it.)
pub(crate) fn is_tagged_format(o: &Obj) -> bool {
    o.ctor().is_some_and(|c| match c.fields() {
        [tag, tagged] => {
            c.tag() == TAG.constructor
                && is_number(tag)
                && (tagged.is_scalar() || tagged.tag().is_some_and(|t| t <= TAG.constructor))
        }
        _ => false,
    })
}

fn tagged_format(o: &Obj) {
    if is_tagged_format(o) {
        read_of_the_file(Reads::Place);
    }
}

fn source_info(o: &Obj) {
    if is_place_of_syntax(o) {
        read_of_the_file(Reads::Place);
    }
}

/// Whether `o` is a piece of a file's text. (A piece of any other says nothing of where something stands in the file: `String.Slice` has the
/// same shape, and a program cuts up names with it.)
fn is_piece_of_a_file(o: &Obj) -> bool {
    is_piece_of_text(o) && o.ctor().is_some_and(|c| is_a_files_text(c.field(0)))
}

/// Whoever takes the text of a piece can read all of it, not only the piece.
fn whole_text(o: &Obj) {
    if is_piece_of_a_file(o) {
        read_of_the_file(Reads::File);
    }
}

fn piece_of_text(o: &Obj) {
    if is_piece_of_a_file(o) {
        read_of_the_file(Reads::Place);
    }
}

/// A name that isn't the anonymous one, by its form.
fn is_a_name(o: &Obj) -> bool {
    [1, 2].iter().any(|of| o.is_exactly(*of, 2, 8))
}

/// A number, of any size.
fn is_number(o: &Obj) -> bool {
    o.is_scalar() || o.tag() == Some(slean_rt::lean::LeanMPZ as u8)
}

/// A line and a column (`Position`), which a program can make of any numbers.
fn is_line_and_column(o: &Obj) -> bool {
    let two = |c: &[Obj]| matches!(c, [line, column] if is_number(line) && is_number(column));
    o.ctor().is_some_and(|c| c.tag() == 0 && two(c.fields()))
}

/// `BaseMessage`: the file's name, where it stands, where that ends if it's known, its caption, and what it says.
pub(crate) fn is_message(o: &Obj) -> bool {
    o.ctor().is_some_and(|c| match c.fields() {
        [file, start, _, caption, _] => {
            c.has_shape(5, 3)
                && file.is_string()
                && is_line_and_column(start)
                && caption.is_string()
        }
        _ => false,
    })
}

/// `DeclarationRange`: two places, each with its column in UTF-16 beside it.
pub(crate) fn is_declaration_range(o: &Obj) -> bool {
    o.ctor().is_some_and(|c| match c.fields() {
        [start, column, end, end_column] => {
            is_line_and_column(start)
                && is_number(column)
                && is_line_and_column(end)
                && is_number(end_column)
        }
        _ => false,
    })
}

/// The first line and the last of `o`, a declaration's range, if it is one, counted from 1.
pub(crate) fn lines_of_range(o: &Obj) -> Option<(u64, u64)> {
    let line = |at: &Obj| Nat::cast_ref(at.ctor()?.field(0)).to_u64();
    let range = o.ctor().filter(|_| is_declaration_range(o))?;
    Some((line(range.field(0))?, line(range.field(2))?))
}

/// Whether `o` is a name.
fn is_name(o: &Obj) -> bool {
    let mut at = o;
    while let Some(c) = at.ctor() {
        match (c.tag(), c.fields()) {
            (1, [above, last]) if last.is_string() => at = above,
            (2, [above, last]) if is_number(last) => at = above,
            _ => return false,
        }
    }
    at.unbox() == Some(0)
}

/// Whether `o` can be a syntax: a node, an atom, an identifier, or `missing`.
fn is_syntax(o: &Obj) -> bool {
    let nodes =
        |c: lean_obj::Ctor<'_>| matches!((c.tag(), c.fields().len()), (1, 3) | (2, 2) | (3, 4));
    o.unbox() == Some(0) || o.ctor().is_some_and(nodes)
}

/// How a widget's properties say where something stands in the file, if `o` is a widget (`WidgetInstance`: its module's name, a
/// function that gives them, the hash of its code): Lean's suggestions by their range's lines, a named error not at all, and
/// anybody else's in a way that nobody knows.
pub(crate) fn place_in_widget(o: &Obj) -> Option<Reads> {
    use crate::meta::hint::{TEXT_INSERTION_WIDGET, TRY_THIS_DIFF_WIDGET};
    use lean_types::lean::widget::types::{Module, ModuleApi as _};
    let is_function = |o: &Obj| o.tag() == Some(slean_rt::lean::LeanClosure as u8);
    let code = o.ctor().and_then(|c| match c.fields() {
        [id, props] if c.tag() == 0 && c.has_shape(2, 8) && is_name(id) && is_function(props) => {
            Some(c.u64(0))
        }
        _ => None,
    })?;
    let runs = |w: &Obj| Module::cast_ref(w).javascript_hash();
    let suggestions = [TEXT_INSERTION_WIDGET.get(), TRY_THIS_DIFF_WIDGET.get()].map(runs);
    let named_error = runs(&crate::env::log::lean_consts::c_l_lean_errordescriptionwidget());
    match code {
        _ if suggestions.contains(&code) => Some(Reads::Line),
        _ if code == named_error => None,
        _ => Some(Reads::Place),
    }
}

/// How `o` says where something stands in the file, if it is a value with its type's name (`Dynamic`), as an info tree's node of
/// its own kind has it.
pub(crate) fn place_in_dynamic(o: &Obj) -> Option<Reads> {
    let name = o.ctor().and_then(|c| match c.fields() {
        [name, _] if c.tag() == 0 && !name.is_scalar() && is_name(name) => Some(name),
        _ => None,
    })?;
    slean_init::system::init::dynamic::place_in(lean_types::init::prelude::Name::cast_ref(name))
}

fn widget(o: &Obj) {
    if let Some(place) = place_in_widget(o) {
        read_of_the_file(place);
    }
}

/// `CacheableParserContext`: a precedence, a depth, the byte that a parser noted, if one did, and the tokens it doesn't take.
fn parser_context(o: &Obj) {
    let is = o.ctor().is_some_and(|c| match c.fields() {
        [precedence, depth, noted, forbidden] => {
            let noted = noted
                .ctor()
                .is_some_and(|c| matches!(c.fields(), [at] if is_byte(at)));
            noted && is_number(precedence) && is_number(depth) && forbidden.is_array()
        }
        _ => false,
    });
    if is {
        read_of_the_file(Reads::Place);
    }
}

/// `TokenCacheEntry`: where a token begins and ends, and the token. (With no token it's what a parser begins with, and looks like a
/// macro's state, `Macro.State`, a number and two empty lists.)
fn token(o: &Obj) {
    let is = o.ctor().is_some_and(|c| match c.fields() {
        [start, end, token] => {
            is_byte(start) && is_byte(end) && !token.is_scalar() && is_syntax(token)
        }
        _ => false,
    });
    if is {
        read_of_the_file(Reads::Place);
    }
}

/// `ParserCacheKey`: a parser's context, its name, and the byte that it began at.
fn kept_question(o: &Obj) {
    let is = o.ctor().is_some_and(|c| match c.fields() {
        [context, name, at] => {
            let of_context = context.ctor().is_some_and(|c| c.has_shape(4, 1));
            of_context && is_name(name) && is_byte(at)
        }
        _ => false,
    });
    if is {
        read_of_the_file(Reads::Place);
    }
}

/// `ParserCacheEntry`: a syntax, a precedence, the byte behind it, and an error, if there was one.
fn kept_answer(o: &Obj) {
    let is = o.ctor().is_some_and(|c| match c.fields() {
        [stx, precedence, at, error] => {
            let an_error = |c: lean_obj::Ctor<'_>| c.fields().len() == 1;
            let error = error.unbox() == Some(0) || error.ctor().is_some_and(an_error);
            is_syntax(stx) && is_number(precedence) && is_byte(at) && error
        }
        _ => false,
    });
    if is {
        read_of_the_file(Reads::Place);
    }
}

/// `SnapshotTask`: a syntax, if it has one, the range, what cancels it, and the task.
fn snapshot_task(o: &Obj) {
    let is = o.ctor().is_some_and(|c| match c.fields() {
        [_, range, _, task] => {
            let has_one = range.ctor().is_some_and(|c| c.fields().len() == 1);
            has_one && task.tag() == Some(slean_rt::lean::LeanTask as u8)
        }
        _ => false,
    });
    if is {
        read_of_the_file(Reads::Place);
    }
}

/// Whether the term `o` has where something stands in the file in its metadata: a syntax, or the byte of a recursive call, which
/// Lean's elaborator notes there (`mkRecAppWithSyntax`).
fn metadata(o: &Obj) {
    use lean_types::lean::expr::{Expr, ExprView};
    let has = o.downcast::<lean_types::lean::expr::kinds::Expr>().is_some_and(|e| {
        matches!(Expr::cast_ref(e.as_obj()).view(), ExprView::Mdata { data_0, .. } if holds_a_place(data_0))
    });
    if has {
        read_of_the_file(Reads::Place);
    }
}

/// Whether a term's metadata `data` has a place in the file ([`metadata`]).
pub(crate) fn holds_a_place(data: &lean_types::lean::data::kv_map::KVMap) -> bool {
    crate::data::data::kv_map::holds_a_syntax(data)
        || crate::elab::rec_app_syntax::mdata_is_rec_app(data)
}

/// `i` of `Name.num p i`: spec 043 FR38, if it can be one that the command's fresh names have. (Another name's number that's as high counts for one: the hash that a macro
/// scope has in it. Nobody can look at the name itself here.)
fn number_of_a_name(i: &Obj) {
    if is_number(i)
        && let Some(first) = slean_base::numbers::from()
        && Nat::cast_ref(i).to_u64().is_none_or(|i| i >= first)
    {
        slean_base::numbers::shows();
    }
}

fn message(o: &Obj) {
    if is_message(o) {
        read_of_the_file(Reads::Line);
    }
}

fn declaration_range(o: &Obj) {
    if is_declaration_range(o) {
        read_of_the_file(Reads::Line);
    }
}

/// The errors that a parser recovered from, if `o` is its state (`ParserState`): the syntax parsed so far, a precedence, the byte,
/// a cache, an error, and those.
fn errors_of_parser(o: &Obj) -> Option<&Obj> {
    o.ctor().and_then(|c| match c.fields() {
        [stack, precedence, at, _, _, recovered] => {
            let is = stack
                .ctor()
                .is_some_and(|s| stack.is_exactly(0, 2, 0) && s.field(0).is_array())
                && is_number(precedence)
                && is_byte(at)
                && recovered.is_array();
            is.then_some(recovered)
        }
        _ => None,
    })
}

fn parser_state(o: &Obj) {
    if errors_of_parser(o).is_some() {
        read_of_the_file(Reads::Place);
    }
}

fn recovered_errors(o: &Obj) {
    if errors_of_parser(o).is_some_and(|errors| !LArray::<Obj>::cast_ref(errors).is_empty()) {
        read_of_the_file(Reads::Place);
    }
}

/// `cmdPos` of a `Command.Context`: the byte that the command begins at. (Not 0: nothing but the file's first command begins there, and that one is elaborated again
/// below each edit that moves it. A scope, `Scope`, has the shape of such a context, and in this place its list of what's open: an empty one is 0, too, and no place.)
fn command_pos(at: &Obj) {
    if is_byte(at) && at.unbox() != Some(0) {
        read_of_the_file(Reads::Place);
    }
}

/// Lean code has read something of the file being elaborated (spec 043 FR23, FR30), by a load of its own or through one of Lean's
/// functions, which slean has in Rust and whose reads no load tells of: those say so in their `#[lean_export]` (`reads = ..`),
/// and their C entries tell. slean's own calls of them don't: elaboration itself asks where a message goes, and
/// counting that would have every command elaborated again.
pub(crate) fn read_of_the_file(what: Reads) {
    if slean_record::active() {
        let read = match what {
            Reads::File | Reads::Unseen => slean_record::Read::Volatile,
            Reads::Place => slean_record::Read::Byte,
            Reads::Line => slean_record::Read::Position,
            // (told by itself: nothing of the file)
            Reads::Ended => return,
        };
        slean_record::record(read, 0);
    }
}

/// Lean code has one of Lean's functions make lines and columns of `places` by `map` (spec 043 FR35). Those of the command's own bytes
/// are other ones only where lines above it came or went; those of any other place, or by another map than the file's, may be anything.
pub(crate) fn lines_of(map: &FileMap, places: &[&PosRaw]) {
    read_of_the_file(match are_own(map, places) {
        true => Reads::Line,
        false => Reads::File,
    });
}

/// The same of a function that makes a declaration's range of them. Who reads that one's lines is told by its fields, and where it's kept with the declaration it
/// moves with an edit ([`look_at_range`](crate::reuse::kept::look_at_range)): so one of the command's own bytes says nothing yet.
pub(crate) fn range_of(map: &FileMap, places: &[&PosRaw]) {
    if !are_own(map, places) {
        read_of_the_file(Reads::File);
    }
}

/// Whether `places` are bytes of the command being elaborated, and `map` the very map of its file.
fn are_own(map: &FileMap, places: &[&PosRaw]) -> bool {
    slean_record::active()
        && slean_record::own_place().is_some_and(|own| {
            let within = |at: &&PosRaw| {
                let at = at.byte_idx().to_u64();
                at.is_some_and(|at| own.bytes.0 <= at && at <= own.bytes.1)
            };
            own.map == map.as_obj().addr() && places.iter().all(within)
        })
}

/// The command being elaborated writes the line that it stands on into what it declares, or into an extension's state that no
/// edit moves with it (spec 043 FR24). Its columns stay as they are where only lines above it change.
pub(crate) fn wrote_its_line() {
    read_of_the_file(Reads::Line);
}

/// The command being elaborated makes a `sorry` that knows its lines (spec 043 FR24).
pub(crate) fn labeled_a_sorry() {
    if slean_record::active() {
        slean_record::record(slean_record::Read::Label, 0);
    }
}

/// Lean code is about to read the field `number` ([`watched`]) of `o`, which has its structure's shape and what that is known by; or, for `None`, of
/// an object that may have lost some of its parts, so that nobody can say if it's one. The field holds `value`, which is whole in either
/// case ([`Notes`]).
pub fn before_read(number: u32, o: Option<&Obj>, value: &Obj) {
    if let Some((_, make)) = ALWAYS.get(number as usize) {
        make(value, o);
    }
    let field = field_at(number);
    match (field.before_read, o) {
        (Notes::OfValue(note), _) => note(value),
        (Notes::OfObject(note) | Notes::OfImports(note), Some(o)) => note(o),
        (Notes::OfObject(_), None) if (field.holds)(value) => read_of_the_file(Reads::Unseen),
        (Notes::OfObject(_) | Notes::OfImports(_), None) => {}
    }
}

/// The field with the number `number` ([`watched`]).
fn field_at(number: u32) -> &'static Field {
    let n = number as usize;
    let always = ALWAYS.get(n).map(|(field, _)| field);
    always.unwrap_or_else(|| {
        let n = n - ALWAYS.len();
        let recording = RECORDING.get(n);
        recording.unwrap_or_else(|| &ASKED[n - RECORDING.len()])
    })
}

/// Who is told of a field.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum For {
    /// Every process.
    All,
    /// One that records what commands read.
    Recording,
    /// One that writes down what its runs ask (spec 043 FR34).
    Asked,
}

/// Each of the fields that `whom` is told of: its number, its position, the shape of its structure and what that is
/// known by. What the interpreter's crate has slean-ir watch.
pub fn watched(whom: For) -> impl Iterator<Item = (u32, u32, Shape, &'static [Held])> {
    let always = ALWAYS.iter().map(|(field, _)| (For::All, field));
    let recording = RECORDING.iter().map(|field| (For::Recording, field));
    let asked = ASKED.iter().map(|field| (For::Asked, field));
    let all = (0..).zip(always.chain(recording).chain(asked));
    let these = all.filter(move |(_, (of, _))| *of == whom);
    these.map(|(n, (_, f))| (n, f.field, f.shape, f.known_by))
}

/// Whether a read of the field `number` ([`watched`]) is told of whose value only moves to a copy of the structure ([`Field::but_not_of_moves`]).
pub fn tells_of_moves(number: u32) -> bool {
    field_at(number).tells_of_moves
}

/// The fields told of besides in a process that writes down what its runs ask (spec 043 FR34). Each is told of by the value that's read, which is all that
/// anybody learns there: nothing in an object says of which type it is, and a structure of a user's can have as many fields as one of Lean's.
pub static ASKED: [Field; 13] = [
    // what the merged trees of the imports have at a node, and what's below it
    of_a_tree(1, Notes::OfImports(of_a_node)),
    of_a_tree(2, Notes::OfValue(all_below)),
    // `constants` and `importedExtraConsts`
    noted::<kinds::KernelEnvironment>(0, Notes::OfValue(given_constants), KERNEL_ENVIRONMENTS),
    noted::<kinds::KernelEnvironment>(2, Notes::OfValue(given_a_tree), KERNEL_ENVIRONMENTS),
    // `constNames`, `constants`, `extraConstNames`, `entries` and the two trees of a module's data
    noted::<kinds::ModuleData>(1, Notes::OfValue(all_of_a_module), DATA),
    noted::<kinds::ModuleData>(2, Notes::OfValue(all_of_a_module), DATA),
    noted::<kinds::ModuleData>(3, Notes::OfValue(all_of_a_module), DATA),
    noted::<kinds::ModuleData>(4, Notes::OfValue(all_of_a_module), DATA),
    noted::<kinds::ModuleData>(5, Notes::OfValue(all_of_a_module), DATA),
    noted::<kinds::ModuleData>(6, Notes::OfValue(all_of_a_module), DATA),
    // `regions` of an environment's header, each with the size of a module's file
    noted::<kinds::EnvironmentHeader>(2, Notes::OfValue(files_of_modules), HEADERS),
    // `value`, the proof
    noted::<lean_types::lean::declaration::kinds::TheoremVal>(
        1,
        Notes::OfImports(proof_of_a_theorem),
        THEOREMS,
    ),
    // `initHeartbeats`: the process's count when the command began, and an import that has more takes more
    noted::<lean_types::lean::core_m::kinds::Cold>(6, Notes::OfValue(asked::count_read), COUNTS)
        .but_not_of_moves(),
];

/// A program reads the second field of a structure of three: `value`, if it's a theorem's data, which begins with a name in its first.
fn proof_of_a_theorem(data: &Obj) {
    use lean_types::lean::declaration::{
        ConstantValApi as _, TheoremProof as _, TheoremValApi as _, kinds,
    };
    if let Some(data) = data.downcast::<kinds::TheoremVal>()
        && let Some(its) = (data.to_constant_val().as_obj()).downcast::<kinds::ConstantVal>()
        && crate::env::environment::is_name(its.name().as_obj())
    {
        data.is_looked_into();
    }
}

/// A program reads what's below a node of the merged trees (`ImportedTree.lazy`), which nobody makes but an import, or who has merged modules' trees himself: it goes through the constants by its own
/// code. All of them hang below the root, so whoever reads that has asked for every one.
fn all_below(children: &Obj) {
    if children.tag() == Some(LeanThunk) {
        asked::everything("a program went through all constants");
    }
}

/// A program reads what such a `node` has itself: at the root the constant of the name without parts, if there's one. (What it reads can be a number or a pair, which says nothing. The node is known by what's below it.)
fn of_a_node(node: &Obj) {
    if let Some(node) = node.ctor_of(LAZY.constructor, LAZY.objects, 0) {
        all_below(node.field(2));
    }
}

/// A program reads `constants`: it's given what the imports have in it.
fn given_constants(constants: &Obj) {
    use lean_types::lean::const_map::{ConstMapApi as _, kinds::ConstMap};
    if let Some(constants) = constants.downcast::<ConstMap>() {
        given_a_tree(constants.map1().as_obj());
    }
}

/// A program is given `imported`, if that's what an environment has of its imports' constants, or of the names that the compiler made there (`ImportedConsts`). It looks a name up by functions that
/// say so themselves (`slean-frontend`'s `const_cache.rs`), or goes through all by its own code from the root on, which is watched ([`all_below`]). But where a single module has any, as what others see of the
/// imports can be, the root is that module's own tree (`ImportedTree.mod`), and nothing tells that from other objects: so the program counts as one that goes through it.
pub(crate) fn given_a_tree(imported: &Obj) {
    use lean_types::lean::const_trie::{ImportedConstsApi as _, kinds::ImportedConsts};
    if asked::on()
        && let Some(imported) = imported.downcast::<ImportedConsts<Obj>>()
        && let Some(root) = imported.tree().as_obj().ctor_of(0, 2, 0)
        && is_number(root.field(0))
        && let Some(tree) = root.field(1).ctor()
        && tree
            .fields()
            .first()
            .is_some_and(|key| key.unbox() == Some(0))
    {
        asked::everything("all constants, which one module has");
    }
}

/// A program reads `regions`: an array of modules' files. One without any isn't the imports', for the same reason, or is that of what others see of them, which
/// never has any.
fn files_of_modules(regions: &Obj) {
    use lean_types::lean::compacted_region::kinds::CompactedRegion;
    let first = regions.is_array().then(|| LArray::<Obj>::cast_ref(regions));
    let first = first.and_then(|regions| regions.iter().next());
    if first.is_some_and(|region| region.downcast::<CompactedRegion>().is_some()) {
        asked::everything("how large the modules' files are");
    }
}

/// What an import has of a module is never freed: it lies in the region of the module's file, or was built of its pack for the process
/// (`pack_read.rs`: `keep_parts`). So an array that can go is a program's own, in a structure of the same shape or in the data of the module
/// that's being made. (Where one asked this of the structure instead, nobody could tell it from an import's once it may have lost a part.) So is `some` of a tree.
fn all_of_a_module(its: &Obj) {
    let is_some_tree = || its.ctor_of(1, 1, 0).is_some();
    if (its.is_array() || is_some_tree()) && lean_obj::Persistent::of(its).is_some() {
        asked::everything("all of a module's data");
    }
}

/// Has the interpreter and just-in-time code tell of [`ASKED`] too, as [`WATCH_RECORDING`].
static WATCH_ASKED: crate::sync::OnceLock<fn()> = crate::sync::OnceLock::new();

pub fn set_watch_asked(f: fn()) {
    let _ = WATCH_ASKED.set(f);
    if asked::on() {
        f();
    }
}

/// This process writes down what its runs ask: before it compiles any code.
pub fn watch_asked() {
    asked::begin();
    slean_rt::observe::set_asked(slean_rt::observe::Asked {
        outside: asked::outside,
        counted: asked::counted,
        count: asked::count_taken,
        proof: asked::proof_of,
        races: asked::races,
    });
    if let Some(f) = WATCH_ASKED.get() {
        f();
    }
}

/// Has the interpreter and just-in-time code tell of [`RECORDING`] too: set by the interpreter's crate,
/// which this one does not depend on.
static WATCH_RECORDING: crate::sync::OnceLock<fn()> = crate::sync::OnceLock::new();

/// Whether the process records what commands read ([`watch_recording`]).
static RECORDS: AtomicBool = AtomicBool::new(false);

pub fn set_watch_recording(f: fn()) {
    let _ = WATCH_RECORDING.set(f);
    // (`SLEAN_LOG=record` has the process record before the interpreter is there)
    if RECORDS.load(SeqCst) {
        f();
    }
}

/// Before a process records its first read, and before it compiles any code.
pub(crate) fn watch_recording() {
    RECORDS.store(true, SeqCst);
    if let Some(f) = WATCH_RECORDING.get() {
        f();
    }
}
