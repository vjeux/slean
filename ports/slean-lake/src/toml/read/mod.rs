//! spec 031 FR113: Lake's TOML loader (`Lake.Toml.loadToml`, `src/lake/Lake/Toml/Load.lean`) in
//! native Rust: Lake's grammar ([`grammar`], `Lake/Toml/Grammar.lean` and `ParserUtil.lean` on Lean's
//! parser framework) and elaboration ([`elab`], `Lake/Toml/Elab/`), with no Lean parser and no Lean
//! environment. The result is the table Lake's loader returns (`Lake.Toml.Table`: values, keys,
//! order, indices), or the messages it returns: one parse error, or every elaboration error, at
//! Lake's positions with Lake's text.
//!
//! A value's reference (`Value.ref`) is an atom whose source information spans the value's syntax,
//! where Lake's is the grammar's syntax tree: `getPos?` and `getTailPos?`, which every decoder and
//! message reads, are Lake's (DIFFERENCES.md: Lake reads `lakefile.toml` natively).

#![forbid(unsafe_code)]

pub mod elab;
pub mod grammar;

use elab::{Table, Value};
use grammar::Range;
use lean_obj::{LArray, LString, Nat, Obj, Value as _};
use lean_types::Option as LOption;
use lean_types::containers::OptionApi;
use lean_types::init::data::format::basic::{Format, FormatApi};
use lean_types::init::prelude::{
    Name, NameApi, PosRaw, PosRawApi, SourceInfo, SourceInfoApi, SubstringRaw, SubstringRawApi,
    Syntax, SyntaxApi,
};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::message::MessageSeverity;
use lean_types::lean::message::{BaseMessage, BaseMessageApi, MessageData, MessageLog};

/// What reading a TOML document can fail with.
#[derive(Debug, PartialEq, Eq)]
pub enum Failure {
    /// The parse error: its byte position and its text (`Parser.Error.toString`).
    Parse { pos: usize, msg: String },
    /// Every elaboration error, in order.
    Elab(Vec<elab::Error>),
}

/// The document's table, as Lake's loader elaborates it, or what it fails with.
pub fn read(input: &str) -> Result<Table, Failure> {
    let exprs = grammar::parse(input).map_err(|(pos, e)| Failure::Parse {
        pos,
        msg: e.to_string(),
    })?;
    let (table, errors) = elab::elab_toml(input, &exprs);
    if errors.is_empty() {
        Ok(table)
    } else {
        Err(Failure::Elab(errors))
    }
}

fn pos(p: usize) -> PosRaw {
    PosRaw::mk(Nat::from_u64(p as u64))
}

/// The references of one input's values: atoms spanning their syntax (the input's empty
/// substrings at either end as their leading and trailing whitespace).
struct Refs<'a> {
    input: &'a LString,
}

impl Refs<'_> {
    fn of(&self, r: Range) -> Obj {
        let empty = |p: usize| SubstringRaw::mk(self.input.clone(), pos(p), pos(p));
        let info = SourceInfo::original(empty(r.start), pos(r.start), empty(r.stop), pos(r.stop));
        Syntax::atom(info, LString::new("")).into_obj()
    }

    /// A `Lake.Toml.Value` (constructor 0 `string`, 1 `integer`, 2 `float`, 3 `boolean`, 4
    /// `dateTime`, 5 `array`, 6 `table'`).
    fn value(&self, v: &Value) -> Obj {
        let r = self.of(v.range());
        match v {
            Value::String(_, s) => Obj::new_ctor(0, [r, LString::new(s).into_obj()], 0).finish(),
            Value::Integer(_, n) => Obj::new_ctor(1, [r, n.clone().into_obj()], 0).finish(),
            Value::Float(_, f) => Obj::new_ctor(2, [r], 8).f64(0, *f).finish(),
            Value::Boolean(_, b) => Obj::new_ctor(3, [r], 1).u8(0, *b as u8).finish(),
            Value::DateTime(_, dt) => Obj::new_ctor(4, [r, dt.clone()], 0).finish(),
            Value::Array(_, vs) => {
                let xs: Vec<Obj> = vs.iter().map(|v| self.value(v)).collect();
                Obj::new_ctor(5, [r, LArray::from_vec(xs).into_obj()], 0).finish()
            }
            Value::Table(_, t) => Obj::new_ctor(6, [r, self.table(t)], 0).finish(),
        }
    }

    /// A `Lake.Toml.Table` (an `RBDict`: the items pushed in order, so its indices' tree is the
    /// one Lake's inserts build).
    fn table(&self, t: &Table) -> Obj {
        let mut d = crate::toml::dict::empty_dict();
        for (k, v) in t.items() {
            let k = Name::str(Name::anonymous(), LString::new(k)).into_obj();
            d = crate::toml::dict::push_by(&crate::toml::dict::name_order, k, self.value(v), d);
        }
        d
    }
}

/// The `Lake.Toml.Table` of `t`, read from `input`.
pub fn table_obj(input: &LString, t: &Table) -> Obj {
    Refs { input }.table(t)
}

type Message = BaseMessage<MessageData>;

/// An error message at the position `p` (and the end `end`) of the input.
fn message(
    file_name: &LString,
    fmap: &FileMap,
    p: usize,
    end: Option<usize>,
    keep_full_range: bool,
    text: &str,
) -> Message {
    let at = |p: usize| slean_lean::data::data::position::to_position(fmap.clone(), &pos(p));
    Message::mk(
        file_name.clone(),
        at(p),
        LOption::from_option(end.map(at)),
        keep_full_range,
        MessageSeverity::Error,
        false,
        LString::new(""),
        slean_lean::core::rt::message::of_format(Format::text(LString::new(text))),
    )
}

/// The messages `Lake.Toml.loadToml` fails with: the parse error as `mkParserErrorMessage` makes
/// it (no end, its full range kept), or the elaboration errors as `logErrorAt` logs them (from
/// their syntax's position to its tail).
pub fn failure_log(file_name: &LString, fmap: &FileMap, f: &Failure) -> MessageLog {
    let msgs: Vec<Message> = match f {
        Failure::Parse { pos, msg } => vec![message(file_name, fmap, *pos, None, true, msg)],
        Failure::Elab(errs) => errs
            .iter()
            .map(|e| {
                message(
                    file_name,
                    fmap,
                    e.range.start,
                    Some(e.range.stop),
                    false,
                    &e.msg,
                )
            })
            .collect(),
    };
    msgs.into_iter().fold(
        slean_lean::lean_globals::lean::message::EMPTY.get().clone(),
        |log, m| slean_lean::data::vocab::message::add(m, log),
    )
}

/// `mkInputContext input fileName`: the input's line endings normalized (`crlfToLf`), as Lake reads
/// a TOML file (`loadTomlConfig`, `loadLakeConfigCore`).
pub fn input_context(
    input: LString,
    file_name: LString,
) -> lean_types::lean::parser::types::InputContext {
    let end = pos(input.as_str().len());
    slean_lean::parser::safe::extension::mk_input_context(&input, &file_name, true, &end)
}
