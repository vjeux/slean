//! spec 045 FR12: in a batch run's chain of commands (`Language.Lean`'s `parseCmd`), the next
//! command parsed while this one elaborates, kept when this one left what the parse read as it
//! was (the same objects) and its parsers read no constant ([`READ_CONSTANTS`]); anything else (a
//! notation, `open`, `namespace`, `set_option`, `syntax`) parses the command in its turn.

use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::init::system::cancel_token::CancelToken;
use lean_types::lean::elab::command::State;
use lean_types::lean::message::MessageLog;
use lean_types::lean::parser::module::ModuleParserState;
use lean_types::lean::parser::types::{InputContext, ParserModuleContext};
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};
use slean_init::system::init::system::cancel_token;

std::thread_local! {
    /// Set when a parser on this thread reads the environment's constants (`parserOfStackFn`,
    /// `evalParserConst`, a quotation parsed with the current stage).
    pub static READ_CONSTANTS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The parse made ahead of the next command, which `parseCmd` hands to that command's parse.
    pub static NEXT: std::cell::RefCell<Option<Ahead>> = const { std::cell::RefCell::new(None) };
}

/// What `parseCommand` returns: the command, the parser state after it and its messages.
pub type Parsed = Prod<Syntax, Prod<ModuleParserState, MessageLog>>;

pub struct Ahead {
    task: lean_types::Task<LOption<Parsed>>,
    /// Set when the command's turn comes before the parse started: it is then not made.
    abandon: CancelToken,
    read: Vec<Obj>,
}

/// What a parse at `ps` under `st` reads that a command may change: where it starts, the scope's
/// options, namespace and open declarations, the parser extension's state (tokens, categories,
/// scoped parsers) and the category parser function.
fn reads(ps: &ModuleParserState, st: &State) -> Vec<Obj> {
    let scope = crate::elab::language::lean::main::scope_head(st);
    vec![
        ps.clone().into_obj(),
        scope.opts().clone().into_obj(),
        scope.curr_namespace().clone().into_obj(),
        scope.open_decls().clone().into_obj(),
        super::safe::extension::ext_state_uncached(st.env()).into_obj(),
        super::safe::basic::category_parser_fn_of(st.env().clone()),
    ]
}

/// `profileitM "parsing"` of `parseCommand` at `ps` under `st`'s module context, after `log`.
pub fn parse(ictx: &InputContext, ps: &ModuleParserState, st: &State, log: MessageLog) -> Parsed {
    let scope = crate::elab::language::lean::main::scope_head(st);
    let (opts, ns, open) = (scope.opts(), scope.curr_namespace(), scope.open_decls());
    let pmctx = ParserModuleContext::mk(st.env().clone(), opts.clone(), ns.clone(), open.clone());
    let caps = vec![
        ictx.clone().into_obj(),
        pmctx.into_obj(),
        ps.clone().into_obj(),
        log.into_obj(),
    ];
    let parse = Closure::from_fn_with(caps, 1, |c, _| {
        let (i, m, p, l) = (c[0].clone(), c[1].clone(), c[2].clone(), c[3].clone());
        let (i, m, p, l) = (
            Value::from_obj(i),
            Value::from_obj(m),
            Value::from_obj(p),
            Value::from_obj(l),
        );
        super::safe::entries2::parse_command(i, m, p, l).into_obj()
    });
    let name = LString::new("parsing");
    lean_types::externs::lean::util::profile::profileit(
        &name,
        opts,
        parse.into_obj(),
        Name::anonymous(),
    )
}

/// Starts parsing the command at `ps` under `st` on a worker, in a batch run (not the language
/// server's edits) and not while a recording frame is current (spec 043's snapshot runs: a parse
/// made ahead would be recorded against a command).
pub fn start(ictx: &InputContext, ps: &ModuleParserState, st: &State) -> Option<Ahead> {
    if !crate::elab::info_tree::batch::is_batch() || slean_record::active() {
        return None;
    }
    let abandon = cancel_token::new();
    let caps = [
        ictx.clone().into_obj(),
        ps.clone().into_obj(),
        st.clone().into_obj(),
    ];
    let caps = [caps.as_slice(), &[abandon.clone().into_obj()]].concat();
    let act = Closure::from_fn_with(caps, 1, |c, _| {
        let none = || LOption::<Parsed>::none().into_obj();
        if cancel_token::is_set(CancelToken::cast_ref(&c[3])) {
            return none();
        }
        READ_CONSTANTS.set(false);
        let (i, p, s) = (
            InputContext::cast_ref(&c[0]),
            ModuleParserState::cast_ref(&c[1]),
            State::cast_ref(&c[2]),
        );
        let r = parse(i, p, s, empty());
        if READ_CONSTANTS.replace(false) {
            none()
        } else {
            LOption::some(r).into_obj()
        }
    });
    let io = lean_types::externs::init::system::io::base_io_as_task::<LOption<Parsed>>;
    let task = io(act.into_obj(), Nat::small(0));
    Some(Ahead {
        task,
        abandon,
        read: reads(ps, st),
    })
}

/// The parse at `ps` under `st`: the one handed to it when it read what this one reads, else made
/// now (a parse still queued, every worker busy, is abandoned).
pub fn take(ictx: &InputContext, ps: &ModuleParserState, st: &State) -> Parsed {
    let same = |a: &Ahead| {
        a.read
            .iter()
            .zip(&reads(ps, st))
            .all(|(x, y)| x.addr() == y.addr())
    };
    if let Some(a) = NEXT.take().filter(same) {
        // `IO.getTaskState`: 0 waiting, 1 running, 2 finished
        if lean_types::externs::init::system::io::get_task_state(&a.task) == 0 {
            cancel_token::set(&a.abandon);
        } else if let Some(r) = a.task.get().get() {
            return r.clone();
        }
    }
    parse(ictx, ps, st, empty())
}

fn empty() -> MessageLog {
    crate::lean_globals::lean::message::EMPTY.get().clone()
}
