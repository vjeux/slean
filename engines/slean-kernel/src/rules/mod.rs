//! spec 014 FR111: a closed `Bool` run as a program, so that `decide` isn't computed by substitution.
//!
//! What comes in is a closed term of the kernel, and what comes out is `true`, or that the kernel has to answer. A constant, and each part of a
//! term that's computed later, is a function; its instructions are made when it's called for the first time ([`make`]), from its term alone, by
//! the kernel's own steps. Then they run ([`run`]): an argument is computed where somebody looks at it, and once.
//!
//! What's proved of it goes by what each word stands for:
//! - An object stands for one closed term, the one that it was made of, with its types, levels and parameters. So does a number, a constructor
//!   that's nothing but its name ([`CON`]) and a closed type or proof ([`IDLE`]).
//! - [`HOLE`] is a type or a proof that names variables: nobody knows which term it is. Whoever would compute with a type or a proof leaves the
//!   question to the kernel.
//! - What a call gave is kept only if each word that it was asked about stands for one term: then it's right for whoever asks with these again.
//!
//! **What goes by types, and what doesn't.** An import can have a value that isn't of its type, and nobody has said so. Where the kernel compares a name, a number of levels or a
//! proof's type, so does this, and what isn't known here goes back to the kernel. One step alone goes by types: a recursor of `K`'s kind whose proof isn't asked for its
//! type ([`kind`], [`same`]). It's right only where all that the question rests on is well typed. So a program that has one says so ([`Machine::goes_by_types`]), and its `true` counts
//! only once the kernel has checked that itself (`nbe/grounded.rs`).

#[cfg(test)]
pub(crate) mod followed;
mod kind;
mod make;
mod quotient;
mod run;
mod same;

use crate::builtins::{NatOp, nat_ops};
use crate::names::Names;
use crate::nbe::rules::names_with_a_rule;
use slean_base::hash::table::{FxHashMap, FxHashSet};
use slean_base::number::Natural;
use slean_term::decl::ConstantInfo;
use slean_term::{ExprId, LevelId, LevelsId, NameId, Terms, TermsMut};
use std::rc::Rc;

type Word = u64;
/// A variable of a function: the parameters come first. Each is set by one instruction.
type Var = u32;

// A word whose low bit is 1 is no object. Above that bit it's a number below 2^61, or, by its two highest bits:
/// A constructor that is nothing but its name, by its number in [`Machine::cons`].
const CON: u64 = 1 << 61;
/// A closed type or proof, by its term's number.
const IDLE: u64 = 2 << 61;

const fn small(n: u64) -> Word {
    n << 1 | 1
}

/// A type that names variables, or a proof: nobody knows which term it is. And what a variable has before it's set.
const HOLE: Word = small(3 << 61);
/// Nothing yet.
const NONE: Word = 0;

fn is_small(x: Word) -> bool {
    x & 1 == 1
}

fn number_in(x: Word) -> Option<u64> {
    (is_small(x) && x >> 1 < CON).then_some(x >> 1)
}

/// Where the object `x` begins.
fn place(x: Word) -> usize {
    (x >> 1) as usize
}

/// What an object is. Its first word says so ([`header`]), and how many words it has behind that. One without any has room for one, so that
/// it can become [`Kind::Was`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// A constructor by its number in [`Machine::cons`]: its fields.
    Con,
    /// A function that waits for more arguments: those that it has.
    Closure,
    /// A call that waits until somebody looks at it: the arguments.
    Later,
    /// What waited here has this value.
    Was,
    /// A number's limbs.
    Number,
    /// A closed term, by its number, that nobody has looked at.
    Term,
    /// (while the heap is copied) It's there now.
    Moved,
}

const KINDS: [Kind; 8] = {
    use Kind::*;
    [Con, Closure, Later, Was, Number, Term, Moved, Moved]
};
/// The object is worth keeping a call for: it's a closed term's, or what a call with such ones gave.
const CLOSED: Word = 1 << 63;
/// Its value is being computed. (With the value it becomes [`Kind::Was`], without this mark.)
const BEGUN: Word = 1 << 62;
/// A call was asked about it before: only then the same call can have been made.
const SEEN: Word = 1 << 61;
/// An object has fewer words than this: their number is in its header from bit 35 on, below [`SEEN`].
const MOST_WORDS: usize = 1 << 26;

fn header(kind: Kind, what: u32, words: usize) -> Word {
    // (only a number is made of as many as it needs, and that one is asked before: [`Machine::number`])
    assert!(words < MOST_WORDS, "an object of {words} words");
    kind as Word | Word::from(what) << 3 | (words as Word) << 35
}

fn parts(h: Word) -> (Kind, u32, usize) {
    let n = (h & !(CLOSED | BEGUN | SEEN)) >> 35;
    (KINDS[(h & 7) as usize], (h >> 3) as u32, n as usize)
}

/// So many words are written or compared in the time that a step takes.
const WORDS: usize = 16;

/// Some variables, by their places in [`Machine::xs`].
#[derive(Clone, Copy)]
struct Xs {
    at: u32,
    n: u32,
}

/// A constructor: its name, what it says it's one of, and as which one. As the value of a literal of text it has another number ([`Machine::text_of`]).
#[derive(Clone, Copy)]
struct Con {
    name: NameId,
    induct: NameId,
    index: u32,
    of_a_text: bool,
}

/// Where a recursor goes on for the constructor of this name, whose fields are so many.
#[derive(Clone, Copy)]
struct Way {
    of: NameId,
    to: u32,
    fields: u32,
}

/// Where no rule is: the program begins with [`Ins::Leave`].
const NO_WAY: Way = Way {
    of: NameId::ANONYMOUS,
    to: 0,
    fields: 0,
};

#[derive(Clone, Copy)]
enum Ins {
    Word(Var, Word),
    /// The closed term of this number.
    Closed(Var, u32),
    Con(Var, u32, Xs),
    Closure(Var, u32, Xs),
    /// A call that's made when somebody looks at it.
    Later(Var, u32, Xs),
    Call(Var, u32, Xs),
    Apply(Var, Var, Xs),
    Op(Var, NatOp, Var, Var),
    /// The field of this number, where it's a constructor of this structure.
    Proj(Var, Var, u32, NameId),
    /// By the constructor: these of [`Machine::ways`], in the constructors' order; the fields go to the variables from here on.
    Case(Var, Xs, Var),
    /// Of a number: where it goes on at 0, else with the one before in this variable.
    Nat(Var, u32, Var),
    /// Goes on if these two are one text, by one literal ([`Machine::text_of`]); else it goes on there.
    Twin(Var, Var, u32),
    /// Goes on if these two, which are of one type, have the same value ([`same`]); else the kernel has to answer.
    Same(Var, Var),
    // The function's end: what this variable has, what the call gives, what the closure gives.
    Ret(Var),
    Goes(u32, Xs),
    Gives(Var, Xs),
    /// The kernel has to answer.
    Leave,
}

/// What a function stands for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Whose {
    /// A constant at its levels, of its first arguments.
    Const(NameId, LevelsId),
    /// A term, as a function of the variables that it names and of its first arguments.
    Term(ExprId, u32),
}

struct Function {
    of: Whose,
    /// The variables that its term names, from inside out: its first parameters stand for them.
    named: Rc<[u32]>,
    params: u32,
    vars: u32,
    /// Where its instructions begin, once they're made.
    at: Option<u32>,
}

/// What a closed term is at its first look.
#[derive(Clone)]
enum Look {
    Unknown,
    /// A constructor by its number: each field is a word, or the number of a closed term shifted by one.
    Con(u32, Rc<[Word]>),
    Number(Natural),
    Closure(u32),
    /// What this function gives.
    Is(u32),
}

/// How a question ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ended {
    /// It came to `Bool.true`.
    True,
    /// It came to `Bool.false`.
    False,
    /// The kernel has to answer.
    Left,
}

/// What of the environment is Lean's own, as the kernel has found it.
#[derive(Clone)]
pub struct Own {
    /// `Nat` with its constructors.
    pub nat: bool,
    /// What the kernel takes a literal of text for ([`crate::builtins::Builtins::string_expand`]).
    pub strings: bool,
    /// The operations on numbers that the kernel computes.
    pub ops: FxHashMap<NameId, NatOp>,
    /// Tests: whether it may go by types ([`Machine::goes_by_types`]). Without that it does what's right whatever an import says.
    #[cfg(test)]
    pub by_types: bool,
}

/// Where the terms and the constants are.
pub trait World<'a> {
    /// The store of the terms.
    type Terms: Terms + TermsMut;
    /// It.
    fn st(&self) -> &Self::Terms;
    /// The same, to make terms in it.
    fn st_mut(&mut self) -> &mut Self::Terms;
    /// The constant of this name, if whoever asks may see it.
    fn info(&mut self, c: NameId) -> Option<&'a ConstantInfo>;
    /// What the constant `c` is to the machine where that's something else than what it is: made once, and kept for as long as its terms are there. `None`: nobody
    /// keeps it.
    fn made(
        &mut self,
        c: NameId,
        make: impl FnOnce(&mut Self::Terms) -> Option<ConstantInfo>,
    ) -> Option<&'a ConstantInfo>;
    /// The value `v` of the definition `c`, or what it is where that isn't loaded yet.
    fn body(&mut self, c: NameId, v: ExprId) -> Option<ExprId>;
    /// `e` with the levels `ls` for the parameters `ps`, and how many of its parts were looked at for that; `None` where it's nested deeper than the
    /// stack has room for.
    fn at_levels(&mut self, e: ExprId, ps: &[NameId], ls: &[LevelId]) -> Option<(ExprId, u64)>;
    /// The loose bound variables of `e`, its types' too, from inside out, and how many of its parts were looked at for that; `None` where more binders are
    /// around it than the kernel keeps a set for.
    fn variables(&mut self, e: ExprId) -> Option<(Rc<[u32]>, u64)>;
    /// Whether the stack has room for another call.
    fn has_room(&self) -> bool;
}

/// One question: its program as far as it's made, and its run.
pub struct Machine {
    n: Names,
    own: Own,
    /// The names that the kernel has rules of its own for, but for what's Lean's own ([`Own`]): an import can give one to anything.
    by_name: FxHashSet<NameId>,
    // The program. It's only added to.
    code: Vec<Ins>,
    xs: Vec<Var>,
    ways: Vec<Way>,
    functions: Vec<Function>,
    of: FxHashMap<Whose, u32>,
    cons: Vec<Con>,
    /// The number of each, by its name and whether it's a text's ([`Machine::number_of`]).
    con_of: FxHashMap<(NameId, bool), u32>,
    terms: Vec<(ExprId, Look)>,
    term_of: FxHashMap<ExprId, u32>,
    // The run.
    heap: Vec<Word>,
    stack: Vec<Word>,
    waits: Vec<run::Waits>,
    base: usize,
    pc: usize,
    /// By the closed term's number: its object.
    looked: Vec<Word>,
    calls: run::Calls,
    /// What's being compared, and what was found the same.
    pairs: same::Pairs,
    /// The program has a step that goes by types ([`Machine::goes_by_types`]).
    by_types: bool,
    /// By closed type: which of the arguments that it takes are proofs ([`Machine::proofs_in`]).
    proofs_in: FxHashMap<ExprId, Rc<[bool]>>,
    /// The words of the program ([`Machine::program_words`]), and those of its functions' lists of variables.
    program: usize,
    lists: usize,
    /// The heap is copied once there are more words than this in all.
    full: usize,
    /// The most that this may be ([`run::MOST`]).
    most: usize,
    /// The words for `Bool.false` and `Bool.true`.
    bools: [Word; 2],
    /// The instructions that ran, and how many take about as long as all else that was done.
    steps: u64,
}

/// The names that the kernel has rules of its own for, but for what's Lean's own: whatever constant has one, it's the kernel's.
fn names_of_the_kernels(n: &Names, own: &Own) -> FxHashSet<NameId> {
    let ops = nat_ops(n).into_iter();
    let ops = ops.filter(|c| !own.ops.contains_key(c));
    let numbers = [n.nat_zero, n.nat_succ].into_iter();
    let numbers = numbers.filter(|_| !own.nat);
    let all = ops.chain(numbers).chain([n.quot_ind]);
    all.chain(names_with_a_rule(n)).collect()
}

/// Whether `e` stands alone: it has no loose variable, no free one and no metavariable. Each term of a program does. (A metavariable among its levels is
/// left: the kernel has no rule that asks for one.)
pub fn stands_alone(st: &impl Terms, e: ExprId) -> bool {
    let has = st.expr(e);
    has.loose_bvar_range() == 0 && !has.has_fvar() && !has.has_expr_mvar()
}

impl Machine {
    /// The question whether the closed `Bool` `e` is `true`. `n`: the names in its terms.
    pub fn new<'a, W: World<'a>>(w: &mut W, n: Names, own: Own, e: ExprId) -> Machine {
        let mut m = Machine {
            by_name: names_of_the_kernels(&n, &own),
            n,
            own,
            code: vec![Ins::Leave],
            xs: Vec::new(),
            ways: Vec::new(),
            functions: Vec::new(),
            of: FxHashMap::default(),
            cons: Vec::new(),
            con_of: FxHashMap::default(),
            terms: Vec::new(),
            term_of: FxHashMap::default(),
            heap: vec![0; 2],
            stack: Vec::new(),
            waits: Vec::new(),
            base: 0,
            pc: 0,
            looked: Vec::new(),
            calls: run::Calls::new(),
            pairs: same::Pairs::default(),
            by_types: false,
            proofs_in: FxHashMap::default(),
            program: 0,
            lists: 0,
            full: run::CALLS,
            most: run::MOST,
            bools: [HOLE; 2],
            steps: 0,
        };
        let of = [m.n.bool_false, m.n.bool_true];
        m.bools = of.map(|c| m.nothing_in_it(w, c, LevelsId::EMPTY).unwrap_or(HOLE));
        let f = m.function(Whose::Term(e, 0), 0);
        m.enter(w, f);
        m
    }

    /// The constant `c`, for whoever goes by what it is. One that the kernel goes by its name for isn't known here, but for a quotient's
    /// ([`quotient`]).
    fn info<'a, W: World<'a>>(&self, w: &mut W, c: NameId) -> Option<&'a ConstantInfo> {
        if self.by_name.contains(&c) {
            return None;
        }
        if c == self.n.quot_mk || c == self.n.quot_lift {
            return self.of_a_quotient(w, c);
        }
        w.info(c)
    }

    /// The steps that it took so far.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// Whether its `true` is right only if all that the question rests on is well typed.
    pub fn goes_by_types(&self) -> bool {
        self.by_types
    }

    /// The bytes that it holds.
    pub fn bytes(&self) -> usize {
        size_of::<Word>() * self.words() + self.calls.bytes()
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::followed::Kernel;
    use super::run::CALLS;
    use super::*;
    use crate::builtins::NAT_OPS;
    use crate::nbe::Vk;
    use slean_term::{BinderInfo, Local, MDataId, Shape};
    use std::cell::RefCell;

    /// Asks `f` about each closed `Bool` of tests/data/ClosedBools.lean, whose namespace says what official Lean's kernel makes of it: `Yes`, `No` or
    /// `Neither`. The second argument makes its machine, one that may go by types where it's asked for that.
    fn each_closed_bool(f: impl Fn(&str, &dyn Fn(&mut Vk<'_>, bool) -> Machine, &mut Vk<'_>)) {
        let z = include_bytes!("../../tests/data/closed-bools.ndjson.zst");
        let text = zstd::decode_all(z.as_slice()).expect("decompress the export");
        let ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
        let env = crate::build_env(&ex.store, &ex.decls).expect("the environment");
        let mut asked = 0;
        for d in &ex.decls {
            let slean_olean::ndjson::ExportDecl::Constant(ConstantInfo::Defn(d)) = d else {
                continue;
            };
            let name = ex.store.name_to_string(d.cval.name);
            if !["Yes.", "No.", "Neither."]
                .iter()
                .any(|n| name.starts_with(n))
            {
                continue;
            }
            // (a worker as an export's check has it: its own terms are none of the store's)
            let loading = crate::Loading::new(crate::NoLoader);
            let mut w: Vk<'_> = Vk::new(&ex.store, &env);
            w.holds_in(&loading);
            let machine = |w: &mut Vk<'_>, by_types: bool| {
                let n = Names::new(w.st_mut());
                let own = Own {
                    nat: true,
                    strings: true,
                    ops: nat_ops(&n).into_iter().zip(NAT_OPS).collect(),
                    by_types,
                };
                let e = w.st_mut().mk_const(d.cval.name, LevelsId::EMPTY);
                Machine::new(w, n, own, e)
            };
            f(&name, &machine, &mut w);
            asked += 1;
        }
        assert_eq!(asked, 81);
    }

    /// The right ones that only the kernel's own way knows where nothing goes by types: a recursor on a proof with fields, a structure's on a value that is no constructor; and
    /// `K`'s where the proof's type isn't the constructor's own as it stands: where something has to be computed or compared for it.
    const WITHOUT_TYPES: [&str; 16] = [
        "Yes.conj'",
        "Yes.eta",
        "Yes.number",
        "Yes.number'",
        "Yes.like'",
        "Yes.value",
        "Yes.decided",
        "Yes.decided'",
        "Yes.two",
        "Yes.two_numbers",
        "Yes.two_texts",
        "Yes.beside_true",
        "Yes.by_a_field",
        "Yes.by_a_field'",
        "Yes.two_names",
        "Yes.quotient_rec",
    ];

    /// spec 014 FR111, spec 006 FR19: the programs are what `proofs/kernel-decide` proves right, each function's code by the kernel's steps from its term, and
    /// so are their runs: once as the machine runs, once with its heap copied all the time. Those over wrong declarations, too.
    #[test]
    fn the_machine_is_the_proved_one() {
        WRITTEN.set(Some(String::new()));
        what_a_declaration_says_wrongly_is_taken_as_the_kernel_takes_it();
        a_name_that_the_kernel_goes_by_is_known_only_where_it_is_leans();
        each_text_is_the_constructor_that_it_comes_to();
        a_quotient_is_taken_as_the_kernel_takes_it();
        what_a_function_has_no_room_for_is_called();
        let over_wrong_ones = WRITTEN.take().expect("the programs");
        let trace = RefCell::new(over_wrong_ones);
        each_closed_bool(|name, _, w| {
            let of = w.st_mut().mk_name_from_dotted(name);
            let e = w.st_mut().mk_const(of, LevelsId::EMPTY);
            // (every other one ends by then; whole long runs are followed where all of Mathlib is checked)
            for (copy_at, most) in [(0, 1 << 16), (7, 1 << 14)] {
                for by_types in [false, true] {
                    let own = Own {
                        by_types,
                        ..w.own_of_the_rules()
                    };
                    let (text, ..) = followed::written(w, (name, e), &own, copy_at, most);
                    trace.borrow_mut().push_str(&text);
                }
            }
        });
        let (theorems, said) = slean_test_env::tied("kernel-decide", &trace.borrow());
        println!("{said}");
        assert_eq!(theorems.len(), 9, "{theorems:?}");
        assert!(said.ends_with("; 0 not right\n"), "{said}");
        let programs = trace.borrow().lines().filter(|l| *l == ".").count();
        assert!(programs > 400, "{programs}");
        assert!(
            said.starts_with(&format!("{programs} programs, ")),
            "{said}"
        );
    }

    /// spec 014 FR111, for `cargo xtask oracle decide-runs`: each question of a whole check goes to the proof's checker (`RULES_TIE`), and into a file for
    /// official Lean in the directory `RULES_OUT`. The check's arguments are `slean-kcheck`'s, a line each in the file `RULES_CHECK`. `RULES_OVER` is `lean`,
    /// `a prelude` that isn't Lean's, or `a forged one`, where the check may refuse what's asked.
    #[test]
    #[ignore = "xtask oracle decide-runs starts it"]
    fn a_checks_questions_are_followed() {
        let var = |n: &str| std::env::var(n).unwrap_or_else(|_| panic!("{n}"));
        let what = var("RULES_OVER");
        assert!(["lean", "a prelude", "a forged one"].contains(&&*what));
        let is_right = what != "a forged one";
        let over = followed::Over {
            tie: var("RULES_TIE").into(),
            out: var("RULES_OUT").into(),
            by_shape: what != "lean",
        };
        assert!(followed::OVER.set(over).is_ok());
        let args = std::fs::read_to_string(var("RULES_CHECK")).expect("the arguments");
        let args: Vec<String> = args.lines().map(str::to_owned).collect();
        let ended = crate::kcheck::olean_check::main(&args);
        // (over a wrong one it may refuse something, or come to a limit)
        assert!(ended == 0 || !is_right, "it ended with {ended}");
        println!("{}", followed::CAME.said());
        assert!(followed::CAME.all_right(is_right));
    }

    /// Of these the ones that aren't known by types either: the recursors that aren't of `K`'s kind.
    const THE_KERNELS: [&str; 2] = ["Yes.conj'", "Yes.eta"];

    /// spec 014 FR111, FR116: what the machine says is what official Lean's kernel says, or that the kernel has to answer, with types and without; and it's the same when it's stopped
    /// after every few steps and its heap copied there.
    #[test]
    fn the_machine_says_what_official_lean_says_or_leaves_it() {
        each_closed_bool(|name, machine, w| {
            for (by_types, the_kernels) in [(false, &WITHOUT_TYPES[..]), (true, &THE_KERNELS)] {
                let want = match name {
                    n if the_kernels.contains(&n) => Ended::Left,
                    n if n.starts_with("Yes.") => Ended::True,
                    n if n.starts_with("No.") => Ended::False,
                    _ => Ended::Left,
                };
                let mut m = machine(w, by_types);
                assert_eq!(m.go(w, u64::MAX), Some(want), "{name}, {by_types}");
                // (whoever comes to `true` by a step of that kind says so)
                let only = want == Ended::True && WITHOUT_TYPES.contains(&name);
                assert!(!only || m.goes_by_types(), "{name}");
                assert!(!m.goes_by_types() || by_types, "{name}");
                let few = if name == "Yes.long" { 1 << 18 } else { 7 };
                let mut m = machine(w, by_types);
                let by_turns = loop {
                    // (a copy counts, too)
                    match m.go(w, m.steps + few) {
                        Some(ended) => break ended,
                        None => m.copy(),
                    }
                };
                let when = format!("stopped after every {few} steps, by types: {by_types}");
                assert_eq!(by_turns, want, "{name}, {when}");
            }
        });
    }

    thread_local! {
        /// The programs of the questions that [`where_leans`] asks, and their runs, for whoever wants them.
        static WRITTEN: RefCell<Option<String>> = const { RefCell::new(None) };
    }

    /// The constants of tests/data/ClosedBools.lean, where these are what `change` makes of them.
    pub(crate) fn changed(
        those: &[&str],
        change: impl Fn(&mut ConstantInfo, &mut slean_term::Builder<'_>),
    ) -> (slean_term::Frozen, Vec<slean_term::decl::ExportDecl>) {
        use slean_term::decl::ExportDecl;
        let z = include_bytes!("../../tests/data/closed-bools.ndjson.zst");
        let text = zstd::decode_all(z.as_slice()).expect("decompress the export");
        let ex = slean_olean::ndjson::read_bytes(&text).expect("read the export");
        let (mut decls, store) = (ex.decls, ex.store.thaw());
        let store = store.unwrap_or_else(|_| panic!("a store that can grow"));
        let mut changed = 0;
        {
            let mut st = store.builder();
            let of: Vec<NameId> = those.iter().map(|n| st.mk_name_from_dotted(n)).collect();
            for d in &mut decls {
                match d {
                    ExportDecl::Constant(c) if of.contains(&c.name()) => {
                        change(c, &mut st);
                        changed += 1;
                    }
                    ExportDecl::Constant(_) => {}
                    ExportDecl::Inductive { types, ctors, recs } => {
                        macro_rules! each {
                            ($its:ident, $kind:ident) => {
                                for it in $its.iter_mut().filter(|i| of.contains(&i.cval.name)) {
                                    let mut c = ConstantInfo::$kind(it.clone());
                                    change(&mut c, &mut st);
                                    if let ConstantInfo::$kind(c) = c {
                                        *it = c;
                                    }
                                    changed += 1;
                                }
                            };
                        }
                        each!(types, Induct);
                        each!(ctors, Ctor);
                        each!(recs, Rec);
                    }
                }
            }
        }
        assert_eq!(changed, those.len(), "{those:?}");
        (store.freeze(), decls)
    }

    thread_local! {
        /// How many of the machine's answers were by types, over imports that were found right and over wrong ones.
        static FOUND: std::cell::Cell<[u32; 2]> = const { std::cell::Cell::new([0; 2]) };
    }

    /// Whether the closed `Bool` `question` is right with all that it's made of, by checks of its own ([`Vk::is_grounded`]): on a thread with stack for them.
    fn is_right(store: &slean_term::Frozen, env: &crate::Env<'_>, question: &str) -> bool {
        const ENOUGH: usize = 128 << 20;
        let asks = || {
            let loading = crate::Loading::new(crate::NoLoader);
            let mut w: Vk<'_, true> = Vk::new(store, env);
            w.holds_in(&loading);
            w.set_stack_room(ENOUGH);
            w.trust_builtins();
            let e = w.st_mut().mk_name_from_dotted(question);
            let e = w.st_mut().mk_const(e, LevelsId::EMPTY);
            w.is_grounded(e)
        };
        slean_base::sync::scope(|s| {
            let thread = slean_base::thread::Builder::new().stack_size(2 * ENOUGH);
            let asks = thread.spawn_scoped(s, asks).expect("a thread");
            asks.join().expect("it's right or it isn't")
        })
    }

    /// What the machine says of `question` where these constants are what `change` makes of them: first where nothing goes by types, then where it may. What the second one says is the
    /// kernel's answer, or somebody sees that the import is wrong. `nat`, `ops`: whether `Nat` and the operations on it are Lean's own.
    fn where_leans(
        [nat, ops]: [bool; 2],
        question: &str,
        those: &[&str],
        change: impl Fn(&mut ConstantInfo, &mut slean_term::Builder<'_>),
    ) -> [Option<Ended>; 2] {
        let (store, decls) = changed(those, change);
        // (an import can have anything by the names of the quotients')
        let env = crate::constants_env(&store, &decls).expect("the environment");
        let loading = crate::Loading::new(crate::NoLoader);
        let mut w: Vk<'_, true> = Vk::new(&store, &env);
        w.holds_in(&loading);
        w.set_stack_room(slean_base::stack::left());
        // (as on `addDecl`: what a text is goes by the shapes of `String` and `String.ofList`)
        w.trust_builtins();
        let e = w.st_mut().mk_name_from_dotted(question);
        let e = w.st_mut().mk_const(e, LevelsId::EMPTY);
        let mut ends = [false, true].map(|by_types| {
            let n = Names::new(w.st_mut());
            let all = nat_ops(&n).into_iter().zip(NAT_OPS);
            let own = Own {
                nat,
                strings: true,
                ops: all.filter(|_| ops).collect(),
                by_types,
            };
            WRITTEN.with_borrow_mut(|all| {
                if let Some(all) = all {
                    let of = (&*format!("{question}, {those:?}, by types: {by_types}"), e);
                    all.push_str(&followed::written(&mut w, of, &own, 0, 1 << 20).0);
                }
            });
            let mut m = Machine::new(&mut w, n, own, e);
            let ended = m.go(&mut w, 1 << 20);
            (ended, m.goes_by_types())
        });
        let [(without, no), (with, by_types)] = std::mem::take(&mut ends);
        assert!(!no, "nothing goes by types");
        if by_types && matches!(with, Some(Ended::True | Ended::False)) {
            let [right, wrong] = FOUND.get();
            // (over a wrong one the kernel's own way may have no end)
            FOUND.set(match is_right(&store, &env, question) {
                true => {
                    let is = w.is_equal_to_true(e);
                    assert_eq!(is, Some(with == Some(Ended::True)), "{question}, {those:?}");
                    [right + 1, wrong]
                }
                false => [right, wrong + 1],
            });
        } else if with != Some(Ended::Left) {
            assert_eq!(with, without, "{question}, {those:?}");
        }
        [without, with]
    }

    /// The same where they are.
    fn with_others(
        question: &str,
        those: &[&str],
        change: impl Fn(&mut ConstantInfo, &mut slean_term::Builder<'_>),
    ) -> Option<Ended> {
        where_leans([true; 2], question, those, change)[0]
    }

    /// The same of one constant.
    fn with_another(
        question: &str,
        of: &str,
        change: impl Fn(&mut ConstantInfo, &mut slean_term::Builder<'_>),
    ) -> Option<Ended> {
        with_others(question, &[of], change)
    }

    /// spec 014 FR111: nothing goes by types. Where a declaration says something else than Lean would have accepted, the kernel stops at a name, at a
    /// number of levels or at a proof's type, or it goes on by these; and so does the machine. (What official Lean says of such modules is asked by
    /// `oracle checker-fuzz`.)
    #[test]
    fn what_a_declaration_says_wrongly_is_taken_as_the_kernel_takes_it() {
        type St<'a, 'b> = &'a mut slean_term::Builder<'b>;
        let con = |st: St<'_, '_>, n: &str, ls: &[LevelId]| {
            let (n, ls) = (st.mk_name_from_dotted(n), st.intern_levels(ls));
            st.mk_const(n, ls)
        };
        let number = |st: St<'_, '_>, n: u64| st.mk_nat_small(n);
        let is = |c: &mut ConstantInfo, e: ExprId| match c {
            ConstantInfo::Defn(d) => d.value = e,
            ConstantInfo::Axiom(a) => a.cval.ty = e,
            _ => unreachable!("a definition or an axiom"),
        };
        let rec =
            |c: &mut ConstantInfo, change: &dyn Fn(&mut slean_term::decl::RecursorVal)| match c {
                ConstantInfo::Rec(r) => change(r),
                _ => unreachable!("a recursor"),
            };
        let same = |st: St<'_, '_>, t: &str, a: u64, b: u64| {
            let (t, nat) = (con(st, t, &[]), con(st, "Nat", &[]));
            let (a, b) = (number(st, a), number(st, b));
            st.mk_apps(t, &[nat, a, b])
        };
        // as they are
        for q in [
            "named", "field", "fields", "bound", "numbers", "step", "like",
        ] {
            assert_eq!(
                with_another(&format!("Yes.{q}"), "t", |_, _| {}),
                Some(Ended::True),
                "{q}"
            );
        }
        // another type's constructor, with the same number and as many fields
        let other = |c: &mut ConstantInfo, st: St<'_, '_>| is(c, con(st, "U.b", &[]));
        assert_eq!(with_another("Yes.named", "t", other), Some(Ended::Left));
        for q in ["Yes.field", "Yes.fields"] {
            let other = with_another(q, "q", |c, st| {
                let (mk, one, two) = (con(st, "P2.mk", &[]), number(st, 1), number(st, 2));
                is(c, st.mk_apps(mk, &[one, two]));
            });
            assert_eq!(other, Some(Ended::Left), "{q}");
        }
        // an answer that's no `Bool`
        assert_eq!(
            with_another("Yes.field", "Yes.field", other),
            Some(Ended::Left)
        );
        // a field of another structure's constructor that stands there, itself or for a variable
        for (of, by_a_variable, want) in [
            ("P.mk", false, Ended::True),
            ("P2.mk", false, Ended::Left),
            ("P.mk", true, Ended::True),
            ("P2.mk", true, Ended::Left),
        ] {
            let field = with_another("Yes.field", "Yes.field", |c, st| {
                let (mk, one, two) = (con(st, of, &[]), number(st, 1), number(st, 2));
                let (p, v) = (st.mk_name_from_dotted("P"), st.mk_apps(mk, &[one, two]));
                let (x, beq) = (st.mk_bvar(0), con(st, "Nat.beq", &[]));
                let field = st.mk_proj(p, 0, if by_a_variable { x } else { v });
                let e = st.mk_apps(beq, &[field, one]);
                let (n, is_it) = (NameId::ANONYMOUS, slean_term::BinderInfo::Default);
                let e = match by_a_variable {
                    true => {
                        let (t, given) = (con(st, "P", &[]), is_it);
                        let f = st.mk_lam(n, t, e, given);
                        st.mk_app(f, v)
                    }
                    false => e,
                };
                is(c, e);
            });
            assert_eq!(field, Some(want), "{of}, by a variable: {by_a_variable}");
        }
        // two rules for one constructor: the first one counts, for one that stands there, too
        for q in ["Yes.named", "Yes.stands"] {
            let twice = with_another(q, "T.rec", |c, _| {
                rec(c, &|r| {
                    let mut first = r.rules[0].clone();
                    first.ctor = r.rules[1].ctor;
                    r.rules.insert(0, first);
                });
            });
            assert_eq!(twice, Some(Ended::False), "{q}");
        }
        // the kernel gets the type that a recursor is for first, whatever its major premise is: none stands behind so many binders, or there's no constant of that name
        for (minors, of, want) in [
            (2, "Bool", Ended::True),
            (1, "Bool", Ended::Left),
            (2, "nobodys", Ended::Left),
        ] {
            for stands_there in [true, false] {
                let those = ["Yes.named", "Bool.rec"];
                let of = with_others("Yes.named", &those, |c, st| match c {
                    ConstantInfo::Rec(r) => {
                        let (sort, of) = (st.mk_sort(LevelId::ZERO), con(st, of, &[]));
                        let (n, given) = (NameId::ANONYMOUS, slean_term::BinderInfo::Default);
                        r.num_minors = minors;
                        r.cval.ty = [sort, sort, sort, of]
                            .iter()
                            .rev()
                            .fold(sort, |ty, of| st.mk_pi(n, *of, ty, given));
                    }
                    // `if x then x else false`, where `x` is `true`: that's the major premise, too, with a minor one less
                    c => {
                        let one = st.mk_succ(LevelId::ZERO);
                        let (rec, bool) = (con(st, "Bool.rec", &[one]), con(st, "Bool", &[]));
                        let [no, yes] = ["Bool.false", "Bool.true"].map(|b| con(st, b, &[]));
                        let (n, given) = (NameId::ANONYMOUS, slean_term::BinderInfo::Default);
                        let motive = st.mk_lam(n, bool, bool, given);
                        let x = if stands_there { yes } else { st.mk_bvar(0) };
                        let e = st.mk_apps(rec, &[motive, no, x, x]);
                        let f = st.mk_lam(n, bool, e, given);
                        is(c, st.mk_app(f, yes));
                    }
                });
                assert_eq!(of, Some(want), "{minors}, {stands_there}");
            }
        }
        // a rule for 0 that's another type's
        let zero = with_another("Yes.step", "Nat.rec", |c, st| {
            let n = st.mk_name_from_dotted("T.a");
            rec(c, &|r| r.rules[0].ctor = n);
        });
        assert_eq!(zero, Some(Ended::Left));
        // more levels than there are
        let levels = with_another("Yes.field", "P.read", |c, st| {
            let u = st.mk_name_from_dotted("u");
            if let ConstantInfo::Defn(d) = c {
                d.cval.level_params.push(u);
            }
        });
        assert_eq!(levels, Some(Ended::Left));
        let levels = with_another("Yes.numbers", "Yes.numbers", |c, st| {
            let (beq, three) = (con(st, "Nat.beq", &[LevelId::ZERO]), number(st, 3));
            is(c, st.mk_apps(beq, &[three, three]));
        });
        assert_eq!(levels, Some(Ended::Left));
        // a variable that nothing binds: it's none of whoever unfolds the definition
        let loose = with_another("Yes.bound", "mine", |c, st| {
            let (bool, x) = (con(st, "Bool", &[]), st.mk_bvar(1));
            is(
                c,
                st.mk_lam(NameId::ANONYMOUS, bool, x, slean_term::BinderInfo::Default),
            );
        });
        assert_eq!(loose, Some(Ended::Left));
        // a proof of another proposition, and of one with another index
        for (t, a, b, want) in [
            ("Same", 5, 5, Ended::True),
            ("Same", 7, 7, Ended::True),
            ("Same", 5, 6, Ended::Left),
            ("AtZero", 5, 5, Ended::Left),
        ] {
            let of = with_another("Yes.like", "same5", |c, st| is(c, same(st, t, a, b)));
            assert_eq!(of, Some(want), "{t} {a} {b}");
        }
        // a proof of another type than the recursor's, which has a rule for that one's constructor
        let other = with_others("Yes.like", &["same5", "Same.rec"], |c, st| match c {
            ConstantInfo::Rec(r) => r.rules[0].ctor = st.mk_name_from_dotted("AtZero.mk"),
            c => is(c, same(st, "AtZero", 0, 0)),
        });
        assert_eq!(other, Some(Ended::Left));
        // the constructor says that it's of another type, or of its own at more levels
        for (of, levels, want) in [
            ("Same", 0, Ended::True),
            ("Same", 1, Ended::Left),
            ("AtZero", 0, Ended::Left),
        ] {
            let other = with_another("Yes.like", "Same.rfl", |c, st| {
                let of = con(st, of, &[LevelId::ZERO][..levels]);
                let (one, a, x) = (st.mk_succ(LevelId::ZERO), st.mk_bvar(0), st.mk_bvar(1));
                let (n, is) = (NameId::ANONYMOUS, slean_term::BinderInfo::Default);
                let of = st.mk_apps(of, &[x, a, a]);
                let of = st.mk_pi(n, a, of, is);
                let ty = st.mk_sort(one);
                if let ConstantInfo::Ctor(mk) = c {
                    mk.cval.ty = st.mk_pi(n, ty, of, is);
                }
            });
            assert_eq!(other, Some(want), "{of} at {levels} levels");
        }
        // the proof's type has these two sides: only one and the same term is one, and none with a metavariable or a free variable is taken for a term
        let sides = |make: &dyn Fn(St<'_, '_>) -> [ExprId; 2]| {
            with_another("Yes.like", "same5", |c, st| {
                let ([a, b], nat) = (make(st), con(st, "Nat", &[]));
                let of = con(st, "Same", &[]);
                is(c, st.mk_apps(of, &[nat, a, b]));
            })
        };
        let field = |st: St<'_, '_>, of: &str, i: u32| {
            let (of, q) = (st.mk_name_from_dotted(of), con(st, "q", &[]));
            st.mk_proj(of, i, q)
        };
        let around = |st: St<'_, '_>, says: bool| {
            let k = st.mk_name_from_dotted("k");
            let m = slean_term::KVMap(vec![(k, slean_term::DataValue::Bool(says))]);
            let (m, five) = (st.intern_mdata(m), number(st, 5));
            st.mk_mdata(m, five)
        };
        let meta = |st: St<'_, '_>| {
            let m = st.mk_name_from_dotted("m");
            st.mk_mvar(m)
        };
        type Sides<'a> = &'a dyn Fn(St<'_, '_>) -> [ExprId; 2];
        let all: [(&str, Sides<'_>, Ended); 9] = [
            (
                "one field",
                &|st| [field(st, "P", 0), field(st, "P", 0)],
                Ended::True,
            ),
            (
                "two fields",
                &|st| [field(st, "P", 0), field(st, "P", 1)],
                Ended::Left,
            ),
            (
                "fields of two types",
                &|st| [field(st, "P", 0), field(st, "P2", 0)],
                Ended::Left,
            ),
            (
                "metadata",
                &|st| [around(st, true), around(st, true)],
                Ended::True,
            ),
            (
                "two metadata",
                &|st| [around(st, true), around(st, false)],
                Ended::Left,
            ),
            (
                "metadata on one side",
                &|st| [around(st, true), number(st, 5)],
                Ended::Left,
            ),
            (
                "a constructor that says so itself",
                &|st| [con(st, "Nat.zero", &[]); 2],
                Ended::True,
            ),
            ("a metavariable", &|st| [meta(st); 2], Ended::Left),
            (
                "a free variable",
                &|st| [st.mk_fvar(slean_term::FVarId(7)); 2],
                Ended::Left,
            ),
        ];
        for (what, make, want) in all {
            assert_eq!(sides(make), Some(want), "{what}");
        }
        // a proof beside `true`: the kernel computes it, whatever it says that it is
        let beside = with_another("Yes.beside_true", "Foo", |c, st| {
            if let ConstantInfo::Defn(d) = c {
                d.cval.ty = st.mk_sort(LevelId::ZERO);
            }
        });
        assert_eq!(beside, Some(Ended::Left));
        // a type whose first constructor is a theorem: the kernel unfolds it
        let other = with_others("Yes.like", &["Same", "Same.rec"], |c, st| {
            let n = st.mk_name_from_dotted("sameRfl");
            match c {
                ConstantInfo::Induct(t) => t.ctors[0] = n,
                c => rec(c, &|r| r.rules[0].ctor = n),
            }
        });
        assert_eq!(other, Some(Ended::Left));
        // a type that isn't said to be one: the kernel asks where it has to compare, and not where the two are one term
        let nat = |c: &mut ConstantInfo, st: St<'_, '_>| {
            if let ConstantInfo::Induct(t) = c {
                t.cval.ty = con(st, "Nat", &[]);
            }
        };
        assert_eq!(with_another("Yes.like", "Same", nat), Some(Ended::True));
        let asked = with_another("Yes.by_its_type", "SameZero", nat);
        assert_eq!(asked, Some(Ended::Left));
        // two proofs of two propositions, and two by one theorem
        for (one, two) in [("said1", "same5"), ("byZero 1", "byZero 2")] {
            let of = with_another("Yes.two_proofs", "said12", |c, st| {
                let [one, two] = [one, two].map(|p| match p.split_once(' ') {
                    None => con(st, p, &[]),
                    Some((p, n)) => {
                        let (p, n) = (con(st, p, &[]), number(st, n.parse().expect("a number")));
                        st.mk_app(p, n)
                    }
                });
                let of = con(st, "SameProof", &[]);
                is(c, st.mk_apps(of, &[one, two]));
            });
            assert_eq!(of, Some(Ended::Left), "{one}, {two}");
        }
        // two proofs that say that they are of a type: it comes to a proposition, but it doesn't say so
        let of_a_type = |st: St<'_, '_>, c: &mut ConstantInfo| {
            let one = st.mk_succ(LevelId::ZERO);
            if let ConstantInfo::Defn(d) = c {
                d.cval.ty = st.mk_sort(one);
            }
        };
        let two = "Yes.two_proofs";
        assert_eq!(with_another(two, "Said", |_, _| {}), Some(Ended::True));
        let said = with_another(two, "Said", |c, st| of_a_type(st, c));
        assert_eq!(said, Some(Ended::Left));
        // a type that says that it's data
        let data = with_another("Yes.by_its_type", "Is", |c, st| {
            let (bool, one) = (con(st, "Bool", &[]), st.mk_succ(LevelId::ZERO));
            let (prop, sort) = (st.mk_sort(LevelId::ZERO), st.mk_sort(one));
            let (x, is) = (NameId::ANONYMOUS, slean_term::BinderInfo::Default);
            let of = st.mk_pi(x, prop, sort, is);
            if let ConstantInfo::Defn(d) = c {
                d.cval.ty = st.mk_pi(x, bool, of, is);
            }
        });
        assert_eq!(data, Some(Ended::Left));
        // a type that's a definition, which is itself
        let itself = with_another("Yes.by_its_type", "Is", |c, st| {
            let of = con(st, "Is", &[]);
            is(c, of);
        });
        assert_eq!(itself, Some(Ended::Left));
        // one that goes by what's known here, or by a field of that, which has none
        for (field, want) in [(false, Ended::True), (true, Ended::Left)] {
            let known = with_others("Yes.by_a_known", &["said7", "zero7"], |c, st| {
                let b = st.mk_bvar(0);
                let mut t = if st.name_to_string(c.name()) == "said7" {
                    let ConstantInfo::Axiom(a) = &*c else {
                        unreachable!("an axiom")
                    };
                    // (`Is b (0 = 0)`)
                    let Shape::Pi(_, of) = st.expr(a.cval.ty).shape() else {
                        unreachable!("a function")
                    };
                    let Shape::App(_, zero) = st.expr(of).shape() else {
                        unreachable!("a proposition of two arguments")
                    };
                    let p = st.mk_name_from_dotted("P");
                    let read = if field { st.mk_proj(p, 0, b) } else { b };
                    let of = con(st, "Is", &[]);
                    st.mk_apps(of, &[read, zero])
                } else {
                    let said = con(st, "said7", &[]);
                    let (of, said) = (con(st, "SameZero", &[]), st.mk_app(said, b));
                    let a = con(st, "number4", &[]);
                    st.mk_apps(of, &[a, said])
                };
                let (bool, is_it) = (con(st, "Bool", &[]), slean_term::BinderInfo::Default);
                t = st.mk_pi(NameId::ANONYMOUS, bool, t, is_it);
                is(c, t);
            });
            assert_eq!(known, Some(want), "a field: {field}");
        }
        // and one that comes to another proposition
        let another = with_another("Yes.by_its_type", "Is", |c, st| {
            let (bool, prop) = (con(st, "Bool", &[]), st.mk_sort(LevelId::ZERO));
            let one = st.mk_succ(LevelId::ZERO);
            let (eq, nat, five) = (con(st, "Eq", &[one]), con(st, "Nat", &[]), number(st, 5));
            let (x, of) = (NameId::ANONYMOUS, st.mk_apps(eq, &[nat, five, five]));
            let of = st.mk_lam(x, prop, of, slean_term::BinderInfo::Default);
            is(c, st.mk_lam(x, bool, of, slean_term::BinderInfo::Default));
        });
        assert_eq!(another, Some(Ended::Left));
        // or to another type of the same arguments: `number4` says that it's of `Same Nat 0 0`
        for (of, want) in [("Same", Ended::True), ("AtZero", Ended::Left)] {
            let named = with_others("Yes.by_its_type", &["Is", "number4"], |c, st| {
                if let ConstantInfo::Axiom(_) = c {
                    return is(c, same(st, "Same", 0, 0));
                }
                let (bool, prop) = (con(st, "Bool", &[]), st.mk_sort(LevelId::ZERO));
                let (x, of) = (NameId::ANONYMOUS, same(st, of, 0, 0));
                let of = st.mk_lam(x, prop, of, slean_term::BinderInfo::Default);
                is(c, st.mk_lam(x, bool, of, slean_term::BinderInfo::Default));
            });
            assert_eq!(named, Some(want), "{of}");
        }
        // of two texts that are one literal the second one's rule, too, has to take as many fields as there are: here `fun x y => a`
        for (nfields, want) in [(2, Ended::True), (1, Ended::Left)] {
            let two = with_others("Yes.by_two", &["Yes.by_two", "U.rec"], |c, st| match c {
                ConstantInfo::Rec(r) => {
                    let bool = con(st, "Bool", &[]);
                    let rhs = (0..5).fold(st.mk_bvar(3), |e, _| {
                        st.mk_lam(NameId::ANONYMOUS, bool, e, slean_term::BinderInfo::Default)
                    });
                    r.rules.truncate(1);
                    r.rules[0].ctor = st.mk_name_from_dotted("String.ofByteArray");
                    (r.rules[0].nfields, r.rules[0].rhs) = (nfields, rhs);
                }
                c => {
                    let (two, text) = (con(st, "twoTexts", &[]), st.mk_str_lit("ab"));
                    is(c, st.mk_apps(two, &[text, text]));
                }
            });
            assert_eq!(two, Some(want), "{nfields}");
        }
        // `K` on data: any value is the first constructor, as its type is that one's
        for (q, want) in [("named", Ended::False), ("as_function", Ended::Left)] {
            let k = with_another(&format!("Yes.{q}"), "T.rec", |c, _| {
                rec(c, &|r| r.k = true);
            });
            assert_eq!(k, Some(want), "{q}");
        }
        // and a rule of `K`'s that takes a field
        let field = with_another("Yes.like", "Same.rec", |c, _| {
            rec(c, &|r| r.rules[0].nfields = 1)
        });
        assert_eq!(field, Some(Ended::Left));
        // (by types the machine goes on over some of these where the kernel doesn't, and each of those imports is found to be wrong)
        println!("found right and wrong: {:?}", FOUND.get());
    }

    /// spec 014 FR111: a function in which so many terms are unfolded as there may be goes on with a call, and that may be the last thing that it does. Here each `fun b => b` around
    /// `handsOn true` is one more, and with 200 of them (`UNFOLDS`) the next one's argument is a term that nobody has unfolded.
    #[test]
    fn what_a_function_has_no_room_for_is_called() {
        for around in [1, 199, 200, 201, 230] {
            let of = with_another("Yes.bound", "Yes.bound", |c, st| {
                let [bool, hands, yes] = ["Bool", "handsOn", "Bool.true"].map(|n| {
                    let n = st.mk_name_from_dotted(n);
                    st.mk_const(n, LevelsId::EMPTY)
                });
                let x = st.mk_bvar(0);
                let fun = |st: &mut slean_term::Builder<'_>, b| {
                    st.mk_lam(NameId::ANONYMOUS, bool, b, BinderInfo::Default)
                };
                let same = fun(st, x);
                let mut e = st.mk_app(hands, x);
                for _ in 0..around {
                    e = st.mk_app(same, e);
                }
                let f = fun(st, e);
                if let ConstantInfo::Defn(d) = c {
                    d.value = st.mk_app(f, yes);
                }
            });
            assert_eq!(of, Some(Ended::True), "{around}");
        }
    }

    /// spec 014 FR111: a `String` of one's own can have several constructors, and each literal is the one that `String.ofList` gives for its characters,
    /// whichever text was looked at before. (soundness-redteam, Dec 29, 2026: the machine gave every text the number of the first one's constructor, so
    /// `isA "" && isA "x"` was `true` where `"x"` is another one, and `False` went through.) Here the empty text is one constructor and any other text another one,
    /// both with two fields.
    #[test]
    fn each_text_is_the_constructor_that_it_comes_to() {
        type St<'a, 'b> = &'a mut slean_term::Builder<'b>;
        const FIRST: &str = "String.ofByteArray";
        const SECOND: &str = "P2.mk";
        fn con(st: St<'_, '_>, n: &str, ls: &[LevelId]) -> ExprId {
            let (n, ls) = (st.mk_name_from_dotted(n), st.intern_levels(ls));
            st.mk_const(n, ls)
        }
        // (nothing goes by a variable's type)
        fn funs(st: St<'_, '_>, n: usize, e: ExprId) -> ExprId {
            let ty = con(st, "Bool", &[]);
            (0..n).fold(e, |e, _| {
                st.mk_lam(NameId::ANONYMOUS, ty, e, BinderInfo::Default)
            })
        }
        // whether the text is the first constructor
        fn is_first(st: St<'_, '_>, text: &str) -> ExprId {
            let one = st.mk_succ(LevelId::ZERO);
            let (rec, string) = (con(st, "String.rec", &[one]), con(st, "String", &[]));
            let motive = con(st, "Bool", &[]);
            let motive = st.mk_lam(NameId::ANONYMOUS, string, motive, BinderInfo::Default);
            let [yes, no] = ["Bool.true", "Bool.false"].map(|b| {
                let b = con(st, b, &[]);
                funs(st, 2, b)
            });
            let text = st.mk_str_lit(text);
            st.mk_apps(rec, &[motive, yes, no, text])
        }
        // whether each of these is the first one, where any text with characters is the second one, or comes to that literal
        let of = |literal: Option<&str>, texts: &[&str]| {
            let those = [
                "Yes.by_two",
                "String",
                SECOND,
                "String.rec",
                "String.ofList",
            ];
            with_others("Yes.by_two", &those, |c, st| match c {
                // `if isFirst a then (if isFirst b then … else false) else false`
                ConstantInfo::Defn(d) if st.name_to_string(d.cval.name) == "Yes.by_two" => {
                    let one = st.mk_succ(LevelId::ZERO);
                    let (rec, bool) = (con(st, "Bool.rec", &[one]), con(st, "Bool", &[]));
                    let motive = st.mk_lam(NameId::ANONYMOUS, bool, bool, BinderInfo::Default);
                    let [no, yes] = ["Bool.false", "Bool.true"].map(|b| con(st, b, &[]));
                    d.value = texts.iter().rev().fold(yes, |then, text| {
                        let is = is_first(st, text);
                        st.mk_apps(rec, &[motive, no, then, is])
                    });
                }
                // the characters by a recursor: the first constructor for none of them, the second one or a literal for any
                ConstantInfo::Defn(d) => {
                    let one = st.mk_succ(LevelId::ZERO);
                    let (rec, char) = (
                        con(st, "List.rec", &[one, LevelId::ZERO]),
                        con(st, "Char", &[]),
                    );
                    let string = con(st, "String", &[]);
                    let motive = funs(st, 1, string);
                    let [none, any] = [(FIRST, 0), (SECOND, 3)].map(|(c, n)| {
                        let (c, zero) = (con(st, c, &[]), st.mk_nat_small(0));
                        let c = match literal.filter(|_| n > 0) {
                            Some(text) => st.mk_str_lit(text),
                            None => st.mk_apps(c, &[zero, zero]),
                        };
                        funs(st, n, c)
                    });
                    let chars = st.mk_bvar(0);
                    let e = st.mk_apps(rec, &[char, motive, none, any, chars]);
                    d.value = funs(st, 1, e);
                }
                ConstantInfo::Induct(t) => t.ctors.push(st.mk_name_from_dotted(SECOND)),
                ConstantInfo::Ctor(k) => {
                    (k.induct, k.cidx) = (st.mk_name_from_dotted("String"), 1);
                }
                ConstantInfo::Rec(r) => {
                    let second = st.mk_name_from_dotted(SECOND);
                    r.num_minors = 2;
                    // (of its type only this counts: what it's for, behind so many arguments)
                    let (sort, string) = (st.mk_sort(LevelId::ZERO), con(st, "String", &[]));
                    r.cval.ty = [sort, sort, sort, string]
                        .iter()
                        .rev()
                        .fold(sort, |ty, of| {
                            st.mk_pi(NameId::ANONYMOUS, *of, ty, BinderInfo::Default)
                        });
                    r.rules = [(r.rules[0].ctor, 3), (second, 2)]
                        .map(|(ctor, minor)| {
                            let args = [st.mk_bvar(1), st.mk_bvar(0)];
                            let minor = st.mk_bvar(minor);
                            let rhs = st.mk_apps(minor, &args);
                            slean_term::decl::RecursorRule {
                                ctor,
                                nfields: 2,
                                rhs: funs(st, 5, rhs),
                            }
                        })
                        .to_vec();
                }
                _ => unreachable!("one of the five"),
            })
        };
        for (literal, texts, want) in [
            (None, &["", ""][..], Ended::True),
            (None, &["x"], Ended::False),
            (None, &["", "x"], Ended::False),
            (None, &["x", ""], Ended::False),
            (None, &["", "", "ab", ""], Ended::False),
            // (official Lean's kernel takes a literal apart once: one that comes to another literal is no constructor)
            (Some(""), &["", ""], Ended::True),
            (Some(""), &["x"], Ended::Left),
            (Some(""), &["", "x"], Ended::Left),
        ] {
            let ended = of(literal, texts);
            assert_eq!(ended, Some(want), "{literal:?}, {texts:?}");
        }
    }

    /// spec 014 FR116: a text's literal is the same as the constructor that it comes to only where that's its type's only one, and never as another literal: there Lean's kernel doesn't find
    /// the two equal. (`oracle kernel-fuzz` found that, Dec 31, 2026, before any of this had landed: of 5,000 questions 7 were `true` here, and neither `true` nor `false` in Lean.)
    #[test]
    fn a_text_is_the_same_as_the_only_constructor_alone() {
        // `go a b h`, for two texts: `ofList` is `String.ofList ['a', 'b']`
        type Text = fn(&mut slean_term::Builder<'_>, ExprId) -> ExprId;
        let ab: Text = |st, _| st.mk_str_lit("ab");
        let ac: Text = |st, _| st.mk_str_lit("ac");
        let of_list: Text = |_, of_list| of_list;
        let handed: Text = |st, e| {
            let hands = st.mk_name_from_dotted("handsS");
            let hands = st.mk_const(hands, LevelsId::EMPTY);
            st.mk_app(hands, e)
        };
        // (the last one: whether `String` has another constructor, too)
        for (a, b, is_handed, has_two, want) in [
            (ab, ab, true, false, Ended::True),
            (of_list, of_list, true, false, Ended::True),
            (ab, of_list, false, false, Ended::True),
            (of_list, ab, false, false, Ended::True),
            (ab, ac, false, false, Ended::Left),
            (ab, ab, true, true, Ended::True),
            (of_list, of_list, true, true, Ended::True),
            (ab, of_list, false, true, Ended::Left),
            (of_list, ab, false, true, Ended::Left),
        ] {
            let those = &["Yes.two_texts", "String"][..1 + usize::from(has_two)];
            let ends = where_leans([true; 2], "Yes.two_texts", those, |c, st| {
                let d = match c {
                    ConstantInfo::Defn(d) => d,
                    ConstantInfo::Induct(t) => {
                        t.ctors.push(st.mk_name_from_dotted("P2.mk"));
                        return;
                    }
                    _ => unreachable!("a definition or a type"),
                };
                // (`texts "ab" (String.ofList ['a', 'b'])`)
                let Shape::App(_, list) = st.expr(d.value).shape() else {
                    unreachable!("two texts")
                };
                let one = st.mk_succ(LevelId::ZERO);
                let one = st.intern_levels(&[one]);
                let (go, any) = (
                    st.mk_name_from_dotted("go"),
                    st.mk_name_from_dotted("anyOne"),
                );
                let string = st.mk_name_from_dotted("String");
                let string = st.mk_const(string, LevelsId::EMPTY);
                let (go, any) = (st.mk_const(go, one), st.mk_const(any, LevelsId::EMPTY));
                let (a, b) = (a(st, list), b(st, list));
                let b = if is_handed { handed(st, b) } else { b };
                let h = st.mk_apps(any, &[string, a, b]);
                d.value = st.mk_apps(go, &[string, a, b, h]);
            });
            assert_eq!(ends, [Some(Ended::Left), Some(want)], "{has_two}");
        }
    }

    /// spec 014 FR111: the kernel has rules of its own for some names, whatever constant has them: an import can give one to anything. Such a constant is
    /// the kernel's, but for Lean's own.
    #[test]
    fn a_name_that_the_kernel_goes_by_is_known_only_where_it_is_leans() {
        let named = |name: &str| {
            // (the quotients' own of that name, if it's one of these, has another one)
            let those = ["mine", "Yes.bound", name];
            let those = &those[..if name == "mine" { 2 } else { 3 }];
            with_others("Yes.bound", those, |c, st| {
                let n = st.mk_name_from_dotted(name);
                let d = match c {
                    ConstantInfo::Defn(d) => d,
                    ConstantInfo::Quot(q) => {
                        q.cval.name = st.mk_name_str(n, "own");
                        return;
                    }
                    _ => unreachable!("a definition, or a quotient's"),
                };
                if st.name_to_string(d.cval.name) == "mine" {
                    d.cval.name = n;
                } else {
                    let yes = st.mk_name_from_dotted("Bool.true");
                    let [f, yes] = [n, yes].map(|n| st.mk_const(n, LevelsId::EMPTY));
                    d.value = st.mk_app(f, yes);
                }
            })
        };
        assert_eq!(named("mine"), Some(Ended::True));
        for n in ["Quot.lift", "Quot.ind"] {
            assert_eq!(named(n), Some(Ended::Left), "{n}");
        }
        let numbers = |leans| where_leans(leans, "Yes.numbers", &[], |_, _| {})[0];
        assert_eq!(numbers([true, true]), Some(Ended::True));
        assert_eq!(numbers([true, false]), Some(Ended::Left));
        let zero = |leans| {
            where_leans(leans, "Yes.stands", &["Yes.stands", "T.rec"], |c, st| {
                let zero = st.mk_name_from_dotted("Nat.zero");
                match c {
                    ConstantInfo::Rec(r) => {
                        r.rules.truncate(1);
                        r.rules[0].ctor = zero;
                    }
                    ConstantInfo::Defn(d) => {
                        let zero = st.mk_const(zero, LevelsId::EMPTY);
                        let Shape::App(f, _) = st.expr(d.value).shape() else {
                            unreachable!("a recursor with its arguments")
                        };
                        d.value = st.mk_app(f, zero);
                    }
                    _ => unreachable!("a definition or a recursor"),
                }
            })[0]
        };
        assert_eq!(zero([false, false]), Some(Ended::Left));
    }

    /// spec 014 FR111: a quotient's function is asked for the value that the quotient was made of, where the constants are the quotients' own, as Lean's kernel goes by them: `Quot.lift`
    /// takes `Quot.mk` with its three arguments, and nobody takes a field of it.
    #[test]
    fn a_quotient_is_taken_as_the_kernel_takes_it() {
        use slean_term::decl::QuotKind;
        const Q: &str = "Yes.quotients";
        assert_eq!(with_others(Q, &[], |_, _| {}), Some(Ended::True));
        // another constant of the quotients' in their places
        for (of, kind) in [
            ("Quot.mk", QuotKind::Ind),
            ("Quot.mk", QuotKind::Lift),
            ("Quot.mk", QuotKind::Type),
            ("Quot.lift", QuotKind::Ind),
            ("Quot.lift", QuotKind::Ctor),
        ] {
            let other = with_another(Q, of, |c, _| match c {
                ConstantInfo::Quot(q) => q.kind = kind,
                _ => unreachable!("a quotient's"),
            });
            assert_eq!(other, Some(Ended::Left), "{of}: {kind:?}");
        }
        // an axiom, and a definition: it's unfolded, and what comes out is no quotient
        for is_unfolded in [false, true] {
            let other = with_another(Q, "Quot.mk", |c, st| {
                let cval = c.cval().clone();
                let a = st.mk_bvar(0);
                let (n, given) = (NameId::ANONYMOUS, slean_term::BinderInfo::Default);
                let sort = st.mk_sort(LevelId::ZERO);
                let value = (0..3).fold(a, |b, _| st.mk_lam(n, sort, b, given));
                *c = match is_unfolded {
                    false => ConstantInfo::Axiom(slean_term::decl::AxiomVal {
                        cval,
                        is_unsafe: false,
                    }),
                    true => ConstantInfo::Defn(slean_term::decl::DefinitionVal {
                        cval,
                        value,
                        hints: slean_term::decl::ReducibilityHints::Abbrev,
                        safety: slean_term::decl::DefinitionSafety::Safe,
                        all: Vec::new(),
                    }),
                };
            });
            assert_eq!(other, Some(Ended::Left), "unfolded: {is_unfolded}");
        }
        // a type that has too few binders for its arguments
        let short = with_another(Q, "Quot.lift", |c, st| match c {
            ConstantInfo::Quot(q) => q.cval.ty = st.mk_sort(LevelId::ZERO),
            _ => unreachable!("a quotient's"),
        });
        assert_eq!(short, Some(Ended::Left));
        // `Quot.mk` with an argument more or less, and a field of one, that stands there and by a variable
        type St<'a, 'b> = &'a mut slean_term::Builder<'b>;
        let con = |st: St<'_, '_>, n: &str| {
            let n = st.mk_name_from_dotted(n);
            st.mk_const(n, LevelsId::EMPTY)
        };
        for (args, field, by_a_variable, want) in [
            (3, false, false, Ended::True),
            (4, false, false, Ended::Left),
            (2, false, false, Ended::Left),
            (3, false, true, Ended::True),
            (4, false, true, Ended::Left),
            (3, true, false, Ended::Left),
            (3, true, true, Ended::Left),
        ] {
            let ended = with_another("Yes.quotient", "Yes.quotient", |c, st| {
                let ConstantInfo::Defn(d) = c else {
                    unreachable!("a definition")
                };
                let one = st.mk_succ(LevelId::ZERO);
                let (mk, one) = (st.mk_name_from_dotted("Quot.mk"), st.intern_levels(&[one]));
                let (mk, nat, three) = (st.mk_const(mk, one), con(st, "Nat"), st.mk_nat_small(3));
                let made = st.mk_apps(mk, &[nat, nat, three, three][..args]);
                let of = if by_a_variable { st.mk_bvar(0) } else { made };
                let quot = st.mk_name_from_dotted("Quot");
                let is = match field {
                    true => st.mk_proj(quot, 0, of),
                    false => {
                        let get = con(st, "QN.get");
                        st.mk_app(get, of)
                    }
                };
                let beq = con(st, "Nat.beq");
                let is = st.mk_apps(beq, &[is, three]);
                d.value = match by_a_variable {
                    true => {
                        let given = slean_term::BinderInfo::Default;
                        let f = st.mk_lam(NameId::ANONYMOUS, nat, is, given);
                        st.mk_app(f, made)
                    }
                    false => is,
                };
            });
            let which =
                format!("{args} arguments, a field: {field}, by a variable: {by_a_variable}");
            assert_eq!(ended, Some(want), "{which}");
        }
    }

    /// spec 014 FR111: an operation on long numbers counts what it reads, also where it makes no number of them. (perf-jit, Dec 29, 2026: `Nat.beq` and
    /// `Nat.ble` counted for one step however long the two were, so a program that compares two for each element of a list had more than its turns.)
    #[test]
    fn an_operation_on_long_numbers_counts_what_it_reads() {
        const LIMBS: usize = 1 << 12;
        each_closed_bool(|name, machine, w| {
            if name != "Yes.numbers" {
                return;
            }
            let long = Natural::from_limbs(vec![7; LIMBS]);
            for op in NAT_OPS {
                let mut m = machine(w, true);
                let [x, y] = [&long, &(&long + &Natural::ONE)]
                    .map(|n| m.number(n).expect("few enough limbs"));
                let before = m.steps;
                // (a shift by so much, or such a power, is the kernel's to refuse)
                if m.op(op, x, y).is_some() {
                    assert!(
                        m.steps - before >= (2 * LIMBS / WORDS) as u64,
                        "{op:?}: {} steps",
                        m.steps - before
                    );
                } else {
                    assert!(matches!(op, NatOp::Shl | NatOp::Pow), "{op:?}");
                }
            }
        });
    }

    /// spec 014 FR111: whoever makes the instructions counts what a term is gone through for, however few of them come out: an import can have an application of
    /// any length, as many binders, and metadata as deep, at every place where one is looked at.
    #[test]
    fn what_is_gone_through_for_the_instructions_is_counted() {
        const LONG: usize = 1 << 13;
        const PLACES: u64 = 1 << 7;
        /// A type that is `Nat`, or functions to it, and so long.
        type Long = fn(&mut Local<'_>, ExprId, usize) -> ExprId;
        fn binders(st: &mut Local<'_>, nat: ExprId, n: usize) -> ExprId {
            (0..n).fold(nat, |t, _| {
                st.mk_pi(NameId::ANONYMOUS, nat, t, BinderInfo::Default)
            })
        }
        fn arguments(st: &mut Local<'_>, nat: ExprId, n: usize) -> ExprId {
            let f = (0..n).fold(nat, |b, _| {
                st.mk_lam(NameId::ANONYMOUS, nat, b, BinderInfo::Default)
            });
            let zero = st.mk_nat_small(0);
            st.mk_apps(f, &vec![zero; n])
        }
        fn metadata(st: &mut Local<'_>, nat: ExprId, n: usize) -> ExprId {
            (0..n).fold(nat, |t, _| st.mk_mdata(MDataId(0), t))
        }
        /// `Nat.beq (Lst.sum (Lst.map (fun _ : of => k) Lst.nil) k) k`.
        fn question(st: &mut Local<'_>, of: ExprId, nat: ExprId, k: u64) -> ExprId {
            let mut constant = |name: &str, ls| {
                let name = st.mk_name_from_dotted(name);
                st.mk_const(name, ls)
            };
            let [beq, sum, map] =
                ["Nat.beq", "Lst.sum", "Lst.map"].map(|c| constant(c, LevelsId::EMPTY));
            let zero = st.intern_levels(&[LevelId::ZERO]);
            let nil = st.mk_name_from_dotted("Lst.nil");
            let nil = st.mk_const(nil, zero);
            let nil = st.mk_app(nil, of);
            let k = st.mk_nat_small(k);
            let f = st.mk_lam(NameId::ANONYMOUS, of, k, BinderInfo::Default);
            let list = st.mk_apps(map, &[of, nat, f, nil]);
            let sum = st.mk_apps(sum, &[list, k]);
            st.mk_apps(beq, &[sum, k])
        }
        let ways: [(&str, Long); 3] = [
            ("binders", binders),
            ("arguments", arguments),
            ("metadata", metadata),
        ];
        each_closed_bool(|name, _, w| {
            if name != "Yes.numbers" {
                return;
            }
            for (what, long) in ways {
                let steps = [0, LONG].map(|n| {
                    let names = Names::new(w.st_mut());
                    let ops = nat_ops(&names).into_iter().zip(NAT_OPS).collect();
                    let own = Own {
                        nat: true,
                        strings: true,
                        ops,
                        by_types: false,
                    };
                    let st = w.st_mut();
                    let [nat, bool_, yes] = [names.nat, names.bool_, names.bool_true]
                        .map(|c| st.mk_const(c, LevelsId::EMPTY));
                    let of = long(st, nat, n);
                    // (`Bool.rec e e c`: `e` either way, and `c` is computed)
                    let rec = st.mk_name_from_dotted("Bool.rec");
                    let one = st.mk_succ(LevelId::ZERO);
                    let one = st.intern_levels(&[one]);
                    let rec = st.mk_const(rec, one);
                    let motive = st.mk_lam(NameId::ANONYMOUS, bool_, bool_, BinderInfo::Default);
                    let all = (0..PLACES).fold(yes, |e, k| {
                        let c = question(st, of, nat, k);
                        st.mk_apps(rec, &[motive, e, e, c])
                    });
                    let mut m = Machine::new(w, names, own, all);
                    assert_eq!(m.go(w, u64::MAX), Some(Ended::True), "{what}");
                    m.steps
                });
                let more = steps[1] - steps[0];
                // (at half of the places at least)
                assert!(
                    more >= PLACES / 2 * (LONG / WORDS) as u64,
                    "{what}: {steps:?}"
                );
            }
        });
    }

    /// spec 014 FR111: what nobody needs any more goes: after each step the machine holds no more than twice what was left at the last copy, and the words of
    /// the largest table of calls, and what one step makes. And where it would come to more words than it can number, it gives up, whatever the answer is.
    #[test]
    fn the_machine_lets_go_of_what_nobody_needs() {
        each_closed_bool(|name, machine, w| {
            if name != "Yes.long" {
                return;
            }
            let (mut m, mut copies, mut held) = (machine(w, true), 0, 0);
            let ended = loop {
                let (full, before) = (m.full, m.words());
                let ended = m.go(w, m.steps + 1);
                copies += usize::from(m.full != full);
                held = held.max(m.words());
                assert!(
                    m.words() < before.max(full) + (1 << 10),
                    "{} words",
                    m.words()
                );
                if let Some(ended) = ended {
                    break ended;
                }
            };
            assert_eq!(ended, Ended::True);
            assert!(
                copies > 0 && held < 3 * CALLS,
                "{copies} copies, {held} words"
            );
            let mut m = machine(w, true);
            m.most = CALLS;
            assert_eq!(m.go(w, u64::MAX), Some(Ended::Left));
        });
    }

    /// spec 014 FR111: an object's length and its marks are what they were, up to the longest there is. A number that would be longer is the kernel's: cut
    /// to the bits that there are, 2 ^ (2 ^ 32 - 1) was 0.
    #[test]
    fn an_objects_header_holds_its_length() {
        for words in [0, 1, 12, MOST_WORDS - 1] {
            let h = header(Kind::Number, u32::MAX, words);
            assert_eq!(h & (CLOSED | BEGUN | SEEN), 0);
            for marks in [0, CLOSED, BEGUN, SEEN, CLOSED | BEGUN | SEEN] {
                assert_eq!(parts(h | marks), (Kind::Number, u32::MAX, words));
            }
        }
        assert!(std::panic::catch_unwind(|| header(Kind::Number, 0, MOST_WORDS)).is_err());
        each_closed_bool(|name, machine, w| {
            if name == "Yes.succ" {
                // (nobody reads its limbs: they take no memory)
                let mut limbs = vec![0; MOST_WORDS];
                limbs[MOST_WORDS - 1] = 1 << 63;
                assert_eq!(machine(w, true).number(&Natural::from_limbs(limbs)), None);
            }
        });
    }
}
