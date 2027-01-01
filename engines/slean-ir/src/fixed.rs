//! spec 015 FR9: which of a program's constants have one value for good. A closed term that Lean's compiler took out of a function can read
//! something that's another the next time (`unsafeBaseIO ref.get`), or make a reference: stock Lean's interpreter computes it anew for each
//! call from outside. Nearly all others are built of literals and of one another, and for these one value, computed once, is as good. Which
//! they are is worked out from all the code that computing one can run.
//!
//! Compiled code doesn't know which call from outside it's in. So a function that can come to one of the others stays with the interpreter.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use slean_base::mem::for_the_process;
use slean_base::sync::OnceLock;

use crate::code::{Body, Code, Ex, FxMap, FxSet, HERE, Op, name_of};
use crate::jit::JitEnv;
use crate::name::{Name, Owner};
use crate::types::*;

/// Functions of the runtime that [`crate::c_fn::CFn`] doesn't list and that give the same for the same arguments, and run none of Lean's code.
/// (A panic is one of them. A constant that said its message as it was computed is another each time all the same: [`Noted::panics`].)
const SAME_EACH_TIME: &[&str] = &[
    "lean_array_mk",
    "lean_array_propagate_mark",
    "lean_array_to_list",
    "lean_expr_abstract",
    "lean_expr_abstract_range",
    "lean_expr_data",
    "lean_expr_eqv",
    "lean_expr_has_loose_bvar",
    "lean_expr_instantiate",
    "lean_expr_instantiate1",
    "lean_expr_instantiate_range",
    "lean_expr_instantiate_rev",
    "lean_expr_instantiate_rev_range",
    "lean_expr_lift_loose_bvars",
    "lean_expr_lower_loose_bvars",
    "lean_expr_mk_app_data",
    "lean_expr_mk_data",
    "lean_expr_quick_lt",
    "lean_float32_of_nat",
    "lean_float_of_nat",
    "lean_float_to_string",
    "lean_int_div_exact",
    "lean_io_error_to_string",
    "lean_level_eq",
    "lean_level_mk_data",
    "lean_mk_array",
    "lean_mk_io_user_error",
    "lean_name_eq",
    "lean_nat_div_exact",
    "lean_obj_tag_nat",
    "lean_panic_fn_borrowed",
    "lean_string_capitalize",
    "lean_string_compare",
    "lean_string_contains",
    "lean_string_drop",
    "lean_string_dropright",
    "lean_string_from_utf8_unchecked",
    "lean_string_front",
    "lean_string_intercalate",
    "lean_string_is_valid_pos",
    "lean_string_isempty",
    "lean_string_isprefixof",
    "lean_string_memcmp",
    "lean_string_mk",
    "lean_string_of_usize",
    "lean_string_offsetofpos",
    "lean_string_pos_min",
    "lean_string_pos_sub",
    "lean_string_posof",
    "lean_string_pushn",
    "lean_string_to_utf8",
    "lean_string_trim",
    "lean_string_validate_utf8",
    "lean_substring_beq",
    "lean_substring_drop",
    "lean_substring_extract",
    "lean_substring_front",
    "lean_substring_get",
    "lean_substring_isempty",
    "lean_substring_prev",
    "lean_substring_tostring",
    "lean_system_platform_emscripten",
    "lean_system_platform_nbits",
    "lean_system_platform_osx",
    "lean_system_platform_windows",
    "lean_thunk_pure",
    "lean_uint16_of_nat_mk",
    "lean_uint32_of_nat_mk",
    "lean_uint64_of_nat_mk",
    "lean_uint8_of_nat_mk",
    "lean_usize_of_nat_mk",
];

/// Functions that run a closure that they get, or keep it for later, and are the same each time where it is.
const RUNS_CLOSURES: &[&str] = &[
    "lean_find_expr",
    "lean_mk_thunk",
    "lean_replace_expr",
    "lean_string_any",
    "lean_string_foldl",
    "lean_string_nextwhile",
    "lean_substring_all",
    "lean_substring_takewhile",
    "lean_thunk_get_own",
];

/// The most functions whose code is looked at for one constant.
const MOST: usize = 4096;

/// What it costs to look at the code of a function for the first time, and to come to one again, in objects that a program makes in that time.
const LOOK: u64 = 160;
const MEET: u64 = 16;

/// What a body names, each name as the function that it means there, whether it applies an object, and whether it makes a place, of which it tells each time
/// ([`crate::places::makes_one`]).
#[derive(Default, Debug)]
struct Does {
    calls: Vec<Name>,
    closes: Vec<Name>,
    applies: bool,
    makes_a_place: bool,
}

impl Does {
    /// Of a body that the interpreter runs: the names in it are the functions already.
    fn of_code(b: &Body) -> Does {
        let mut does = Does::default();
        b.for_each_op(&mut |op| match op {
            Op::Let(_, _, Ex::Fap(f, ..) | Ex::Const(f)) => does.calls.push(name_of(*f).clone()),
            Op::Let(_, _, Ex::Pap(f, _)) => does.closes.push(name_of(*f).clone()),
            Op::Let(_, _, Ex::Ap(..)) => does.applies = true,
            Op::PlaceMade | Op::MadeAnew(_) | Op::SetAnew(_) => does.makes_a_place = true,
            _ => {}
        });
        does
    }

    fn of(b: &FnBody, whose: Option<Owner>, to: &mut Does) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::Fap(f, _)) => to.calls.push(f.used_by(whose)),
                Instr::Vdecl(_, _, Expr::Pap(f, _)) => to.closes.push(f.used_by(whose)),
                Instr::Vdecl(_, _, Expr::Ap(..)) => to.applies = true,
                Instr::Vdecl(_, _, Expr::Ctor(c, _) | Expr::Reuse(_, c, ..)) => {
                    to.makes_a_place |= crate::places::makes_one(c);
                }
                Instr::Jdecl(_, _, b) => Does::of(b, whose, to),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            alts.iter().for_each(|a| Does::of(a.body(), whose, to));
        }
    }
}

/// What a function or constant is, for whoever goes through the code that something can run.
#[derive(Debug)]
enum Is {
    /// A constant that an initializer sets.
    Set,
    /// One of the runtime's functions that's the same each time.
    Same,
    /// One of those that run a closure or keep it.
    RunsClosures,
    /// One that nothing is known of.
    Other,
    Constant(Does),
    Function(Does),
}

/// What computing a constant gives each time.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Gives {
    /// The same, and nothing that can be run of it gives another one.
    Same,
    /// The same, but it holds a closure, or what an initializer made, that wasn't looked at: computing it runs nothing of the kind.
    Holds,
    /// Maybe something else, or an object with a state of its own.
    Another,
}

/// What was worked out of a function or constant of an import, or of Lean's own library, kept with its code.
#[derive(Default, Debug)]
pub(crate) struct Noted {
    is: OnceLock<Arc<Is>>,
    gives: OnceLock<Gives>,
    /// It comes to no constant that isn't the same each time ([`comes_to`]).
    comes_to_none: OnceLock<()>,
    /// This constant said a panic's message as it was computed, or read one that had.
    panics: OnceLock<()>,
    /// [`tells`] and [`holds_one_that_tells`].
    tells: OnceLock<bool>,
    holds: OnceLock<bool>,
    /// What it has cost so far to compute this constant again ([`Noted::is_computed_again`]).
    again: AtomicU64,
}

impl Noted {
    /// Whether this constant has one value for good, if somebody worked it out.
    pub(crate) fn is_fixed(&self) -> Option<bool> {
        self.gives().map(|gives| gives != Gives::Another)
    }

    fn gives(&self) -> Option<Gives> {
        match self.panics() {
            true => Some(Gives::Another),
            false => self.gives.get().copied(),
        }
    }

    /// Whether this constant of an import has one value for good, where that's known or it's time to ask: it was computed again at the cost of `cost` objects.
    /// `asks` says it if that costs no more than it's told ([`is_fixed_within`]), and if it can be said yet.
    ///
    /// Most constants are computed in less than a microsecond, and to ask whether one stays can take a thousand times as long. So it's asked where the cost
    /// of computing it again comes to the next power of two, and may cost as much as that has: all questions together cost no more than three times that. No
    /// clock is asked: what's looked up on the way would be another thing in another run, and with it what the run says that it asked its imports (spec 043
    /// FR34).
    pub(crate) fn is_computed_again(
        &self,
        cost: u64,
        asks: impl FnOnce(u64) -> Option<bool>,
    ) -> Option<bool> {
        if let Some(is) = self.is_fixed() {
            return Some(is);
        }
        let before = self.again.fetch_add(cost, Ordering::Relaxed);
        let now = before + cost;
        let is_time = now >= LOOK && now.leading_zeros() < before.leading_zeros();
        is_time.then(|| asks(now)).flatten()
    }

    pub(crate) fn panics(&self) -> bool {
        self.panics.get().is_some()
    }

    pub(crate) fn has_panicked(&self) {
        let _ = self.panics.set(());
    }
}

/// Whether the names in the body of `code` mean the same in every environment that has it.
fn is_kept(code: &Code) -> bool {
    code.world > HERE || code.is_leans()
}

/// What the function or constant `f` of code `code` is.
fn what(env: &dyn JitEnv, f: &Name, code: Option<&Code>) -> Arc<Is> {
    let look = || Arc::new(look_at(env, f, code));
    match code.filter(|code| is_kept(code)) {
        // (kept with the code, so it's the process's)
        Some(code) => code.noted.is.get_or_init(|| for_the_process(look)).clone(),
        None => look(),
    }
}

/// [`what`], for the first time.
fn look_at(env: &dyn JitEnv, f: &Name, code: Option<&Code>) -> Is {
    // (a loaded library's runs there, whatever is known of it here)
    let ran = code.filter(|code| code.library == 0 && !code.is_extern);
    if let Some((code, body)) = ran.and_then(|code| Some((code, code.body_made()?))) {
        return match code.params.is_empty() {
            true if env.has_init_attr(f) => Is::Set,
            true => Is::Constant(Does::of_code(body)),
            false => Is::Function(Does::of_code(body)),
        };
    }
    let whose = code.and_then(|code| code.names);
    let Some(s) = env.signature(f) else {
        return Is::Other;
    };
    let is_constant = s.params().is_empty();
    if is_constant && env.has_init_attr(f) {
        return Is::Set;
    }
    if s.ext().is_some() {
        return match s.c_function() {
            _ if s.c_fn().is_some() => Is::Same,
            Some(c) if SAME_EACH_TIME.contains(&c) => Is::Same,
            Some(c) if RUNS_CLOSURES.contains(&c) => Is::RunsClosures,
            _ => Is::Other,
        };
    }
    let Some(d) = env.body(f) else {
        return Is::Other;
    };
    let Decl::Fdecl { body, .. } = &*d else {
        return Is::Other;
    };
    let mut does = Does::default();
    Does::of(body, whose, &mut does);
    match is_constant {
        true => Is::Constant(does),
        false => Is::Function(does),
    }
}

/// `f`, or the function that its boxed version runs.
fn unboxed(f: Name) -> Name {
    match f.last_str() == Some("_boxed") {
        true => f.prefix(),
        false => f,
    }
}

/// What computing the constant `c` gives each time, and where that may be something else, a function by which it is.
fn gives(env: &dyn JitEnv, c: &Name) -> (Gives, Option<Name>) {
    gives_within(env, c, u64::MAX).expect("worked out, at any cost")
}

/// [`gives`], if it costs no more than `most` ([`LOOK`]).
fn gives_within(env: &dyn JitEnv, c: &Name, most: u64) -> Option<(Gives, Option<Name>)> {
    let code = env.given(c);
    let (gives, by) = work_out(env, c, most)?;
    if let Some(code) = code.filter(|code| is_kept(code)) {
        let _ = code.noted.gives.set(gives);
    }
    Some((gives, by))
}

/// [`gives_within`], from the code that computing `c` can run.
fn work_out(env: &dyn JitEnv, c: &Name, most: u64) -> Option<(Gives, Option<Name>)> {
    let mut left = most;
    let mut met: FxSet<Name> = FxSet::default();
    let (mut todo, mut closed) = (vec![c.clone()], Vec::new());
    // (what is closed over runs only where something is applied; and what an initializer made can hold any closure)
    let (mut applies, mut set) = (false, None);
    loop {
        let Some(f) = todo.pop() else {
            if applies && !closed.is_empty() {
                todo.append(&mut closed);
                continue;
            }
            return Some(match set {
                Some(f) if applies => (Gives::Another, Some(f)),
                None if closed.is_empty() => (Gives::Same, None),
                _ => (Gives::Holds, None),
            });
        };
        let f = unboxed(f);
        if met.contains(&f) {
            continue;
        }
        if met.len() == MOST {
            return Some((Gives::Another, Some(f)));
        }
        let code = env.given(&f);
        // (another constant that was asked about: a constant gets no closure of this one's)
        let known = code.as_ref().and_then(|code| code.noted.gives());
        match known {
            Some(Gives::Same) => {
                met.insert(f);
                continue;
            }
            Some(Gives::Another) => return Some((Gives::Another, Some(f))),
            Some(Gives::Holds) | None => {}
        }
        // (what was looked at stays known, for the next time)
        let is_known = |code: &Arc<Code>| code.noted.is.get().is_some();
        left = left.checked_sub(match code.as_ref().is_some_and(is_known) {
            true => MEET,
            false => LOOK,
        })?;
        match &*what(env, &f, code.as_deref()) {
            Is::Set => set = Some(f.clone()),
            Is::Same => {}
            Is::RunsClosures => applies = true,
            Is::Other => return Some((Gives::Another, Some(f))),
            Is::Constant(does) | Is::Function(does) if does.makes_a_place => {
                return Some((Gives::Another, Some(f)));
            }
            Is::Constant(does) | Is::Function(does) => {
                applies |= does.applies;
                todo.extend(does.calls.iter().cloned());
                closed.extend(does.closes.iter().cloned());
            }
        }
        met.insert(f);
    }
}

/// Whether the constant of code `code` has one value for good, if that's known, or can be worked out at the cost of `most` objects
/// ([`Noted::is_computed_again`]).
pub fn is_fixed_within(env: &dyn JitEnv, code: &Code, most: u64) -> Option<bool> {
    let asks = || Some(gives_within(env, &code.name, most)?.0 != Gives::Another);
    code.noted.is_fixed().or_else(asks)
}

/// spec 044 FR18: whether evaluating the declaration of code `code` by its name gives every environment that has it the same value, and does nothing else:
/// - a function of Lean's own library: the closure over it holds no environment in stock Lean, where it's compiled code;
/// - a constant of that which slean's program has as a variable, and that no `initialize` sets;
/// - any other constant that's the same each time, all that can be run of it, too, that reads none that an initializer sets, and that holds no closure which could tell whose
///   environment it has ([`holds_one_that_tells`]).
pub fn is_everyones(env: &dyn JitEnv, code: &Code) -> bool {
    if code.library != 0 || !is_kept(code) || code.noted.panics() {
        return false;
    }
    let is_compiled = || !crate::native::of(env, code, None, "interp").is_none();
    match code.params.is_empty() {
        false => code.is_leans(),
        true if env.has_init_attr(&code.name) => false,
        true if code.is_leans() && is_compiled() => true,
        true => gives(env, &code.name).0 == Gives::Same && !holds_one_that_tells(env, &code.name),
    }
}

/// spec 012 FR8: the functions that computing the constant of code `code` can run and that its module's own code names, but isn't: what a file needs besides that module, so that
/// the constant has the value there that it has in any other one. `None` where an initializer has a part in it, or C code of the module's own.
///
/// This goes by the module's own code alone: whichever file asks gets the same. But the others each file has to be asked for. With a module's types alone it has none of its private
/// functions, and an evaluation that comes to one ends with an error there; no [`World`](crate::code::World) tells such a file from one that has the code.
pub fn others_named(env: &dyn JitEnv, code: &Code) -> Option<Vec<Name>> {
    let (mut met, mut others) = (FxSet::default(), Vec::new());
    let mut todo = vec![code.name.clone()];
    while let Some(f) = todo.pop() {
        if !met.insert(f.clone()) {
            continue;
        }
        let Some(its) = env.given(&f).filter(|its| its.world == code.world) else {
            others.push(f);
            continue;
        };
        match &*what(env, &f, Some(&its)) {
            // (asked anew: the code can be another import's, too, which doesn't say of the constant that an initializer sets it)
            Is::Constant(_) if env.has_init_attr(&f) => return None,
            Is::Constant(does) | Is::Function(does) => {
                let all = does.calls.iter().chain(&does.closes);
                todo.extend(all.map(|f| unboxed(f.clone())));
            }
            _ => return None,
        }
    }
    Some(others)
}

/// A constant of the program's that isn't the same each time, and by which function it isn't, that the function `f` can come to: by what it
/// calls, by what it closes over, which whoever gets the closure calls, or by what a constant holds. (One of Lean's own library is a variable
/// in stock Lean's process. What an initializer made was made in a call of its own.)
pub fn comes_to(env: &dyn JitEnv, f: &Name) -> Option<(Name, Name)> {
    let mut met: FxMap<Name, Arc<Code>> = FxMap::default();
    let mut todo = vec![f.clone()];
    while let Some(f) = todo.pop() {
        if met.contains_key(&f) {
            continue;
        }
        let Some(code) = env.given(&f).filter(|code| !code.is_leans()) else {
            continue;
        };
        if code.noted.comes_to_none.get().is_some() {
            continue;
        }
        match &*what(env, &f, Some(&code)) {
            Is::Set | Is::Same | Is::RunsClosures | Is::Other => {}
            is @ (Is::Constant(does) | Is::Function(does)) => {
                if matches!(is, Is::Constant(_))
                    && let (Gives::Another, by) = gives(env, &f)
                {
                    let by = by.unwrap_or_else(|| f.clone());
                    return Some((f, by));
                }
                todo.extend(does.calls.iter().chain(&does.closes).cloned());
            }
        }
        met.insert(f, code);
    }
    // (and so does all that it comes to)
    for code in met.values().filter(|code| is_kept(code)) {
        let _ = code.noted.comes_to_none.set(());
    }
    None
}

/// How the walk of [`finds`] came to a function or constant.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Way {
    /// It's run.
    Runs,
    /// A closure over it is made.
    Closes,
    /// It's run for a constant's value alone, and nobody can tell what else that does ([`Gives`]).
    Computes,
}

/// Whether the function `f` tells evaluations apart: running it can run a closure, one that it's given or finds, or it makes one over a
/// function of which that's so.
///
/// In stock Lean a closure over a function of the program's holds the environment that it was made in, and runs in an evaluation of that: the
/// one that's on, or a new one with constants of its own. Where it runs nobody else's code, nobody can tell which one that was.
pub fn tells(env: &dyn JitEnv, f: &Name) -> bool {
    finds(env, f, Way::Runs)
}

/// Whether the value of the constant `c`, which has one for good, can hold a closure over a function that tells evaluations apart: then each
/// environment has its own.
pub fn holds_one_that_tells(env: &dyn JitEnv, c: &Name) -> bool {
    finds(env, c, Way::Computes)
}

/// [`tells`] and [`holds_one_that_tells`], from all the code that this can come to.
fn finds(env: &dyn JitEnv, f: &Name, way: Way) -> bool {
    let known = |code: &Code, way: Way| match way {
        Way::Runs | Way::Closes => code.noted.tells.get().copied(),
        Way::Computes => code.noted.holds.get().copied(),
    };
    let notes = |code: &Code, way: Way, is: bool| {
        if is_kept(code) {
            let _ = match way {
                Way::Runs | Way::Closes => code.noted.tells.set(is),
                Way::Computes => code.noted.holds.set(is),
            };
        }
    };
    let mut met: FxMap<(Name, Way), Option<Arc<Code>>> = FxMap::default();
    let mut todo = vec![(f.clone(), way)];
    let is = loop {
        let Some((f, way)) = todo.pop() else {
            break false;
        };
        let f = unboxed(f);
        let code = env.given(&f);
        let is_leans = code.as_ref().is_some_and(|code| code.is_leans());
        // (one over a function of Lean's own library holds no environment in stock Lean either, and that makes none over the program's)
        if is_leans && way != Way::Runs {
            continue;
        }
        let way = if way == Way::Closes { Way::Runs } else { way };
        let key = (f, way);
        if met.contains_key(&key) {
            continue;
        }
        match code.as_ref().and_then(|code| known(code, way)) {
            Some(true) => break true,
            Some(false) => continue,
            None => {}
        }
        let is = what(env, &key.0, code.as_deref());
        match &*is {
            // (an initializer's closures were made in a call of its own, for whoever reads them)
            Is::Set | Is::Same => {}
            Is::RunsClosures | Is::Other if way == Way::Runs => break true,
            Is::RunsClosures | Is::Other => {}
            Is::Constant(does) | Is::Function(does) => {
                let way = match &*is {
                    Is::Constant(_) => Way::Computes,
                    _ => way,
                };
                if does.applies && way == Way::Runs {
                    break true;
                }
                todo.extend(does.calls.iter().map(|f| (f.clone(), way)));
                if !is_leans {
                    todo.extend(does.closes.iter().map(|f| (f.clone(), Way::Closes)));
                }
            }
        }
        met.insert(key, code);
    };
    if is {
        if let Some(code) = env.given(&unboxed(f.clone())) {
            notes(&code, way, true);
        }
    } else {
        // (and so is all that it comes to)
        for ((_, way), code) in &met {
            code.iter().for_each(|code| notes(code, *way, false));
        }
    }
    is
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jit::test_env::Decls;

    fn name(f: &str) -> Name {
        Name::from_dotted(f)
    }

    fn calls(f: &str) -> Expr {
        Expr::Fap(name(f), vec![])
    }

    /// The declaration `f` with `params` objects, which binds each of `does` and returns the last.
    fn decl(f: &str, params: u32, does: Vec<Expr>) -> Arc<Decl> {
        let object = |x| Param {
            x,
            borrow: true,
            ty: IrType::Object,
        };
        let last = params + does.len() as u32;
        let bind = |(x, e)| Instr::Vdecl(x, IrType::Object, e);
        Arc::new(Decl::Fdecl {
            name: name(f),
            params: (1..=params).map(object).collect(),
            ty: IrType::Object,
            body: FnBody {
                instrs: (params + 1..).zip(does).map(bind).collect(),
                term: Terminal::Ret(Arg::Var(last)),
            },
            info: DeclInfo {
                max_var: last,
                ..Default::default()
            },
        })
    }

    /// The extern `f`, which is the C function `c` of stock Lean's process.
    fn of_c(f: &str, c: &str) -> Arc<Decl> {
        Arc::new(Decl::Extern {
            name: name(f),
            params: vec![],
            ty: IrType::Object,
            ext: vec![ExternEntry::Standard(name("all"), c.into())],
        })
    }

    /// A constant of literals and of functions that are the same each time has one value for good. One that can come to a function that nothing is
    /// known of hasn't: by a call, by a constant that it reads, or by a closure where something is applied. And who reads such a constant, calls
    /// whoever does or closes over it is told of it.
    #[test]
    fn what_reads_a_reference_is_computed_anew() {
        // (the interpreter's code holds literals, which are Lean's objects)
        crate::abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("its runtime");
        let number = || Expr::Lit(LitVal::Num(Nat::Small(3)), LitObj::default());
        let closes = |f: &str| Expr::Pap(name(f), vec![]);
        let runs = || Expr::Ap(1, vec![Arg::Erased]);
        crate::places::watch(|| (), || ());
        let a_place = || {
            let position = CtorInfo {
                name: name("Lean.Position.mk"),
                cidx: 0,
                size: 2,
                usize: 0,
                ssize: 0,
            };
            Expr::Ctor(position, vec![Arg::Var(1), Arg::Var(1)])
        };
        let decls = [
            of_c("get", "lean_st_ref_get"),
            of_c("append", "lean_string_append"),
            of_c("thunk", "lean_mk_thunk"),
            decl("literal", 0, vec![number()]),
            decl("joined", 0, vec![calls("literal"), calls("append")]),
            decl("reads", 0, vec![calls("get")]),
            decl("reads_one_that_reads", 0, vec![calls("reads")]),
            decl("f", 1, vec![calls("get")]),
            decl("f._boxed", 1, vec![calls("f")]),
            decl("calls_f", 0, vec![calls("f")]),
            // (each time that somebody makes a place he tells of it: spec 043 FR30)
            decl("place", 0, vec![number(), a_place()]),
            decl("reads_a_place", 0, vec![calls("place")]),
            // (it holds the closure, and whoever has the constant can run it)
            decl("holds_f", 0, vec![closes("f._boxed")]),
            decl("runs_f", 0, vec![closes("f"), runs()]),
            decl("may_run_f", 0, vec![closes("f"), calls("thunk")]),
            decl("missing", 0, vec![calls("nowhere")]),
        ];
        let functions = [
            decl("g", 1, vec![calls("joined")]),
            decl("g_reads", 1, vec![calls("reads_one_that_reads")]),
            decl("g_calls", 1, vec![calls("g_reads")]),
            decl("g_closes", 1, vec![closes("g_reads")]),
            decl("g_holds", 1, vec![calls("holds_f")]),
            decl("g_applies", 1, vec![runs()]),
            decl("g_calls_it", 1, vec![calls("g_applies")]),
            decl("g_closes_it", 1, vec![closes("g_applies")]),
            decl("g_reads_it", 1, vec![calls("holds_one_that_applies")]),
        ];
        let holds_one = decl("holds_one_that_applies", 0, vec![closes("g_applies")]);
        let holds_none = decl("holds_g", 0, vec![closes("g")]);
        let all = decls
            .iter()
            .chain(&functions)
            .chain([&holds_one, &holds_none]);
        let env = Decls::interpreted_in_lean(all.map(|d| (d.name().clone(), d.clone())).collect());
        let changes = |f: &&str| gives(&env, &name(f)).0 == Gives::Another;
        let constants = [
            "literal",
            "joined",
            "reads",
            "reads_one_that_reads",
            "calls_f",
            "place",
            "reads_a_place",
            "holds_f",
            "runs_f",
            "may_run_f",
            "missing",
        ];
        let anew: Vec<&str> = constants.into_iter().filter(changes).collect();
        let expected = [
            "reads",
            "reads_one_that_reads",
            "calls_f",
            "place",
            "reads_a_place",
            "runs_f",
            "may_run_f",
            "missing",
        ];
        assert_eq!(anew, expected);
        assert_eq!(gives(&env, &name("holds_f")).0, Gives::Holds);

        let functions = functions.iter().map(|d| d.name());
        let told = |f: &&Name| comes_to(&env, f).is_some();
        let told: Vec<String> = functions
            .clone()
            .filter(told)
            .map(Name::to_string)
            .collect();
        assert_eq!(told, ["g_reads", "g_calls", "g_closes"]);
        let run = |f: &&Name| tells(&env, f);
        let run: Vec<String> = functions.filter(run).map(Name::to_string).collect();
        // (`f` runs something that nothing is known of)
        let tell = [
            "g_holds",
            "g_applies",
            "g_calls_it",
            "g_closes_it",
            "g_reads_it",
        ];
        assert_eq!(run, tell);
        // (one that says a panic's message as it's computed isn't kept, whatever its code is, and whoever reads it is told of it)
        let literal = env.given(&name("literal")).expect("its code");
        assert_eq!(is_fixed_within(&env, &literal, u64::MAX), Some(true));
        literal.noted.has_panicked();
        assert_eq!(is_fixed_within(&env, &literal, 0), Some(false));
        assert_eq!(gives(&env, &name("literal")).0, Gives::Another);
        let holds = |c: &str| holds_one_that_tells(&env, &name(c));
        assert_eq!(
            ["literal", "holds_g", "holds_one_that_applies"].map(holds),
            [false, false, true]
        );
    }

    /// spec 044 FR18: a constant of an import's is everyone's where it's made of literals and of functions that are the same each time. It isn't where it can come to a function that
    /// nothing is known of, holds a closure, or said a panic's message; nor is a function, whose closure holds the environment, nor what the file itself declares.
    #[test]
    fn what_is_everyones() {
        // (as above)
        crate::abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("its runtime");
        let number = || Expr::Lit(LitVal::Num(Nat::Small(3)), LitObj::default());
        let decls = || {
            let decls = [
                of_c("get", "lean_st_ref_get"),
                of_c("append", "lean_string_append"),
                decl("literal", 0, vec![number()]),
                decl("joined", 0, vec![calls("literal"), calls("append")]),
                decl("reads", 0, vec![calls("get")]),
                decl(
                    "joins_one_that_reads",
                    0,
                    vec![calls("joined"), calls("reads")],
                ),
                decl("f", 1, vec![calls("append")]),
                decl("holds_f", 0, vec![Expr::Pap(name("f"), vec![])]),
                decl("missing", 0, vec![calls("nowhere")]),
            ];
            let decls = decls.iter().map(|d| (d.name().clone(), d.clone()));
            Decls::interpreted_in_lean(decls.collect())
        };
        let env = decls().imported();
        let is = |f: &&str| is_everyones(&env, &env.given(&name(f)).expect("its code"));
        let all = [
            "literal",
            "joined",
            "reads",
            "joins_one_that_reads",
            "f",
            "holds_f",
            "missing",
        ];
        let everyones: Vec<&str> = all.into_iter().filter(is).collect();
        assert_eq!(everyones, ["literal", "joined"]);
        // (spec 012 FR8: what it names that its module hasn't; `append` is C code here, of the module's own)
        let others = |c: &str| {
            let others = others_named(&env, &env.given(&name(c)).expect("its code"))?;
            Some(others.iter().map(Name::to_string).collect::<Vec<_>>())
        };
        assert_eq!(others("literal"), Some(vec![]));
        assert_eq!(others("missing"), Some(vec!["nowhere".to_string()]));
        assert_eq!(others("joined"), None);
        // (and whoever reads one that said something)
        let literal = env.given(&name("literal")).expect("its code");
        literal.noted.has_panicked();
        assert!(!is_everyones(&env, &literal));
        let env = decls();
        let literal = env.given(&name("literal")).expect("its code");
        assert!(!is_everyones(&env, &literal), "the file's own");
    }

    /// Whether a constant of an import stays is asked where the cost of computing it again comes to the next power of two, and may cost as much: together no
    /// more than three times that. Who can't have the answer for it isn't told, and asks again.
    #[test]
    fn to_ask_costs_no_more_than_to_compute_again() {
        // (as above)
        crate::abi::load_toolchain(&slean_base::toolchain::Toolchain::at(
            slean_test_env::stock_toolchain().expect("stock Lean's toolchain"),
        ))
        .expect("its runtime");
        let decls = [
            of_c("append", "lean_string_append"),
            decl("first", 0, vec![calls("append")]),
            decl("joined", 0, vec![calls("first"), calls("append")]),
        ];
        let decls = decls.iter().map(|d| (d.name().clone(), d.clone()));
        let env = Decls::interpreted_in_lean(decls.collect());
        let joined = env.given(&name("joined")).expect("its code");
        // (what it comes to are three)
        let within = |most| is_fixed_within(&env, &joined, most);
        let costs = [0, LOOK, 3 * LOOK - 1, 3 * LOOK].map(within);
        assert_eq!(costs, [None, None, None, Some(true)]);

        let mut asked = vec![];
        let mut told = None;
        for i in 1..=1000 {
            let asks = |most| {
                asked.push((i, most));
                None
            };
            told = told.or(joined.noted.is_computed_again(30, asks));
        }
        let at = |i: u64| (i, 30 * i);
        assert_eq!(asked, [9, 18, 35, 69, 137, 274, 547].map(at));
        for (last, (_, cost)) in asked.iter().enumerate() {
            let all: u64 = asked[..=last].iter().map(|(_, most)| most).sum();
            assert!(all <= 3 * cost, "{asked:?}");
        }
        assert_eq!(told, None);
        // one that's dear is asked at once
        let dear = Noted::default();
        assert_eq!(dear.is_computed_again(50_000, within), Some(true));
    }
}
