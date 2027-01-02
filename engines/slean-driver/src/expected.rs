//! spec 033 FR14: a proof of a statement that somebody else wrote. A line of a list can say which theorem its proof has to be, and what that has to state:
//! `{"header", "statement", "target", "cmd"}`. The file is the header, and the proof (`cmd`) behind it. The statement is elaborated as the type of a theorem that stands where the proof begins, on
//! what the header leaves and before anything of the proof is read: so nothing that the proof imports, declares, opens or makes a notation of changes what the statement says. Then the proof has
//! to have added a theorem of the target's name, and Lean's kernel has to take that for a proof of the statement: its type is the statement's up to definitional equality, with universes in the
//! place of its own.
//!
//! What the theorem rests on, and whether its own proof is one, is said of it as of everything that a file declares: `slean check --strict`.

use lean_obj::{LString, Value as _};
use lean_types::init::prelude::{Name, NameView, PosRaw, Syntax, SyntaxView};
use lean_types::lean::declaration::{ConstantInfo, ConstantVal, lean_inst_beq_constant_info_beq};
use lean_types::lean::elab::command::State as CommandState;
use lean_types::lean::environment::{KernelEnvironment, LeanEnvironment};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::Expr;
use lean_types::lean::message::MessageLog;
use lean_types::monad::{CommandM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Nat, Option as LOption};
use slean_lean::data::derive_rt::Rt;
use slean_lean::data::vocab::declaration::is_theorem;
use slean_lean::env::environment;
use slean_record::ConstPart;

use crate::repl::with_scope_opts;

/// What the file's theorem has to be.
#[derive(Clone, Default)]
pub(crate) struct Expected {
    pub statement: String,
    /// The name of the theorem, as Lean's code writes one.
    pub target: String,
    /// Where the proof begins in the file's text: at the first line behind the header.
    pub from: usize,
}

/// Why a proof isn't one, or a statement can't be asked for.
type Why = String;

/// What the theorem is called that the statement is the type of. (A header has nothing of that name.)
const ITS_NAME: &str = "the expected statement";

/// The statement, elaborated where the header ends.
pub(crate) struct Stated {
    /// Its universes, and what it says: of the variables that the header declares it has those that a theorem has.
    says: ConstantVal,
    /// What the header left.
    behind: CommandState,
    /// The header's environment with the statement as a theorem, and with what Lean declared for it alone: a function of each `match` in it, and a theorem of each proof.
    env: LeanEnvironment,
}

impl Expected {
    /// The theorem's name.
    fn name(&self) -> Result<Name, Why> {
        let name =
            slean_init::core_data::init::meta::defs::string_to_name(LString::new(&self.target));
        match name.view() {
            NameView::Anonymous => Err(format!("target `{}` is no name", self.target)),
            _ => Ok(name),
        }
    }

    /// The statement, on what the header left.
    pub fn stated(&self, behind: &CommandState) -> Result<Stated, Why> {
        use lean_types::lean::elab::command::{StateApi as _, scope::ScopeApi as _};
        use slean_lean::data::data::options::set_bool;
        use slean_lean::lean_globals::lean;
        let target = self.name()?;
        if declared(behind.env(), &target).is_some() {
            return Err(
                "target already exists in the trusted context: the proof has to add it".into(),
            );
        }
        let invalid = |why: &str| format!("invalid expected statement: {why}");
        let term = parsed(behind.env(), "term", &self.statement).map_err(|why| invalid(&why))?;
        let theorem = format!("theorem «{ITS_NAME}» : True := sorry");
        let theorem = with_type(parsed(behind.env(), "command", &theorem)?, &term);
        let theorem = theorem.ok_or("a theorem has no type")?;
        // (All of it is there when it's over, and its `sorry` is no error. And a name that nobody has declared is one, not a variable of the statement's.)
        let off = [
            lean::core_m::R_ASYNC.get().name(),
            lean::log::WARNING_AS_ERROR.get().name(),
            lean::elab::auto_bound::AUTO_IMPLICIT.get().name(),
        ];
        // (What Lean declares on the way is named after the statement: a proof has the same variables, and makes the same of them once more.)
        let names = Name::str(Name::anonymous(), LString::new(ITS_NAME));
        let names =
            lean_types::lean::core_m::DeclNameGenerator::mk(names, Nat::small(1), List::nil());
        let state = behind.clone().with_aux_decl_n_gen(names);
        let state = with_scope_opts(state, |opts| {
            let is_off = |opts, name: &Name| set_bool(opts, name.clone(), false);
            off.into_iter().fold(opts, is_off)
        });
        let (ended, after) = run(state, &self.statement, |m| {
            slean_lean::elab::command::elab_command(m, theorem)
        });
        ended.map_err(|e| invalid(&said_of(e)))?;
        if let Some(why) = first_error(after.messages()) {
            return Err(invalid(&why));
        }
        let scope = slean_lean::elab::command::head_scope(behind.scopes());
        let name = Name::str(scope.curr_namespace().clone(), LString::new(ITS_NAME));
        let its = declared(after.env(), &name).ok_or_else(|| invalid("nothing came of it"))?;
        Ok(Stated {
            says: slean_lean::data::vocab::declaration::to_constant_val(&its),
            behind: behind.clone(),
            env: after.env().clone(),
        })
    }

    /// Whether what `after` has by the target's name, once the proof was elaborated, proves the statement; `Err` says why not.
    pub fn is_proved(&self, stated: &Stated, after: &CommandState) -> Result<(), Why> {
        use lean_types::lean::elab::command::StateApi as _;
        let target = self.name()?;
        let env = after.env();
        if !has_all_of(env, stated.behind.env()) {
            return Err("the proof changed what the statement is about".into());
        }
        let its = declared(env, &target).ok_or("target is not among the declarations added")?;
        if !is_theorem(&its) {
            return Err("target is not a theorem".into());
        }
        let its = slean_lean::data::vocab::declaration::to_constant_val(&its);
        // (spec 014 FR103: where it got in without a check, or something that it rests on, that's checked now)
        slean_lean::env::module_data::check_one(env, its.name()).map_err(|e| {
            let why = slean_init::system::init::system::io_error::to_string(e);
            format!("target is not proved: {}", why.as_str())
        })?;
        let env = stated.beside(env)?;
        // (in the header's scope, whatever the proof left open)
        let state = stated.behind.clone().with_env(env.clone());
        let (proof, _) = run(state, "", |m| {
            slean_lean::elab::command::lift_term_elab_m_with(m, |t| {
                with_its_universes(t.inner_mut(), &its, stated.says.r#type())
            })
        });
        let not_proved = |why| format!("target proof does not prove the expected statement: {why}");
        let proof = proof.map_err(|e| not_proved(said_of(e)))?;
        is_taken(environment::to_kernel_env(env), &stated.says, proof).map_err(not_proved)
    }
}

impl Stated {
    /// `env`, which the proof made of the header's one, with what this statement needs beside the header: what it says is there what it says behind the header.
    fn beside(&self, env: &LeanEnvironment) -> Result<LeanEnvironment, Why> {
        use slean_lean::meta_match::match_::matcher_info;
        let header = self.behind.env();
        let own = added(header, &self.env);
        // (one that's derived from what the header declares, as `f.eq_1` is, may be there already: the same one)
        let is_another = |c: &&Name| match (in_kernel(env, c), in_kernel(&self.env, c)) {
            (Some(its), Some(own)) => !lean_inst_beq_constant_info_beq::<Rt>(&its, &own),
            (its, _) => its.is_some(),
        };
        if let Some(c) = own.iter().find(is_another) {
            return Err(format!(
                "the proof declares `{c}`, a name of the statement's"
            ));
        }
        // (What its theorem states the kernel checks with the proof, and nobody here names it: proofs/TheoremNobodyNames.lean. Few statements have another constant.)
        if own.iter().all(|c| c == self.says.name()) {
            return Ok(env.clone());
        }
        let [proof, header, stated] = [env, header, &self.env].map(LeanEnvironment::clone);
        let env = environment::replay_consts(proof, header, stated, true);
        // (what isn't replayed by itself: `isDefEq` takes a `match` for one by this)
        let is_a_match = |env, c: &Name| match matcher_info::get_matcher_info_core_q(&self.env, c) {
            Some(info) => matcher_info::extension_add_matcher_info(env, c, info),
            None => env,
        };
        Ok(own.iter().fold(env, is_a_match))
    }
}

/// The names of the constants that `after`, which was made of `before`, has besides.
fn added(before: &LeanEnvironment, after: &LeanEnvironment) -> Vec<Name> {
    use slean_rt::containers::const_map::ConstMapExt as _;
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let [before, after] = [before, after].map(|env| environment::to_kernel_env(env.clone()));
    let [before, after] = [&before, &after].map(|k| k.constants_unrecorded().local());
    let mut names = Vec::new();
    // (it may come by one that both have)
    after.added_since(before, |name, _| {
        if !before.contains(name) {
            names.push(name.clone());
        }
    });
    names
}

/// Whether each constant that a file has declared by `before` is the same one in `after`. (A program can put another one in its place, of which the statement was never made.)
fn has_all_of(after: &LeanEnvironment, before: &LeanEnvironment) -> bool {
    use slean_rt::containers::const_map::ConstMapExt as _;
    use slean_rt::containers::phash_map::PersistentHashMapExt as _;
    let [after, before] = [after, before].map(|env| environment::to_kernel_env(env.clone()));
    let is_same = |name: &Name, its: &ConstantInfo| {
        let now = environment::kernel_find(&after, name, ConstPart::Body);
        now.is_some_and(|now| now.as_obj().ptr_eq(its.as_obj()))
    };
    let own = before.constants_unrecorded().local();
    own.foldl(true, |all, name, its| all && is_same(name, its))
}

/// Whether the kernel takes `proof` for one of what `says` states.
fn is_taken(env: KernelEnvironment, says: &ConstantVal, proof: Expr) -> Result<(), Why> {
    use lean_types::init::prelude::ExceptView;
    use lean_types::lean::declaration::{Declaration, TheoremVal};
    let name = Name::str(says.name().clone(), LString::new("is proved"));
    let all = List::cons(name.clone(), List::nil());
    let theorem = TheoremVal::mk(says.clone().with_name(name), proof, all);
    let theorem = Declaration::thm_decl(theorem);
    let no_token = LOption::none();
    let taken = lean_types::externs::lean::environment::environment_add_decl_core_(
        env, 0, 0, &theorem, &no_token,
    );
    match taken.view() {
        ExceptView::Ok { .. } => Ok(()),
        ExceptView::Error { a0 } => Err(slean_lean::data::vocab::message_format::kernel_says(a0)),
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// The constant `name` of `env`, as its kernel has it.
fn in_kernel(env: &LeanEnvironment, name: &Name) -> Option<ConstantInfo> {
    let all = environment::to_kernel_env(env.clone());
    environment::kernel_find(&all, name, ConstPart::Body).cloned()
}

/// What a file with the environment `env` calls `name`: in one with `module` a declaration that isn't `public` has a private name.
fn declared(env: &LeanEnvironment, name: &Name) -> Option<ConstantInfo> {
    use lean_types::lean::environment::EnvironmentHeaderApi as _;
    let private = || {
        let is_module = environment::header(env).is_module();
        is_module.then(|| slean_lean::core::modifiers::mk_private_name(env, name.clone()))
    };
    in_kernel(env, name).or_else(|| in_kernel(env, &private()?))
}

/// The theorem `target`, with universes by which its type is `says`. An error where there are none, in Lean's words.
fn with_its_universes(
    m: &mut MetaM<'_>,
    target: &ConstantVal,
    says: &Expr,
) -> Result<Expr, Exception> {
    use lean_types::lean::level::{Level, LevelView};
    use slean_lean::meta::{basic::MetaOps as _, check, imports, meta_basic};
    let params = target.level_params().iter().count();
    let universes = meta_basic::mk_fresh_level_mvars(m, params);
    let its = imports::instantiate_type_level_params(m, target.clone(), universes.clone())?;
    // (also what `isDefEq` leaves for later: `max ?u 1 =?= max v 1`)
    let is_it =
        m.is_def_eq(its.clone(), says.clone())? && meta_basic::process_postponed(m, false, false)?;
    if !is_it {
        let (none, no_more) = (LOption::none(), lean_obj::LArray::new());
        let its = m.instantiate_mvars(its);
        let why = check::mk_has_type_but_is_expected_msg(m, its, says.clone(), none, &no_more)?;
        return imports::throw_error_meta(m, why);
    }
    // (where its type doesn't say which, any will do)
    fn known(u: Level) -> Level {
        match u.view() {
            LevelView::Mvar { .. } => Level::zero(),
            LevelView::Succ { a0 } => Level::succ(known(a0.clone())),
            LevelView::Max { a0, a1 } => Level::max(known(a0.clone()), known(a1.clone())),
            LevelView::Imax { a0, a1 } => Level::imax(known(a0.clone()), known(a1.clone())),
            _ => u,
        }
    }
    let its = |u: &Level| known(imports::instantiate_level_mvars(m, u.clone()));
    let universes = universes.iter().map(its).collect();
    let target = target.name().clone();
    Ok(Expr::r#const(target, List::from_vec(universes)))
}

/// `text` as one of `category`, with the notation that `env` has.
fn parsed(env: &LeanEnvironment, category: &str, text: &str) -> Result<Syntax, Why> {
    use lean_types::init::prelude::ExceptView;
    let category = Name::str(Name::anonymous(), LString::new(category));
    let called = LString::new("<statement>");
    let text = LString::new(text);
    let parse = slean_lean::parser::safe::extension::run_parser_category;
    match parse(env, &category, &text, &called).view() {
        ExceptView::Ok { a0 } => Ok(a0.clone()),
        ExceptView::Error { a0 } => Err(a0.as_str().to_string()),
        ExceptView::_Phantom(..) => unreachable!(),
    }
}

/// The theorem `command`, but that its type is `term`.
fn with_type(command: Syntax, term: &Syntax) -> Option<Syntax> {
    use slean_init::core_data::init::{prelude::syntax_get_arg, syntax::syntax_set_arg};
    // `declaration [modifiers, theorem ["theorem", id, declSig [binders, typeSpec [":", type]], value]]`
    const TO_THE_TYPE: [usize; 4] = [1, 2, 1, 1];
    fn put(stx: Syntax, way: &[usize], term: &Syntax) -> Option<Syntax> {
        let Some((at, behind)) = way.split_first() else {
            return Some(term.clone());
        };
        let at = Nat::small(*at);
        let arg = syntax_get_arg(&stx, &at);
        if matches!(arg.view(), SyntaxView::Missing) {
            return None;
        }
        Some(syntax_set_arg(stx, &at, put(arg, behind, term)?))
    }
    put(command, &TO_THE_TYPE, term)
}

/// `x` on `state`, as a command does it that stands in `text`, and what it leaves.
fn run<R>(
    state: CommandState,
    text: &str,
    x: impl FnOnce(&mut CommandM<'_>) -> Result<R, Exception>,
) -> (Result<R, Exception>, CommandState) {
    use lean_types::lean::elab::command::StateApi as _;
    let ctx = lean_types::compat::command_context_mk(
        LString::new("<statement>"),
        slean_lean::data::data::position::of_string(LString::new(text)),
        Nat::small(0),
        PosRaw::mk(Nat::small(0)),
        List::nil(),
        LOption::none(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        Syntax::missing(),
        LOption::none(),
        LOption::none(),
        false,
    );
    let nothing_said = slean_lean::lean_globals::lean::message::EMPTY.get();
    let state = state.with_messages(nothing_said.clone());
    lean_obj::monad::Layer::run_io(&ctx, state, x)
}

fn first_error(log: &MessageLog) -> Option<String> {
    use lean_types::lean::message::{BaseMessageApi as _, MessageSeverity};
    use slean_lean::data::vocab::{message, message_format};
    let all = message::to_array(log);
    let error = all
        .iter()
        .find(|m| m.severity() == MessageSeverity::Error)?;
    let text = message_format::message_to_string(error.data().clone());
    Some(text.as_str().to_string())
}

/// What Lean says of an exception.
fn said_of(e: Exception) -> Why {
    let msg = slean_lean::env::exception::to_message_data(e);
    let text = slean_lean::data::vocab::message_format::message_to_string(msg);
    text.as_str().to_string()
}
