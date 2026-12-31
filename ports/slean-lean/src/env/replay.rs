//! Lean/Replay.lean (v4.33.1): `Environment.replay`: the constants of a map sent to the kernel in
//! dependency order, with every generated constant checked against the one the kernel makes (spec 014
//! FR93).

use crate::data::vocab::declaration::to_constant_val;
use lean_obj::LString;
use lean_types::init::prelude::Name;
use lean_types::init::system::io_error::Error as IoError;
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, Constructor, Declaration, InductiveType,
};
use lean_types::lean::environment::{KernelEnvironment, LeanEnvironment};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::prelude::*;
use slean_rt::containers::HashMapExt;
use std::cmp::Ordering;
use std::collections::BTreeSet;

type LOption<T> = lean_types::Option<T>;

/// A `NameSet` element: ordered by `Name.quickCmp`, as the set iterates.
#[derive(Clone)]
pub(crate) struct QName(pub(crate) Name);
impl PartialEq for QName {
    fn eq(&self, o: &Self) -> bool {
        self.cmp(o) == Ordering::Equal
    }
}
impl Eq for QName {}
impl PartialOrd for QName {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for QName {
    fn cmp(&self, o: &Self) -> Ordering {
        slean_rt::containers::name::quick_cmp(&self.0, &o.0)
    }
}
pub(crate) type NameSet = BTreeSet<QName>;

struct Replay<'a> {
    new_constants: &'a HashMap<Name, ConstantInfo>,
    env: KernelEnvironment,
    remaining: NameSet,
    pending: NameSet,
    postponed_constructors: NameSet,
    postponed_recursors: NameSet,
    /// What stock Lean doesn't compare (spec 014 FR93): the types of a block, the constructors that they name, which may
    /// say that they are unsafe, and the quotient constants.
    also: NameSet,
}

fn user_error(msg: String) -> IoError {
    IoError::user_error(LString::new(&msg))
}
fn names_eq(a: &lean_types::List<Name>, b: &lean_types::List<Name>) -> bool {
    a.iter().eq(b.iter())
}

/// `ConstantInfo.getUsedConstantsAsSet c`: the constants of the type and value (or the
/// constructors of an inductive, the constructor itself, a recursor's `all`).
pub(crate) fn used_constants(c: &ConstantInfo) -> NameSet {
    let cv = to_constant_val(c);
    let mut s: NameSet = crate::data::util::fold_consts::constants(cv.r#type())
        .into_iter()
        .map(QName)
        .collect();
    match crate::data::vocab::declaration::value_q(c.clone(), true).get() {
        Some(v) => s.extend(
            crate::data::util::fold_consts::constants(v)
                .into_iter()
                .map(QName),
        ),
        None => match c.view() {
            ConstantInfoView::InductInfo { val } => {
                s.extend(val.ctors().iter().cloned().map(QName))
            }
            ConstantInfoView::CtorInfo { .. } => {
                s.insert(QName(cv.name().clone()));
            }
            ConstantInfoView::RecInfo { val } => s.extend(val.all().iter().cloned().map(QName)),
            _ => {}
        },
    }
    s
}

impl Replay<'_> {
    fn lookup(&self, n: &Name) -> Option<ConstantInfo> {
        self.new_constants.get(n).cloned()
    }
    /// `newConstants[n]!`: Lean's panic where a block's type or a type's constructor isn't there, which then goes on with
    /// the default constant. The kernel refuses that one, and so does [`Replay::as_made`].
    fn lookup_bang(&self, n: &Name) -> ConstantInfo {
        self.lookup(n).unwrap_or_else(|| {
            crate::compiler_ir::hash_map_get_bang_missing(
                lean_types::lean::declaration::lean_inst_inhabited_constant_info_default::<
                    crate::data::derive_rt::Rt,
                >(),
            )
        })
    }
    /// `isTodo name`: moves `name` from `remaining` to `pending`.
    fn is_todo(&mut self, name: &Name) -> bool {
        let q = QName(name.clone());
        if self.remaining.remove(&q) {
            self.pending.insert(q);
            true
        } else {
            false
        }
    }
    /// `addDecl d`: the kernel's check without limits; a rejection is an `IO.userError` with the
    /// kernel's message.
    fn add_decl(&mut self, d: Declaration) -> Result<(), IoError> {
        let r = lean_types::externs::lean::environment::environment_add_decl_core_(
            self.env.clone(),
            0,
            0,
            &d,
            &LOption::none(),
        );
        use lean_types::init::prelude::ExceptView;
        match r.view() {
            ExceptView::Ok { a0: env } => {
                self.env = env.clone();
                Ok(())
            }
            ExceptView::_Phantom(..) => unreachable!(),
            ExceptView::Error { a0: ex } => {
                let ex = ex.clone();
                let msg = crate::data::vocab::message_format::kernel_exception_to_message_data(
                    ex,
                    crate::data::data::options::empty(),
                );
                let s = crate::data::vocab::message_format::message_to_string(msg);
                Err(IoError::user_error(s))
            }
        }
    }
    fn replay_constants(&mut self, names: NameSet) -> Result<(), IoError> {
        for n in names {
            self.replay_constant(&n.0)?;
        }
        Ok(())
    }
    /// `replayConstant name`.
    fn replay_constant(&mut self, name: &Name) -> Result<(), IoError> {
        if !self.is_todo(name) {
            return Ok(());
        }
        let Some(ci) = self.lookup(name) else {
            crate::core::rt::monad_env::report_panic(LString::new(
                "PANIC at _private.Lean.Replay.0.Lean.Environment.Replay.replayConstant Lean.Replay:76:50: unreachable code has been reached",
            ));
            return Ok(());
        };
        self.replay_constants(used_constants(&ci))?;
        if !self.pending.contains(&QName(name.clone())) {
            return Ok(());
        }
        match self.replay_body(&ci) {
            Ok(true) => {
                self.pending.remove(&QName(name.clone()));
                Ok(())
            }
            Ok(false) => Ok(()),
            Err(ex) => Err(user_error(format!(
                "while replaying declaration '{}':\n{}",
                name,
                slean_init::system::init::system::io_error::to_string(ex).as_str()
            ))),
        }
    }
    /// The `try` block of `replayConstant`: `false` where it returns early (a theorem already
    /// present as given).
    fn replay_body(&mut self, ci: &ConstantInfo) -> Result<bool, IoError> {
        match ci.view() {
            ConstantInfoView::DefnInfo { val } => {
                self.add_decl(Declaration::defn_decl(val.clone()))?
            }
            ConstantInfoView::ThmInfo { val } => {
                let n = to_constant_val(ci).name().clone();
                if let Some(c2) = crate::env::environment::kernel_find_q(self.env.clone(), n).get()
                {
                    if let ConstantInfoView::ThmInfo { val: v2 } = c2.view() {
                        let (a, b) = (val.to_constant_val(), v2.to_constant_val());
                        if a.name() == b.name()
                            && slean_leanobj::expr_eq::expr_eqv(a.r#type(), b.r#type())
                            && names_eq(a.level_params(), b.level_params())
                            && names_eq(val.all(), v2.all())
                        {
                            return Ok(false);
                        }
                    }
                }
                self.add_decl(Declaration::thm_decl(val.clone()))?
            }
            ConstantInfoView::AxiomInfo { val } => {
                self.add_decl(Declaration::axiom_decl(val.clone()))?
            }
            ConstantInfoView::OpaqueInfo { val } => {
                self.add_decl(Declaration::opaque_decl(val.clone()))?
            }
            ConstantInfoView::InductInfo { val } => {
                let lparams = val.to_constant_val().level_params().clone();
                let nparams = val.num_params().clone();
                let mut all = Vec::new();
                for n in val.all().iter() {
                    all.push(self.lookup_bang(n));
                }
                for o in &all {
                    let q = QName(to_constant_val(o).name().clone());
                    self.remaining.remove(&q);
                    self.pending.remove(&q);
                }
                let mut ctor_info = Vec::new();
                for ci2 in &all {
                    let iv = crate::data::vocab::declaration::inductive_val_bang(ci2);
                    let ctors: Vec<_> = iv.ctors().iter().map(|n| self.lookup_bang(n)).collect();
                    ctor_info.push((ci2.clone(), iv.ctors().clone(), ctors));
                }
                for (_ci2, _names, ctors) in &ctor_info {
                    for ctor in ctors {
                        self.replay_constants(used_constants(ctor))?;
                    }
                }
                let types: Vec<InductiveType> = ctor_info
                    .iter()
                    .map(|(ci2, _names, ctors)| {
                        let cv = to_constant_val(ci2);
                        InductiveType::mk(
                            cv.name().clone(),
                            cv.r#type().clone(),
                            lean_types::List::from_vec(
                                ctors
                                    .iter()
                                    .map(|c| {
                                        let v = to_constant_val(c);
                                        Constructor::mk(v.name().clone(), v.r#type().clone())
                                    })
                                    .collect(),
                            ),
                        )
                    })
                    .collect();
                self.add_decl(Declaration::induct_decl(
                    lparams,
                    nparams,
                    lean_types::List::from_vec(types),
                    false,
                ))?;
                // This type may be none of its own block's.
                self.also.insert(QName(to_constant_val(ci).name().clone()));
                self.also.extend(val.all().iter().cloned().map(QName));
                for (_ci2, names, _ctors) in &ctor_info {
                    self.also.extend(names.iter().cloned().map(QName));
                }
            }
            ConstantInfoView::CtorInfo { .. } => {
                self.postponed_constructors
                    .insert(QName(to_constant_val(ci).name().clone()));
            }
            ConstantInfoView::RecInfo { .. } => {
                self.postponed_recursors
                    .insert(QName(to_constant_val(ci).name().clone()));
            }
            ConstantInfoView::QuotInfo { .. } => {
                let eq = Name::str(Name::anonymous(), LString::new("Eq"));
                self.replay_constant(&eq)?;
                self.add_decl(Declaration::quot_decl())?;
                self.also.insert(QName(to_constant_val(ci).name().clone()));
            }
        }
        Ok(true)
    }
    /// Whether the environment has the constant `n` as `newConstants` has it, every field of it: what the kernel made of
    /// a block of inductive types, or of the quotient package, which it was told the types' names and types of. An
    /// error where it isn't.
    fn as_made(&self, n: &Name) -> Result<(), IoError> {
        use ConstantInfoView::{CtorInfo, InductInfo, QuotInfo, RecInfo};
        let Some(given) = self.lookup(n) else {
            return Err(user_error(format!("replay: missing constant {n}")));
        };
        let made = crate::env::environment::kernel_find_q(self.env.clone(), n.clone());
        // (`None` where the kernel has none of that kind; what else it's asked for it doesn't make)
        let is_made = |a: &&ConstantInfo| match (a.view(), given.view()) {
            (InductInfo { .. }, InductInfo { .. })
            | (CtorInfo { .. }, CtorInfo { .. })
            | (RecInfo { .. }, RecInfo { .. })
            | (QuotInfo { .. }, QuotInfo { .. }) => true,
            _ => false,
        };
        let same = made
            .get()
            .filter(is_made)
            .map(|a| constant_info_beq(a, &given));
        let what = match given.view() {
            InductInfo { .. } => "inductive type",
            CtorInfo { .. } => "constructor",
            RecInfo { .. } => "recursor",
            QuotInfo { .. } => "quotient constant",
            _ => "constant",
        };
        let why = match same {
            Some(true) => return Ok(()),
            Some(false) => "Invalid",
            None => "No such",
        };
        Err(user_error(format!("{why} {what} {}", n)))
    }
}
/// Whether two constants are the same in every field: v4.33.1 derives no `BEq` for `ConstantInfo`.
pub fn constant_info_beq(a: &ConstantInfo, b: &ConstantInfo) -> bool {
    use ::lean_types::lean::declaration as d;
    use ConstantInfoView::{
        AxiomInfo, CtorInfo, DefnInfo, InductInfo, OpaqueInfo, QuotInfo, RecInfo, ThmInfo,
    };
    type Rt = crate::data::derive_rt::Rt;
    match (a.view(), b.view()) {
        (AxiomInfo { val: a }, AxiomInfo { val: b }) => d::lean_inst_beq_axiom_val_beq::<Rt>(a, b),
        (DefnInfo { val: a }, DefnInfo { val: b }) => {
            d::lean_inst_beq_definition_val_beq::<Rt>(a, b)
        }
        (ThmInfo { val: a }, ThmInfo { val: b }) => d::lean_inst_beq_theorem_val_beq::<Rt>(a, b),
        (OpaqueInfo { val: a }, OpaqueInfo { val: b }) => {
            d::lean_inst_beq_opaque_val_beq::<Rt>(a, b)
        }
        (QuotInfo { val: a }, QuotInfo { val: b }) => quot_val_beq(a, b),
        (InductInfo { val: a }, InductInfo { val: b }) => inductive_val_beq(a, b),
        (CtorInfo { val: a }, CtorInfo { val: b }) => {
            d::lean_inst_beq_constructor_val_beq::<Rt>(a, b)
        }
        (RecInfo { val: a }, RecInfo { val: b }) => d::lean_inst_beq_recursor_val_beq::<Rt>(a, b),
        _ => false,
    }
}
/// Whether two inductive types are the same in every field: v4.33.1 derives no `BEq` for them.
fn inductive_val_beq(
    a: &::lean_types::lean::declaration::InductiveVal,
    b: &::lean_types::lean::declaration::InductiveVal,
) -> bool {
    use ::lean_types::lean::declaration::InductiveValApi as _;
    constant_val_beq(a.to_constant_val(), b.to_constant_val())
        && a.num_params() == b.num_params()
        && a.num_indices() == b.num_indices()
        && a.all().iter().eq(b.all().iter())
        && a.ctors().iter().eq(b.ctors().iter())
        && a.num_nested() == b.num_nested()
        && a.is_rec() == b.is_rec()
        && a.is_unsafe() == b.is_unsafe()
        && a.is_reflexive() == b.is_reflexive()
}
/// Whether two of the quotient package's constants are the same in every field, likewise.
fn quot_val_beq(
    a: &::lean_types::lean::declaration::QuotVal,
    b: &::lean_types::lean::declaration::QuotVal,
) -> bool {
    use ::lean_types::lean::declaration::QuotValApi as _;
    constant_val_beq(a.to_constant_val(), b.to_constant_val()) && a.kind() as u8 == b.kind() as u8
}
fn constant_val_beq(
    a: &::lean_types::lean::declaration::ConstantVal,
    b: &::lean_types::lean::declaration::ConstantVal,
) -> bool {
    ::lean_types::lean::declaration::lean_inst_beq_constant_val_beq::<crate::data::derive_rt::Rt>(
        a, b,
    )
}

/// `Environment.replay`'s work on the kernel environment (v4.33.1 exports no `Kernel.Environment.replay`; Rust callers
/// replay into a kernel environment directly), which compares everything that the kernel made with what `newConstants` says
/// of it (spec 014 FR93).
pub fn kernel_replay(
    new_constants: &HashMap<Name, ConstantInfo>,
    env: KernelEnvironment,
) -> Result<KernelEnvironment, IoError> {
    let r = replay(new_constants, env)?;
    for n in &r.also {
        r.as_made(&n.0)?;
    }
    Ok(r.env)
}

/// Stock Lean's `Kernel.Environment.replay newConstants env`, which compares the safe constructors and recursors only: for
/// whoever compares the rest as stock Lean does, or wants its words.
pub fn replay_as_stock(
    new_constants: &HashMap<Name, ConstantInfo>,
    env: KernelEnvironment,
) -> Result<KernelEnvironment, IoError> {
    Ok(replay(new_constants, env)?.env)
}

fn replay(
    new_constants: &HashMap<Name, ConstantInfo>,
    env: KernelEnvironment,
) -> Result<Replay<'_>, IoError> {
    let mut remaining = NameSet::new();
    new_constants.fold((), |(), n, ci| {
        if !crate::data::vocab::declaration::is_unsafe(ci)
            && !crate::data::vocab::declaration::is_partial(ci)
        {
            remaining.insert(QName(n.clone()));
        }
    });
    let mut r = Replay {
        new_constants,
        env,
        remaining: remaining.clone(),
        pending: NameSet::new(),
        postponed_constructors: NameSet::new(),
        postponed_recursors: NameSet::new(),
        also: NameSet::new(),
    };
    for n in remaining {
        r.replay_constant(&n.0)?;
    }
    // `checkPostponedConstructors`, `checkPostponedRecursors`
    for n in r
        .postponed_constructors
        .iter()
        .chain(&r.postponed_recursors)
    {
        r.as_made(&n.0)?;
    }
    Ok(r)
}

/// `Environment.replay newConstants env` (src/Lean/Replay.lean, v4.33.1): through the kernel
/// environment.
#[lean_obj::lean_export("Lean.Environment.replay", io, boxed)]
pub fn environment_replay(
    new_constants: &HashMap<Name, ConstantInfo>,
    env: LeanEnvironment,
) -> Result<LeanEnvironment, IoError> {
    let kenv = crate::env::environment::to_kernel_env(env);
    let kenv = kernel_replay(new_constants, kenv)?;
    Ok(crate::env::environment::of_kernel_env(kenv))
}
