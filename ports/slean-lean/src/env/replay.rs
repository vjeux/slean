//! Lean/Replay.lean: `Kernel.Environment.replay` (and the deprecated `Environment.replay`): the
//! constants of a map sent to the kernel in dependency order, constructors and recursors checked
//! against the ones the replayed inductives generate.

use crate::data::vocab::declaration::to_constant_val;
use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, NameApi};
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::lean::declaration::{
    ConstantInfo, ConstantInfoView, ConstantValApi, Constructor, ConstructorApi, Declaration,
    DeclarationApi, InductiveType, InductiveTypeApi, InductiveValApi, RecursorValApi,
    TheoremValApi,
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
struct QName(Name);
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
type NameSet = BTreeSet<QName>;

struct Replay<'a> {
    new_constants: &'a HashMap<Name, ConstantInfo>,
    env: KernelEnvironment,
    remaining: NameSet,
    pending: NameSet,
    postponed_constructors: NameSet,
    postponed_recursors: NameSet,
}

fn user_error(msg: String) -> IoError {
    IoError::user_error(LString::new(&msg))
}
fn name_string(n: &Name) -> String {
    slean_init::core_data::init::data::to_string::name::name_to_string(n.clone(), true)
        .as_str()
        .to_owned()
}
fn names_eq(a: &lean_types::List<Name>, b: &lean_types::List<Name>) -> bool {
    a.iter().eq(b.iter())
}

/// `ConstantInfo.getUsedConstantsAsSet c`: the constants of the type and value (or the
/// constructors of an inductive, the constructor itself, a recursor's `all`).
fn used_constants(c: &ConstantInfo) -> NameSet {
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
                name_string(name),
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
                let name = val.to_constant_val().name();
                // Lean v4.38 (`Replay.lean`, issue #16698): `name` must appear in its own `all`
                // field, every member of `all` must be a stored inductive type, every ctor must
                // be a stored constructor, and every post-add `InductiveVal` must match the stored one.
                if !val.all().iter().any(|n| n == name) {
                    return Err(user_error(format!(
                        "inductive type '{}' is not listed in its own `all` field",
                        name_string(name)
                    )));
                }
                let lparams = val.to_constant_val().level_params().clone();
                let nparams = val.num_params().clone();
                let mut all = Vec::new();
                for n in val.all().iter() {
                    let Some(ci2) = self.lookup(n) else {
                        return Err(user_error(format!(
                            "'{}', listed in the `all` field of '{}', is not a stored inductive type",
                            name_string(n),
                            name_string(name)
                        )));
                    };
                    if !matches!(ci2.view(), ConstantInfoView::InductInfo { .. }) {
                        return Err(user_error(format!(
                            "'{}', listed in the `all` field of '{}', is not a stored inductive type",
                            name_string(n),
                            name_string(name)
                        )));
                    }
                    all.push(ci2);
                }
                for o in &all {
                    let q = QName(to_constant_val(o).name().clone());
                    self.remaining.remove(&q);
                    self.pending.remove(&q);
                }
                let mut ctor_info = Vec::new();
                for ci2 in &all {
                    let ConstantInfoView::InductInfo { val: iv } = ci2.view() else {
                        unreachable!()
                    };
                    let mut ctors = Vec::new();
                    for n in iv.ctors().iter() {
                        let Some(c_ci) = self.lookup(n) else {
                            return Err(user_error(format!(
                                "'{}', listed as a constructor of '{}', is not a stored constructor",
                                name_string(n),
                                name_string(iv.to_constant_val().name())
                            )));
                        };
                        if !matches!(c_ci.view(), ConstantInfoView::CtorInfo { .. }) {
                            return Err(user_error(format!(
                                "'{}', listed as a constructor of '{}', is not a stored constructor",
                                name_string(n),
                                name_string(iv.to_constant_val().name())
                            )));
                        }
                        ctors.push(c_ci);
                    }
                    ctor_info.push((ci2.clone(), ctors));
                }
                // The other types of the block are finished too, before the constructors
                // (src/Lean/Replay.lean).
                for (ci2, ctors) in &ctor_info {
                    self.replay_constants(used_constants(ci2))?;
                    for ctor in ctors {
                        self.replay_constants(used_constants(ctor))?;
                    }
                }
                let types: Vec<InductiveType> = ctor_info
                    .iter()
                    .map(|(ci2, ctors)| {
                        let cv = to_constant_val(ci2);
                        let (is_imp, is_k, has_projs, has_eta, has_le) = match ci2.view() {
                            ConstantInfoView::InductInfo { val } => (
                                val.is_impredicative(),
                                val.is_k(),
                                val.has_projections(),
                                val.has_eta(),
                                val.has_large_elim(),
                            ),
                            _ => (false, false, false, false, false),
                        };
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
                            is_imp,
                            is_k,
                            has_projs,
                            has_eta,
                            has_le,
                        )
                    })
                    .collect();
                self.add_decl(Declaration::induct_decl(
                    lparams,
                    nparams,
                    lean_types::List::from_vec(types),
                    false,
                ))?;
                for ci2 in &all {
                    let ConstantInfoView::InductInfo { val: iv } = ci2.view() else {
                        unreachable!()
                    };
                    let n = iv.to_constant_val().name();
                    let found = crate::env::environment::kernel_find_q(self.env.clone(), n.clone());
                    let matches_stored = match found.get().map(|x| x.view()) {
                        Some(ConstantInfoView::InductInfo { val: got }) => {
                            ::lean_types::lean::declaration::lean_inst_beq_inductive_val_beq::<
                                crate::data::derive_rt::Rt,
                            >(got, iv)
                        }
                        _ => false,
                    };
                    if !matches_stored {
                        return Err(user_error(format!(
                            "Invalid inductive type {}",
                            name_string(n)
                        )));
                    }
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
            ConstantInfoView::QuotInfo { val } => {
                let name = val.to_constant_val().name();
                let quot_names =
                    crate::data::vocab::declaration::get_names(Declaration::quot_decl());
                if !quot_names.iter().any(|n| n == name) {
                    return Err(user_error(format!(
                        "'{}' is not a quotient constant",
                        name_string(name)
                    )));
                }
                for n in quot_names.iter() {
                    let q = QName(n.clone());
                    self.remaining.remove(&q);
                    self.pending.remove(&q);
                }
                let eq = Name::str(Name::anonymous(), LString::new("Eq"));
                self.replay_constant(&eq)?;
                self.add_decl(Declaration::quot_decl())?;
                for n in quot_names.iter() {
                    if let Some(expected) = self.lookup(n) {
                        let found =
                            crate::env::environment::kernel_find_q(self.env.clone(), n.clone());
                        let ok = match (found.get().map(|x| x.view()), expected.view()) {
                            (
                                Some(ConstantInfoView::QuotInfo { val: a }),
                                ConstantInfoView::QuotInfo { val: b },
                            ) => {
                                let (ca, cb) = (a.to_constant_val(), b.to_constant_val());
                                ca.name() == cb.name()
                                    && slean_leanobj::expr_eq::expr_eqv(ca.r#type(), cb.r#type())
                                    && names_eq(ca.level_params(), cb.level_params())
                                    && a.kind() == b.kind()
                            }
                            _ => false,
                        };
                        if !ok {
                            return Err(user_error(format!(
                                "Invalid quotient constant {}",
                                name_string(n)
                            )));
                        }
                    }
                }
            }
        }
        Ok(true)
    }
    fn check_postponed(&self, recursors: bool) -> Result<(), IoError> {
        let set = if recursors {
            &self.postponed_recursors
        } else {
            &self.postponed_constructors
        };
        let what = if recursors { "recursor" } else { "constructor" };
        for c in set {
            let found = crate::env::environment::kernel_find_q(self.env.clone(), c.0.clone());
            let ok = match (
                found.get().map(|x| x.view()),
                self.new_constants.get(&c.0).map(|x| x.view()),
            ) {
                (
                    Some(ConstantInfoView::CtorInfo { val: a }),
                    Some(ConstantInfoView::CtorInfo { val: b }),
                ) if !recursors => Some(
                    ::lean_types::lean::declaration::lean_inst_beq_constructor_val_beq::<
                        crate::data::derive_rt::Rt,
                    >(a, b),
                ),
                (
                    Some(ConstantInfoView::RecInfo { val: a }),
                    Some(ConstantInfoView::RecInfo { val: b }),
                ) if recursors => Some(
                    ::lean_types::lean::declaration::lean_inst_beq_recursor_val_beq::<
                        crate::data::derive_rt::Rt,
                    >(a, b),
                ),
                _ => None,
            };
            match ok {
                Some(true) => {}
                Some(false) => {
                    let w = if recursors { "recursor" } else { "constructor" };
                    return Err(user_error(format!("Invalid {w} {}", name_string(&c.0))));
                }
                None => return Err(user_error(format!("No such {what} {}", name_string(&c.0)))),
            }
        }
        Ok(())
    }
}
fn missing(n: &Name) -> IoError {
    // `newConstants[n]!` on a missing name: Lean panics; not reached for maps from one environment.
    user_error(format!("replay: missing constant {}", name_string(n)))
}

/// `Kernel.Environment.replay newConstants env`.
#[lean_obj::lean_export("Lean.Kernel.Environment.replay", io, boxed)]
pub fn kernel_replay(
    new_constants: HashMap<Name, ConstantInfo>,
    env: KernelEnvironment,
) -> Result<KernelEnvironment, IoError> {
    // Lean v4.38 (`Replay.lean`, issue #16675): reject any map entry whose key differs from
    // `ci.name`, and drop `isUnsafe`/`isPartial` entries from the map itself (not just `remaining`).
    let mut name_err: Option<IoError> = None;
    let mut remaining = NameSet::new();
    let filtered = new_constants.fold(HashMap::<Name, ConstantInfo>::empty(), |filtered, n, ci| {
        if name_err.is_some() {
            return filtered;
        }
        let cv = to_constant_val(ci);
        let ci_name = cv.name();
        if n != ci_name {
            name_err = Some(user_error(format!(
                "declaration '{}' is stored under the name '{}'",
                name_string(ci_name),
                name_string(n)
            )));
            return filtered;
        }
        if !crate::data::vocab::declaration::is_unsafe(ci)
            && !crate::data::vocab::declaration::is_partial(ci)
        {
            remaining.insert(QName(n.clone()));
            filtered.insert(n.clone(), ci.clone())
        } else {
            filtered
        }
    });
    if let Some(err) = name_err {
        return Err(err);
    }
    let mut r = Replay {
        new_constants: &filtered,
        env,
        remaining: remaining.clone(),
        pending: NameSet::new(),
        postponed_constructors: NameSet::new(),
        postponed_recursors: NameSet::new(),
    };
    // Lean v4.38 (`Replay.lean`): `String`, `ByteArray`, and `UInt8.ofNat` go first when present.
    for n in [
        Name::str(Name::anonymous(), lean_obj::LString::new("String")),
        Name::str(Name::anonymous(), lean_obj::LString::new("ByteArray")),
        Name::str(
            Name::str(Name::anonymous(), lean_obj::LString::new("UInt8")),
            lean_obj::LString::new("ofNat"),
        ),
    ] {
        r.replay_constant(&n)?;
    }
    for n in remaining {
        r.replay_constant(&n.0)?;
    }
    r.check_postponed(false)?;
    r.check_postponed(true)?;
    Ok(r.env)
}
/// `Environment.replay newConstants env` (deprecated): through the kernel environment.
#[lean_obj::lean_export("Lean.Environment.replay", io, boxed)]
pub fn environment_replay(
    new_constants: HashMap<Name, ConstantInfo>,
    env: &LeanEnvironment,
) -> Result<LeanEnvironment, IoError> {
    let new_constants = &new_constants;
    let env = env.clone();
    let kenv = crate::env::environment::to_kernel_env(env);
    let kenv = kernel_replay(new_constants.clone(), kenv)?;
    Ok(crate::env::environment::of_kernel_env(kenv))
}

#[allow(dead_code)]
fn _nat(_: Nat) {}
