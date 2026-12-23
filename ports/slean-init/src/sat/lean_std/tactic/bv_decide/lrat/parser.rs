//! Std/Tactic/BVDecide/LRAT/Parser.lean (v4.34.1; Copyright (c) 2024 Lean FRO, LLC, Apache 2.0; spec 002
//! FR29): LRAT proofs read and written in their two formats, drat-trim's binary one and the text
//! one, by slean-sat's parser and printers (spec 028 FR2, FR4), from and to Lean's `Array IntAction`.

use lean_obj::{Int, LArray, LByteArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::{Except, ExceptApi, Inhabited};
use lean_types::init::system::file_path::FilePath;
use lean_types::init::system::io_error::{Error as IoError, ErrorApi};
use lean_types::lean_std::tactic::bv_decide::lrat::actions::{Action, ActionApi, ActionView};
use lean_types::{Boxed, BoxedApi, ByteArray, Prod, ProdApi};
use slean_sat::lrat::{self, Binary, Groups, Numbers, Reject, Sink, Step, Text, Unsupported};
use slean_sat_lean::lrat::{int, nat};

/// `Std.Tactic.BVDecide.LRAT.IntAction`.
pub type IntAction = Action<LArray<Int>, Nat>;

/// The steps of a proof as Lean's objects.
#[derive(Default)]
pub struct Actions(pub Vec<IntAction>);

/// The number of a proof's `word`.
fn to_nat(word: u64, numbers: &Numbers) -> Nat {
    match numbers.nat(word) {
        lrat::Nat::Small(n) => Nat::from_u64(n),
        lrat::Nat::Big(limbs) => Nat::from_limbs(limbs),
    }
}

/// The literal of a proof's `word`.
fn to_int(word: i64, numbers: &Numbers) -> Int {
    match numbers.int(word) {
        lrat::Int::Small(i) => Int::from_i64(i),
        lrat::Int::Big { positive, limbs } => Int::from_parts(!positive, limbs),
    }
}

impl Sink for Actions {
    fn step(&mut self, step: Step<'_>, numbers: &Numbers) -> Result<(), Unsupported> {
        let nats = |ids: &[u64]| ids.iter().map(|&n| to_nat(n, numbers)).collect();
        let nats = |ids: &[u64]| LArray::<Nat>::from_vec(nats(ids));
        let ints = |clause: &[i64]| clause.iter().map(|&l| to_int(l, numbers)).collect();
        self.0.push(match step {
            Step::AddEmpty { id, hints } => IntAction::add_empty(to_nat(id, numbers), nats(hints)),
            Step::AddRup { id, clause, hints } => IntAction::add_rup(
                to_nat(id, numbers),
                LArray::from_vec(ints(clause)),
                nats(hints),
            ),
            Step::AddRat {
                id,
                clause,
                pivot: (atom, positive),
                hints,
                groups,
            } => IntAction::add_rat(
                to_nat(id, numbers),
                LArray::from_vec(ints(clause)),
                Prod::new(to_nat(atom, numbers), Boxed::new(positive)).into_obj(),
                nats(hints),
                groups
                    .map(|(id, hints)| Prod::new(to_nat(id, numbers), nats(hints)))
                    .collect(),
            ),
            Step::Del { ids } => IntAction::del(nats(ids)),
        });
        Ok(())
    }
}

/// Each step of `proof` into `sink`, with what its big numbers are.
pub fn each_step(proof: &LArray<IntAction>, sink: &mut impl Sink) -> Result<Numbers, Unsupported> {
    let mut numbers = Numbers::default();
    let (mut hints, mut groups, mut clause) = (Vec::new(), Vec::new(), Vec::new());
    for a in proof.iter() {
        let mut nats = |out: &mut Vec<u64>, ns: &LArray<Nat>| {
            out.extend(ns.iter().map(|n| numbers.word(nat(n))));
        };
        hints.clear();
        groups.clear();
        clause.clear();
        let step = match a.view() {
            ActionView::AddEmpty { id, rup_hints } => {
                nats(&mut hints, rup_hints);
                Step::AddEmpty {
                    id: numbers.word(nat(id)),
                    hints: &hints,
                }
            }
            ActionView::AddRup { id, c, rup_hints } => {
                nats(&mut hints, rup_hints);
                clause.extend(c.iter().map(|l| numbers.literal(int(l))));
                Step::AddRup {
                    id: numbers.word(nat(id)),
                    clause: &clause,
                    hints: &hints,
                }
            }
            ActionView::AddRat {
                id,
                c,
                pivot,
                rup_hints,
                rat_hints,
            } => {
                nats(&mut hints, rup_hints);
                for g in rat_hints.iter() {
                    groups.extend([numbers.word(nat(g.fst())), g.snd().len() as u64]);
                    groups.extend(g.snd().iter().map(|n| numbers.word(nat(n))));
                }
                clause.extend(c.iter().map(|l| numbers.literal(int(l))));
                let pivot = Prod::<Nat, Boxed<bool>>::cast_ref(pivot);
                Step::AddRat {
                    id: numbers.word(nat(id)),
                    clause: &clause,
                    pivot: (numbers.word(nat(pivot.fst())), pivot.snd().get()),
                    hints: &hints,
                    groups: Groups(&groups),
                }
            }
            ActionView::Del { ids } => {
                nats(&mut hints, ids);
                Step::Del { ids: &hints }
            }
            ActionView::_Phantom(never, _) => match never {},
        };
        sink.step(step, &numbers)?;
    }
    Ok(numbers)
}

/// `Parser.parseActions` run on `proof` (`Parser.run`).
fn run(proof: &ByteArray) -> Result<LArray<IntAction>, LString> {
    let mut actions = Actions::default();
    match lrat::parse(
        LByteArray::cast_ref(proof.as_obj()).as_slice(),
        &mut actions,
    ) {
        Ok(_) => Ok(LArray::from_vec(actions.0)),
        Err(Reject::Lean(e)) => Err(LString::new(&e)),
        Err(Reject::Unsupported(u)) => unreachable!("Lean's numbers have any size: {u:?}"),
    }
}

/// `sink` after each step of `proof`.
fn printed<S: Sink + Default>(proof: &LArray<IntAction>) -> S {
    let mut sink = S::default();
    each_step(proof, &mut sink).expect("a printer takes every step");
    sink
}

fn byte_array(v: &[u8]) -> ByteArray {
    ByteArray::from_obj(LByteArray::from_slice(v).into_obj())
}

/// `LRAT.loadLRATProof path`: `path`'s bytes parsed, a parse error thrown as a user error.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.loadLRATProof", io, boxed)]
pub fn load_lrat_proof(path: &FilePath) -> Result<LArray<IntAction>, IoError> {
    let proof = crate::system::init::system::io::read_bin_file(path)?;
    run(&proof).map_err(IoError::user_error)
}

/// `LRAT.parseLRATProof proof`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.parseLRATProof")]
pub fn parse_lrat_proof(proof: ByteArray) -> Except<LString, LArray<IntAction>> {
    run(&proof).map_or_else(Except::error, Except::ok)
}

/// `LRAT.lratProofToString proof`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.lratProofToString", boxed)]
pub fn lrat_proof_to_string(proof: &LArray<IntAction>) -> LString {
    LString::new(&printed::<Text>(proof).into_string())
}

/// `LRAT.lratProofToBinary proof`.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.lratProofToBinary", boxed)]
pub fn lrat_proof_to_binary(proof: &LArray<IntAction>) -> ByteArray {
    let binary = printed::<Binary>(proof);
    (0..binary.failed).for_each(|_| add_int_panic());
    byte_array(&binary.bytes)
}

/// `addInt`'s `assert!` failure: Lean's panic message (`panic` returns the default, which the
/// caller substitutes).
fn add_int_panic() {
    let msg = crate::system::init::util::mk_panic_message_with_decl(
        &LString::new("Std.Tactic.BVDecide.LRAT.Parser"),
        &LString::new(
            "_private.Std.Tactic.BVDecide.LRAT.Parser.0.Std.Tactic.BVDecide.LRAT.lratProofToBinary.addInt",
        ),
        Nat::from_u64(388),
        Nat::from_u64(4),
        &LString::new(
            "assertion violation: mapped ≤ (2^64 - 1) -- our parser \"only\" supports 64 bit literals\n    ",
        ),
    );
    let inst = Inhabited::<Obj>::from_obj(LByteArray::new().into_obj());
    let _ = lean_types::externs::init::prelude::panic_core(&inst, msg);
}

/// `LRAT.dumpLRATProof path proof binaryProofs`: the proof written to `path` in the binary or the
/// text format.
#[lean_obj::lean_export("Std.Tactic.BVDecide.LRAT.dumpLRATProof", io, boxed)]
pub fn dump_lrat_proof(
    path: &FilePath,
    proof: &LArray<IntAction>,
    binary_proofs: bool,
) -> Result<(), IoError> {
    let out = if binary_proofs {
        lrat_proof_to_binary(proof)
    } else {
        byte_array(lrat_proof_to_string(proof).as_bytes())
    };
    crate::system::init::system::io::write_bin_file(path, &out).map(drop)
}
