//! Unit tests of `slean_lean::server::server::watchdog`.

use lean_obj::{LArray, LString};
use lean_types::lean::data::lsp::internal::{LeanModuleQuery, LeanModuleQueryApi};
use lean_types::prelude::*;
use slean_lean::server::server::watchdog::match_against_query_match_decl_q;
use slean_lean::server::server::watchdog::to_come::{self, ToCome, Worker};
use slean_rt as _;

/// spec 042 FR9: a module query keeps a declaration whose fuzzy score passes
/// `fuzzyMatchScoreWithThreshold?`'s default threshold, 0.1, as stock Lean's watchdog does:
/// `List.map` scores 0.164 against `Lean.Compiler.LCNF.DetectState.groundMap` (kept; slean once
/// asked for 0.2, `fuzzyMatch`'s threshold), nothing against `zzz` (dropped).
#[test]
fn module_queries_keep_matches_above_lean_s_default_threshold() {
    let query = LeanModuleQuery::mk(LString::new("List.map"), LArray::new());
    let decl = <lean_types::init::prelude::Name as lean_types::init::prelude::NameApi>::anonymous();
    let kept = match_against_query_match_decl_q(
        &query,
        decl.clone(),
        &LString::new("Lean.Compiler.LCNF.DetectState.groundMap"),
    );
    assert!(kept.get().is_some(), "a score of 0.164 is a match");
    let dropped = match_against_query_match_decl_q(&query, decl, &LString::new("zzz"));
    assert!(dropped.get().is_none());
}

/// A question of the test below, with what its client had when it asked.
struct Asked {
    texts: [Option<u64>; 3],
    told: [u64; 3],
    of: Vec<usize>,
    /// Whether the client has opened, changed or closed a document since.
    stale: bool,
    /// Whether a worker answers it first.
    with_a_worker: bool,
}

/// What there is of a worker, as in the proof's world.
#[derive(Clone, Default)]
struct Of {
    document: Option<(u64, bool)>,
    text: Option<u64>,
    sent: u64,
    newest: u64,
    whole: u64,
    /// Whether pieces are among what's there of the newest version.
    pieces: bool,
    told: u64,
    said: u64,
    owes: Vec<u64>,
    ended: bool,
}

/// spec 043 FR12: the table of references to come, step by step beside the world of proofs/ReferencesToCome.lean: who waits, who is answered, who is
/// told that a file has changed. And each answer is made from the texts that its client had, and from all references of what it had been told is
/// processed, without the pieces that came before.
#[test]
fn answers_wait_for_the_references_that_were_announced() {
    use lean_obj::{Nat, Obj, Shared, Value};
    use std::collections::VecDeque;
    use to_come::Asked as Becomes;
    const WORKERS: usize = 3;
    #[derive(Clone, Copy)]
    enum Message {
        Announced(u64),
        Processed(u64),
        Piece(u64),
        Whole(u64),
    }
    let mut random = slean_base::random::Random::new(20_261_226);
    let new = || {
        let object = LArray::<Obj>::from_vec(Vec::new());
        Worker(Shared::new(object.into_obj()))
    };
    let (mut held, mut answered, mut overtaken, mut in_vain) = (0, 0, 0, 0);
    for _ in 0..20_000 {
        let version = Nat::from_u64;
        let mut table: ToCome<usize> = ToCome::default();
        let mut workers = [0; WORKERS].map(|_| new());
        let mut all: [Of; WORKERS] = Default::default();
        let mut way: [VecDeque<Message>; WORKERS] = Default::default();
        let mut asked: Vec<Asked> = Vec::new();
        let mut waiting: Vec<usize> = Vec::new();
        for _ in 0..50 {
            let w = random.below(WORKERS);
            let to_come = |all: &[Of; WORKERS]| -> Vec<usize> {
                let is = |w: &usize| all[*w].document.is_some_and(|(_, to_come)| to_come);
                (0..WORKERS).filter(is).collect()
            };
            // The questions that the step answers.
            let mut given: Vec<usize> = Vec::new();
            match random.below(16) {
                // The client opens or changes the document, or closes it.
                k @ 0..=2 => {
                    let told = match k {
                        0 if all[w].text.is_some() => {
                            all[w].text = None;
                            all[w].document = None;
                            table.closed(&workers[w])
                        }
                        _ => {
                            if all[w].text.is_none() {
                                (workers[w], all[w]) = (new(), Of::default());
                                way[w].clear();
                            }
                            all[w].sent += 1;
                            all[w].text = Some(all[w].sent);
                            all[w].document = Some((all[w].sent, false));
                            table.changed(&workers[w], version(all[w].sent))
                        }
                    };
                    asked.iter_mut().for_each(|q| q.stale = true);
                    overtaken += told.len();
                    assert_eq!(told, std::mem::take(&mut waiting), "who is told");
                }
                // The worker ends, or another goes on with its document.
                k @ (3 | 4) => {
                    let of = &mut all[w];
                    let told = match k == 4 && of.text.is_some() && of.told < of.sent {
                        true => {
                            let before = std::mem::replace(&mut workers[w], new());
                            of.document = Some((of.sent, false));
                            (of.whole, of.said, of.owes) = (0, 0, Vec::new());
                            way[w].clear();
                            table.restarted(&before, &workers[w], version(of.sent))
                        }
                        false if random.chance(1, 3) => {
                            of.document = None;
                            of.ended = true;
                            table.ended(&workers[w])
                        }
                        false => continue,
                    };
                    let (gone, left) = waiting.iter().partition(|&&q| asked[q].of.contains(&w));
                    waiting = left;
                    in_vain += told.len();
                    assert_eq!(told, gone, "who is told that a worker has ended");
                }
                // The worker says something.
                5..=8 => {
                    let v = all[w].sent - random.below(2_u64).min(all[w].sent);
                    let of = &mut all[w];
                    let message = match random.below(4) {
                        0 => Message::Announced(v),
                        1 => Message::Whole(v),
                        2 if of.said < v => Message::Piece(v),
                        3 if v <= of.said => Message::Processed(v),
                        _ => continue,
                    };
                    match message {
                        Message::Announced(v) => {
                            of.said = of.said.max(v);
                            of.owes.push(v);
                        }
                        Message::Whole(v) => {
                            of.said = of.said.max(v);
                            of.owes.retain(|u| *u != v);
                        }
                        Message::Piece(_) | Message::Processed(_) => {}
                    }
                    way[w].push_back(message);
                }
                // The watchdog hears it.
                9..=12 => {
                    let Some(message) = way[w].pop_front() else {
                        continue;
                    };
                    let latest = |v| all[w].document.is_some_and(|(now, _)| now <= v);
                    match message {
                        Message::Processed(v) => all[w].told = all[w].told.max(v),
                        Message::Announced(v) => {
                            table.announced(&workers[w], version(v));
                            if latest(v) {
                                all[w].document = Some((v, true));
                            }
                        }
                        Message::Piece(v) => {
                            all[w].pieces |= all[w].newest <= v;
                            all[w].newest = all[w].newest.max(v);
                        }
                        Message::Whole(v) => {
                            let settles = latest(v);
                            all[w].pieces &= v < all[w].newest;
                            all[w].newest = all[w].newest.max(v);
                            all[w].whole = all[w].whole.max(v);
                            given = table.there(&workers[w], version(v));
                            if settles {
                                all[w].document = Some((v, false));
                                asked.iter_mut().for_each(|q| q.of.retain(|of| *of != w));
                                let (free, left) =
                                    waiting.iter().partition(|&&q| asked[q].of.is_empty());
                                waiting = left;
                                assert_eq!(given, free, "who is answered");
                            } else {
                                assert!(given.is_empty(), "an earlier version's settle nothing");
                            }
                        }
                    }
                }
                // The client asks, itself or by way of a worker, which gives the question back sometime.
                _ => {
                    let back = asked.iter().position(|q| q.with_a_worker);
                    let q = match back.filter(|_| random.chance(1, 2)) {
                        Some(q) => q,
                        None => {
                            asked.push(Asked {
                                texts: [0, 1, 2].map(|w| all[w].text),
                                told: [0, 1, 2].map(|w| all[w].told),
                                of: Vec::new(),
                                stale: false,
                                with_a_worker: random.chance(1, 2),
                            });
                            asked.len() - 1
                        }
                    };
                    let becomes = match (asked[q].with_a_worker, back == Some(q)) {
                        (true, false) => {
                            table.hand_on(q.to_string());
                            continue;
                        }
                        (true, true) => table.ask_back(&q.to_string(), q),
                        (false, _) => table.ask(q),
                    };
                    asked[q].with_a_worker = false;
                    let of = to_come(&all);
                    match (of.is_empty(), asked[q].stale) {
                        (true, true) => assert_eq!(becomes, Becomes::Now(q)),
                        (true, false) => {
                            assert_eq!(becomes, Becomes::Now(q));
                            given.push(q);
                        }
                        (false, true) => {
                            assert_eq!(becomes, Becomes::Overtaken(q));
                            overtaken += 1;
                        }
                        (false, false) => {
                            assert_eq!(becomes, Becomes::Later);
                            asked[q].of = of;
                            waiting.push(q);
                        }
                    }
                }
            }
            for (q, w) in given
                .iter()
                .flat_map(|q| (0..WORKERS).map(move |w| (*q, w)))
            {
                let (q, of) = (&asked[q], &all[w]);
                assert_eq!(q.texts[w], of.text, "an answer for another text");
                if let Some(v) = q.texts[w] {
                    let whole = q.told[w] <= of.whole || q.told[w] < v || of.ended;
                    assert!(whole, "an answer that lacks references");
                    assert!(of.newest <= v, "an answer from a later version");
                    let twice = q.told[w] == v && !of.ended && of.pieces;
                    assert!(!twice, "an answer that can name a place twice");
                }
            }
            answered += given.len();
            held += waiting.len();
        }
    }
    let count = (held, answered, overtaken, in_vain);
    assert!(
        held > 5_000 && answered > 5_000 && overtaken > 2_000 && in_vain > 200,
        "held, answered, overtaken, in vain: {count:?}"
    );
}
