//! Lean's LRAT trimming and printing (src/Lean/Meta/Tactic/BVDecide/LRAT/Trim.lean, Copyright (c)
//! 2024 Lean FRO, LLC, Apache 2.0; `LRAT.lratProofToString` in src/Std/Tactic/BVDecide/LRAT/
//! Parser.lean) over flat buffers, for `bv_decide`'s `LratCert.ofFile`: the solver's proof
//! parsed with its step ids ([`IdProof`], through [`super::parse`]), trimmed ([`IdProof::trim`])
//! and printed as the certificate text ([`IdProof::to_text`]).
//!
//! Lean's `trim` reads its tables with `!` accessors, which panic (a message on stderr, then a
//! default value) on ids outside them. [`IdProof::trim`] covers exactly the proofs on which none
//! of them can fire, which solvers' proofs are: the steps' ids are consecutive from the first
//! step's, and every hint names an earlier step or an input clause. On those, Lean's `trim` keeps
//! the steps the empty clause's hints reach (depth-first, but the set and each clause's last user
//! do not depend on the order), numbers them consecutively from the first id, and deletes each
//! clause right after its last use. Any other proof gets `None`, and the caller runs Lean's code.

use super::parse::Sink;
use super::problem::{Int, Nat, Unsupported};

const ADD_EMPTY: u32 = 0;
const ADD_RUP: u32 = 1;
const ADD_RAT: u32 = 2;
const DEL: u32 = 3;

/// An LRAT proof as Lean's parser reports it, ids included, in one `u32` buffer. Each action is a
/// record: `[ADD_EMPTY, id, nh, hint...]`, `[ADD_RUP, id, nc, lit..., nh, hint...]`,
/// `[ADD_RAT, id, nc, lit..., nh, hint..., ng, (gid, nh, hint...)...]` (the pivot is not kept:
/// trimming and printing do not read it), `[DEL, n, id...]`; literals are `i32`s.
#[derive(Clone, Debug, Default)]
pub struct IdProof {
    w: Vec<u32>,
    /// The position of each action's record.
    starts: Vec<u32>,
}

#[inline]
fn id32(n: Nat) -> Result<u32, Unsupported> {
    match n {
        Nat::Small(v) if v <= u32::MAX as u64 => Ok(v as u32),
        _ => Err(Unsupported("an id beyond 32 bits")),
    }
}

#[inline]
fn lit32(i: Int) -> Result<u32, Unsupported> {
    match i {
        Int::Small(v) if i32::try_from(v).is_ok() => Ok(v as i32 as u32),
        _ => Err(Unsupported("a literal beyond 32 bits")),
    }
}

impl IdProof {
    /// An empty proof with room for `words` words.
    pub fn with_capacity(words: usize) -> IdProof {
        IdProof {
            w: Vec::with_capacity(words),
            starts: Vec::with_capacity(words / 8),
        }
    }

    /// The number of actions (`proof.size`, deletions included).
    pub fn len(&self) -> usize {
        self.starts.len()
    }

    pub fn is_empty(&self) -> bool {
        self.starts.is_empty()
    }

    fn begin(&mut self, kind: u32) -> Result<(), Unsupported> {
        if self.w.len() >= u32::MAX as usize - 8 {
            return Err(Unsupported("a buffer beyond 2^32 words"));
        }
        self.starts.push(self.w.len() as u32);
        self.w.push(kind);
        Ok(())
    }

    fn push_ids(&mut self, ids: &[Nat]) -> Result<(), Unsupported> {
        self.w.push(ids.len() as u32);
        for &i in ids {
            self.w.push(id32(i)?);
        }
        Ok(())
    }

    fn push_lits(&mut self, lits: &[Int]) -> Result<(), Unsupported> {
        self.w.push(lits.len() as u32);
        for &l in lits {
            self.w.push(lit32(l)?);
        }
        Ok(())
    }

    /// The action at index `i`: its kind, and the record's words after the kind.
    #[inline]
    fn action(&self, i: usize) -> (u32, &[u32]) {
        let s = self.starts[i] as usize;
        let end = self.starts.get(i + 1).map_or(self.w.len(), |&e| e as usize);
        (self.w[s], &self.w[s + 1..end])
    }
}

impl Sink for IdProof {
    fn add_empty(&mut self, id: Nat, rup_hints: &[Nat]) -> Result<(), Unsupported> {
        self.begin(ADD_EMPTY)?;
        self.w.push(id32(id)?);
        self.push_ids(rup_hints)
    }

    fn add_rup(&mut self, id: Nat, clause: &[Int], rup_hints: &[Nat]) -> Result<(), Unsupported> {
        self.begin(ADD_RUP)?;
        self.w.push(id32(id)?);
        self.push_lits(clause)?;
        self.push_ids(rup_hints)
    }

    fn add_rat(
        &mut self,
        id: Nat,
        clause: &[Int],
        _pivot: (Nat, bool),
        rup_hints: &[Nat],
        rat_hints: &[(Nat, Vec<Nat>)],
    ) -> Result<(), Unsupported> {
        self.begin(ADD_RAT)?;
        self.w.push(id32(id)?);
        self.push_lits(clause)?;
        self.push_ids(rup_hints)?;
        self.w.push(rat_hints.len() as u32);
        for (gid, hints) in rat_hints {
            self.w.push(id32(*gid)?);
            self.push_ids(hints)?;
        }
        Ok(())
    }

    fn del(&mut self, ids: &[Nat]) -> Result<(), Unsupported> {
        self.begin(DEL)?;
        self.push_ids(ids)
    }
}

/// The parts of an add record (the words after its kind).
struct Add<'a> {
    id: u32,
    lits: &'a [u32],
    hints: &'a [u32],
    /// The RAT groups' words: `(gid, nh, hint...)` repeated `ng` times.
    groups: &'a [u32],
    ng: usize,
}

fn add(kind: u32, r: &[u32]) -> Add<'_> {
    let id = r[0];
    let (lits, rest) = if kind == ADD_EMPTY {
        (&r[1..1], &r[1..])
    } else {
        let nc = r[1] as usize;
        (&r[2..2 + nc], &r[2 + nc..])
    };
    let nh = rest[0] as usize;
    let hints = &rest[1..1 + nh];
    let (groups, ng) = if kind == ADD_RAT {
        (&rest[2 + nh..], rest[1 + nh] as usize)
    } else {
        (&rest[1 + nh..1 + nh], 0)
    };
    Add {
        id,
        lits,
        hints,
        groups,
        ng,
    }
}

/// Calls `f(gid, hints)` for each RAT group.
fn for_groups(groups: &[u32], ng: usize, mut f: impl FnMut(u32, &[u32])) {
    let mut g = 0;
    for _ in 0..ng {
        let nh = groups[g + 1] as usize;
        f(groups[g], &groups[g + 2..g + 2 + nh]);
        g += 2 + nh;
    }
}

impl IdProof {
    /// `LRAT.trim proof`, when no `!` accessor of Lean's can fire (see the module documentation):
    /// `None` otherwise, and on Lean's own errors (no proof step, no empty clause).
    pub fn trim(&self) -> Option<IdProof> {
        // `findInitialId`, and the add steps by id: consecutive ids from the first.
        let adds: Vec<usize> = (0..self.len())
            .filter(|&i| self.action(i).0 != DEL)
            .collect();
        let first = *adds.first()?;
        let initial = self.action(first).1[0];
        for (k, &i) in adds.iter().enumerate() {
            if self.action(i).1[0] as u64 != initial as u64 + k as u64 {
                return None;
            }
        }
        // `findEmptyId`: the last empty-clause step.
        let empty_index = adds
            .iter()
            .rev()
            .find(|&&i| self.action(i).0 == ADD_EMPTY)?;
        let empty = self.action(*empty_index).1[0];
        let n = adds.len();
        let step = |id: u32| -> (u32, Add<'_>) {
            let (kind, r) = self.action(adds[(id - initial) as usize]);
            (kind, add(kind, r))
        };
        // Every hint names an earlier step or an input clause.
        for &i in &adds {
            let (kind, r) = self.action(i);
            let a = add(kind, r);
            let mut ok = a.hints.iter().all(|&h| h < a.id);
            for_groups(a.groups, a.ng, |g, hs| {
                ok &= g < a.id && hs.iter().all(|&h| h < a.id);
            });
            if !ok {
                return None;
            }
        }
        // `useAnalysis`: the steps the empty clause reaches, and each clause's last user among
        // them (`lastUse`, over input clauses and steps: `initialId + proof.size` entries).
        let mut used = vec![false; n];
        let mut last_use = vec![-1i64; initial as usize + n];
        let mut work = vec![empty];
        while let Some(id) = work.pop() {
            if id < initial || used[(id - initial) as usize] {
                continue;
            }
            used[(id - initial) as usize] = true;
            let (_, a) = step(id);
            let mut use_it = |h: u32, work: &mut Vec<u32>| {
                let lu = &mut last_use[h as usize];
                *lu = (*lu).max(id as i64);
                // Lean's worklist takes every hint; one already used would be skipped when popped.
                if h >= initial && !used[(h - initial) as usize] {
                    work.push(h);
                }
            };
            for &h in a.hints {
                use_it(h, &mut work);
            }
            for_groups(a.groups, a.ng, |g, hs| {
                use_it(g, &mut work);
                for &h in hs {
                    use_it(h, &mut work);
                }
            });
        }
        // `mapping`: the used steps up to the empty clause, renumbered from `initialId`, each
        // followed by the deletion of the clauses it is the last user of.
        let mut mapped = vec![0u32; n];
        let map = |mapped: &[u32], x: u32| -> u32 {
            if x < initial {
                x
            } else {
                mapped[(x - initial) as usize]
            }
        };
        let mut out = IdProof::with_capacity(self.w.len());
        let mut next = initial;
        let mut dels: Vec<u32> = Vec::new();
        for id in initial..=empty {
            if !used[(id - initial) as usize] {
                continue;
            }
            mapped[(id - initial) as usize] = next;
            let (kind, a) = step(id);
            dels.clear();
            if id != empty && kind != ADD_EMPTY {
                let last = |h: u32| last_use[h as usize] == id as i64;
                dels.extend(a.hints.iter().copied().filter(|&h| last(h)));
                for_groups(a.groups, a.ng, |g, hs| {
                    if last(g) {
                        dels.push(g);
                    }
                    dels.extend(hs.iter().copied().filter(|&h| last(h)));
                });
            }
            // `mapStep`.
            out.starts.push(out.w.len() as u32);
            out.w.push(kind);
            out.w.push(map(&mapped, id));
            if kind != ADD_EMPTY {
                out.w.push(a.lits.len() as u32);
                out.w.extend_from_slice(a.lits);
            }
            out.w.push(a.hints.len() as u32);
            out.w.extend(a.hints.iter().map(|&h| map(&mapped, h)));
            if kind == ADD_RAT {
                out.w.push(a.ng as u32);
                for_groups(a.groups, a.ng, |g, hs| {
                    out.w.push(map(&mapped, g));
                    out.w.push(hs.len() as u32);
                    out.w.extend(hs.iter().map(|&h| map(&mapped, h)));
                });
            }
            if !dels.is_empty() {
                out.starts.push(out.w.len() as u32);
                out.w.push(DEL);
                out.w.push(dels.len() as u32);
                out.w.extend(dels.iter().map(|&h| map(&mapped, h)));
            }
            next += 1;
        }
        Some(out)
    }

    /// `LRAT.lratProofToString proof`.
    pub fn to_text(&self) -> String {
        let mut s: Vec<u8> = Vec::with_capacity(self.w.len() * 7);
        let ids = |s: &mut Vec<u8>, xs: &[u32]| {
            for &x in xs {
                push_u32(s, x);
                s.push(b' ');
            }
        };
        for i in 0..self.len() {
            let (kind, r) = self.action(i);
            if kind == DEL {
                s.extend_from_slice(b"1 d ");
                ids(&mut s, &r[1..1 + r[0] as usize]);
                s.extend_from_slice(b"0\n");
                continue;
            }
            let a = add(kind, r);
            push_u32(&mut s, a.id);
            s.push(b' ');
            for &l in a.lits {
                let l = l as i32;
                if l < 0 {
                    s.push(b'-');
                }
                push_u32(&mut s, l.unsigned_abs());
                s.push(b' ');
            }
            s.extend_from_slice(b"0 ");
            ids(&mut s, a.hints);
            for_groups(a.groups, a.ng, |g, hs| {
                s.push(b'-');
                push_u32(&mut s, g);
                s.push(b' ');
                ids(&mut s, hs);
            });
            s.extend_from_slice(b"0\n");
        }
        String::from_utf8(s).expect("ASCII")
    }
}

/// Appends `x` in decimal (`toString` on a natural number).
#[inline]
fn push_u32(s: &mut Vec<u8>, mut x: u32) {
    let mut buf = [0u8; 10];
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + (x % 10) as u8;
        x /= 10;
        if x == 0 {
            break;
        }
    }
    s.extend_from_slice(&buf[i..]);
}

/// What `bv_decide`'s `LratCert.ofFile` computes from the solver's LRAT file: the number of
/// actions parsed, the number after trimming, and the certificate text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cert {
    pub before: usize,
    pub after: usize,
    pub text: String,
}

/// `LratCert.ofFile`'s parse (`LRAT.parseLRATProof`), trim (when `trim`, `LRAT.trim`) and print
/// (`LRAT.lratProofToString`) of `bytes`, when slean-sat's parser accepts them, every number fits
/// 32 bits and (when trimming) [`IdProof::trim`] takes the proof; `None` otherwise, and the caller
/// runs Lean's code (which then also reports Lean's errors).
pub fn cert_of_lrat(bytes: &[u8], trim: bool) -> Option<Cert> {
    // A solver's binary proof takes about 3.4 bytes per word, the text format more.
    let mut p = IdProof::with_capacity(bytes.len() / 3);
    super::parse(bytes, &mut p).ok()?;
    let before = p.len();
    let p = if trim { p.trim()? } else { p };
    Some(Cert {
        before,
        after: p.len(),
        text: p.to_text(),
    })
}
