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

use super::dimacs::Atom;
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
fn lit32(i: &Int) -> Result<u32, Unsupported> {
    match *i {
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
        for l in lits {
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
        _pivot: (Atom<'_>, bool),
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
        let mut out = IdProof::with_capacity(self.w.len());
        self.trim_into(&mut out)?;
        Some(out)
    }

    /// `lratProofToString (trim proof)` and its number of actions, written as trimming emits the
    /// steps (no trimmed proof in between); `None` as for [`IdProof::trim`].
    pub fn trim_text(&self) -> Option<(usize, String)> {
        let mut t = Text::with_capacity(self.w.len() * 7);
        self.trim_into(&mut t)?;
        Some((t.actions, t.finish()))
    }

    /// [`IdProof::trim`]'s work, the trimmed steps written to `out` (nothing is written before
    /// every check has passed).
    fn trim_into<O: Out>(&self, out: &mut O) -> Option<()> {
        // `findInitialId`, and the add steps by id: consecutive ids from the first (positive, as
        // Lean's parsers make them).
        let adds: Vec<usize> = (0..self.len())
            .filter(|&i| self.action(i).0 != DEL)
            .collect();
        let first = *adds.first()?;
        let initial = self.action(first).1[0];
        if initial == 0 {
            return None;
        }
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
        // `useAnalysis`: the steps the empty clause reaches, and each clause's last user among
        // them (`lastUse`, over input clauses and steps: `initialId + proof.size` entries; `0`
        // for none, as every user's id is positive). Lean walks the hints depth-first; with every
        // hint naming an earlier clause (checked here, on the steps that are reached: the others'
        // hints are never read), one sweep down from the empty clause reaches the same steps, and
        // the first reached user of a clause is its last.
        let mut used = vec![false; n];
        let mut last_use = vec![0u32; initial as usize + n];
        used[(empty - initial) as usize] = true;
        for id in (initial..=empty).rev() {
            if !used[(id - initial) as usize] {
                continue;
            }
            let (_, a) = step(id);
            let mut ok = true;
            let mut use_it = |h: u32| {
                if h >= id {
                    ok = false;
                    return;
                }
                let lu = &mut last_use[h as usize];
                if *lu == 0 {
                    *lu = id;
                }
                if h >= initial {
                    used[(h - initial) as usize] = true;
                }
            };
            for &h in a.hints {
                use_it(h);
            }
            for_groups(a.groups, a.ng, |g, hs| {
                use_it(g);
                for &h in hs {
                    use_it(h);
                }
            });
            if !ok {
                return None;
            }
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
                let last = |h: u32| last_use[h as usize] == id;
                dels.extend(a.hints.iter().copied().filter(|&h| last(h)));
                for_groups(a.groups, a.ng, |g, hs| {
                    if last(g) {
                        dels.push(g);
                    }
                    dels.extend(hs.iter().copied().filter(|&h| last(h)));
                });
            }
            // `mapStep`.
            out.add_begin(kind, map(&mapped, id), a.lits, a.hints.len());
            for &h in a.hints {
                out.hint(map(&mapped, h));
            }
            if kind == ADD_RAT {
                out.groups_begin(a.ng);
                for_groups(a.groups, a.ng, |g, hs| {
                    out.group(map(&mapped, g), hs.len());
                    for &h in hs {
                        out.hint(map(&mapped, h));
                    }
                });
            }
            out.add_end();
            if !dels.is_empty() {
                for d in dels.iter_mut() {
                    *d = map(&mapped, *d);
                }
                out.del(&dels);
            }
            next += 1;
        }
        Some(())
    }

    /// `LRAT.lratProofToString proof`.
    pub fn to_text(&self) -> String {
        let mut t = Text::with_capacity(self.w.len() * 7);
        for i in 0..self.len() {
            let (kind, r) = self.action(i);
            if kind == DEL {
                t.del(&r[1..1 + r[0] as usize]);
                continue;
            }
            let a = add(kind, r);
            t.add_begin(kind, a.id, a.lits, a.hints.len());
            for &h in a.hints {
                t.hint(h);
            }
            for_groups(a.groups, a.ng, |g, hs| {
                t.group(g, hs.len());
                for &h in hs {
                    t.hint(h);
                }
            });
            t.add_end();
        }
        t.finish()
    }
}

/// Where trimming writes the trimmed proof: an [`IdProof`]'s words, or the certificate text
/// ([`Text`]). An add step is `add_begin`, its hints, for a RAT step `groups_begin` and each
/// group with its hints, then `add_end`; a deletion is `del`.
trait Out {
    fn add_begin(&mut self, kind: u32, id: u32, lits: &[u32], hints: usize);
    fn hint(&mut self, h: u32);
    fn groups_begin(&mut self, groups: usize);
    fn group(&mut self, g: u32, hints: usize);
    fn add_end(&mut self);
    fn del(&mut self, ids: &[u32]);
}

impl Out for IdProof {
    fn add_begin(&mut self, kind: u32, id: u32, lits: &[u32], hints: usize) {
        self.starts.push(self.w.len() as u32);
        self.w.push(kind);
        self.w.push(id);
        if kind != ADD_EMPTY {
            self.w.push(lits.len() as u32);
            self.w.extend_from_slice(lits);
        }
        self.w.push(hints as u32);
    }
    fn hint(&mut self, h: u32) {
        self.w.push(h);
    }
    fn groups_begin(&mut self, groups: usize) {
        self.w.push(groups as u32);
    }
    fn group(&mut self, g: u32, hints: usize) {
        self.w.push(g);
        self.w.push(hints as u32);
    }
    fn add_end(&mut self) {}
    fn del(&mut self, ids: &[u32]) {
        self.starts.push(self.w.len() as u32);
        self.w.push(DEL);
        self.w.push(ids.len() as u32);
        self.w.extend_from_slice(ids);
    }
}

/// `lratProofToString`'s text, written as the steps come, with the number of actions.
struct Text {
    s: Vec<u8>,
    actions: usize,
}

impl Text {
    fn with_capacity(bytes: usize) -> Text {
        Text {
            s: Vec::with_capacity(bytes),
            actions: 0,
        }
    }

    fn finish(self) -> String {
        String::from_utf8(self.s).expect("ASCII")
    }
}

impl Out for Text {
    fn add_begin(&mut self, _kind: u32, id: u32, lits: &[u32], _hints: usize) {
        self.actions += 1;
        push_u32(&mut self.s, id);
        self.s.push(b' ');
        for &l in lits {
            let l = l as i32;
            if l < 0 {
                self.s.push(b'-');
            }
            push_u32(&mut self.s, l.unsigned_abs());
            self.s.push(b' ');
        }
        self.s.extend_from_slice(b"0 ");
    }
    fn hint(&mut self, h: u32) {
        push_u32(&mut self.s, h);
        self.s.push(b' ');
    }
    fn groups_begin(&mut self, _groups: usize) {}
    fn group(&mut self, g: u32, _hints: usize) {
        self.s.push(b'-');
        push_u32(&mut self.s, g);
        self.s.push(b' ');
    }
    fn add_end(&mut self) {
        self.s.extend_from_slice(b"0\n");
    }
    fn del(&mut self, ids: &[u32]) {
        self.actions += 1;
        self.s.extend_from_slice(b"1 d ");
        for &x in ids {
            push_u32(&mut self.s, x);
            self.s.push(b' ');
        }
        self.s.extend_from_slice(b"0\n");
    }
}

/// "00" to "99".
const PAIRS: &[u8; 200] = b"0001020304050607080910111213141516171819\
2021222324252627282930313233343536373839\
4041424344454647484950515253545556575859\
6061626364656667686970717273747576777879\
8081828384858687888990919293949596979899";

/// Appends `x` in decimal, two digits at a time.
#[inline]
fn push_u32(s: &mut Vec<u8>, mut x: u32) {
    let mut buf = [0u8; 10];
    let mut i = buf.len();
    while x >= 100 {
        let r = (x % 100) as usize * 2;
        x /= 100;
        i -= 2;
        buf[i] = PAIRS[r];
        buf[i + 1] = PAIRS[r + 1];
    }
    if x >= 10 {
        let r = x as usize * 2;
        i -= 2;
        buf[i] = PAIRS[r];
        buf[i + 1] = PAIRS[r + 1];
    } else {
        i -= 1;
        buf[i] = b'0' + x as u8;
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
    let (after, text) = if trim {
        p.trim_text()?
    } else {
        (before, p.to_text())
    };
    Some(Cert {
        before,
        after,
        text,
    })
}
