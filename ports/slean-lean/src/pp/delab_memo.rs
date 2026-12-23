//! One delaboration's answers to `unresolveNameGlobalAvoidingLocals?` (src/Lean/ResolveName.lean).
//!
//! `delabConst` asks for every occurrence of a constant, and each answer takes a few hundred
//! resolver steps (the reverse aliases, then every suffix of the name through `resolveGlobalName`
//! and `resolveLocalName`): the delaborator's largest cost on terms that mention the same constants
//! many times. The answer is a function of the environment, the local context, the options, the
//! current namespace, the open declarations, the name and `fullNames` alone (`unresolveNameGlobal?`
//! resolves with `enableLog := false`: it logs nothing and writes no state), so a delaboration
//! (one `delabCore` call, nested ones included) keeps each answer it computed, keyed by those.
//!
//! An entry holds a reference to each object of its key, so no address in the key can name
//! another object while the entry lives, and the table is dropped when the outermost `delabCore`
//! returns. A reuse charges the heartbeats its first computation took, so the count stays the one
//! without the table (spec 001 FR5).

use lean_obj::Obj;
use lean_types::derive::{BEq, Hashable};
use lean_types::init::prelude::Name;
use slean_base::hash::table::FxHashMap;
use std::cell::RefCell;

/// The addresses of the environment, the local context, the options, the current namespace and
/// the open declarations; the name's hash; `fullNames`.
type Key = (usize, usize, usize, usize, usize, u64, bool);

struct Entry {
    /// The key's objects, alive while the entry is.
    _keep: [Obj; 5],
    name: Name,
    answer: lean_types::Option<Name>,
    heartbeats: u64,
}

#[derive(Default)]
struct Table {
    depth: usize,
    entries: FxHashMap<Key, Vec<Entry>>,
}

const TABLE: crate::session::Field<RefCell<Table>> = crate::session::Field(|s| &s.delab_memo.table);

/// The delaborator's memo, this thread's elaboration session's part
/// ([`crate::session::ElabSession`]).
#[derive(Default)]
pub(crate) struct Session {
    table: RefCell<Table>,
}

impl Session {
    pub(crate) fn reset(&self) {
        crate::session::clear(&self.table);
    }
}

/// Keeps answers while it lives: one per `delabCore` call; the outermost one's drop forgets them.
pub struct Scope(());

impl Scope {
    pub fn enter() -> Scope {
        TABLE.with(|t| t.borrow_mut().depth += 1);
        Scope(())
    }
}

/// The scopes this thread is in, noted before an evaluation (`slean_base::scoped`).
pub(crate) fn note() -> slean_base::scoped::PutBack {
    let depth = TABLE.with(|t| t.borrow().depth);
    slean_base::scoped::PutBack::checked(move || {
        TABLE.with(|t| t.try_borrow_mut().ok().map(|_| ()))?;
        Some(Box::new(move || {
            TABLE.with(|t| {
                let mut t = t.borrow_mut();
                t.depth = depth;
                if depth == 0 {
                    t.entries.clear();
                }
            });
        }))
    })
}

impl Drop for Scope {
    fn drop(&mut self) {
        let forgotten = TABLE.with(|t| {
            let mut t = t.borrow_mut();
            t.depth -= 1;
            if t.depth == 0 {
                std::mem::take(&mut t.entries)
            } else {
                FxHashMap::default()
            }
        });
        // the objects are released outside the table's borrow
        drop(forgotten);
    }
}

fn heartbeats() -> u64 {
    lean_types::externs::init::system::io::get_num_heartbeats()
        .to_u64()
        .unwrap_or(u64::MAX)
}

/// The answer for `n` and `full_names` under `objs` (the environment, the local context, the
/// options, the current namespace, the open declarations): a kept one, else `compute`'s, kept when
/// a `Scope` is live.
pub fn unresolve<E>(
    objs: [Obj; 5],
    n: &Name,
    full_names: bool,
    compute: impl FnOnce() -> Result<lean_types::Option<Name>, E>,
) -> Result<lean_types::Option<Name>, E> {
    let key: Key = (
        lean_obj::ffi::as_raw(&objs[0]) as usize,
        lean_obj::ffi::as_raw(&objs[1]) as usize,
        lean_obj::ffi::as_raw(&objs[2]) as usize,
        lean_obj::ffi::as_raw(&objs[3]) as usize,
        lean_obj::ffi::as_raw(&objs[4]) as usize,
        n.hash(),
        full_names,
    );
    let kept = TABLE.with(|t| {
        let t = t.borrow();
        if t.depth == 0 {
            return None;
        }
        Some(t.entries.get(&key).and_then(|es| {
            es.iter()
                .find(|e| e.name.beq(n))
                .map(|e| (e.answer.clone(), e.heartbeats))
        }))
    });
    let live = match kept {
        None => false,
        Some(Some((answer, charged))) => {
            if charged != u64::MAX {
                let now = heartbeats();
                if now != u64::MAX {
                    lean_types::externs::init::system::io::set_num_heartbeats(
                        lean_obj::Nat::from_u64(now.saturating_add(charged)),
                    );
                }
            }
            return Ok(answer);
        }
        Some(None) => true,
    };
    let before = heartbeats();
    let answer = compute()?;
    if live {
        let after = heartbeats();
        let charged = if before == u64::MAX || after == u64::MAX {
            u64::MAX
        } else {
            after.saturating_sub(before)
        };
        let entry = Entry {
            _keep: objs,
            name: n.clone(),
            answer: answer.clone(),
            heartbeats: charged,
        };
        TABLE.with(|t| {
            let mut t = t.borrow_mut();
            if t.depth > 0 {
                t.entries.entry(key).or_default().push(entry);
            }
        });
    }
    Ok(answer)
}
