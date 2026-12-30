//! spec 046 FR10: functions of a unit that call each other in a circle, each as its last instruction. In C's convention such a call is a jump where the callee takes no more
//! of the stack than the caller was given ([`super::given`]). Where one of a circle takes more than another, that other one has an inner entry, which is given as much
//! as the widest takes. Its code is there, and the circle's calls jump there. Everybody else calls it by its own name: that entry lays that down and calls the inner one. (clang
//! puts small functions of such a circle into one another and has a loop. Else Lean's C takes more of the stack at each turn there.)

use super::convention::calls_at_ends;
use super::given::{Given, Passing};
use super::{Jit, aot};
use crate::code::{FxMap, intern};
use crate::name::Name;
use crate::types::{Decl, Expr};
use cranelift_codegen::ir::InstBuilder as _;
use cranelift_module::Linkage;

/// How many bytes of the stack each function needs to be given, where `takes` says how many it takes and `calls` which others it calls at its ends: as many as the widest of the
/// circles that it's in.
fn needed(takes: &[usize], calls: &[Vec<usize>]) -> Vec<usize> {
    let mut called_by = vec![Vec::new(); calls.len()];
    for (f, its) in calls.iter().enumerate() {
        its.iter().for_each(|g| called_by[*g].push(f));
    }
    // all that one comes to from `f` by one call and more
    let from = |f: usize, by: &[Vec<usize>]| {
        let mut found = crate::code::FxSet::default();
        let mut next = by[f].clone();
        while let Some(g) = next.pop() {
            if found.insert(g) {
                next.extend(&by[g]);
            }
        }
        found
    };
    let mut needed = takes.to_vec();
    for (wide, bytes) in takes.iter().enumerate().filter(|(_, bytes)| **bytes > 0) {
        let behind = from(wide, &called_by);
        for f in from(wide, calls).intersection(&behind) {
            needed[*f] = needed[*f].max(*bytes);
        }
    }
    needed
}

impl Jit {
    /// Declares the inner entries of the unit's functions `decls` that need one.
    pub(super) fn declare_inner(&mut self, decls: &[&Decl]) -> Result<(), String> {
        let Some(passing) = Passing::of(self.m_ref().isa()) else {
            return Ok(());
        };
        let at: FxMap<&Name, usize> = (decls.iter().enumerate())
            .map(|(k, d)| (d.name(), k))
            .collect();
        let how: Vec<_> = decls.iter().map(|d| self.convention(*d, false)).collect();
        let takes: Vec<usize> = (how.iter())
            .map(|how| Given::of(passing, &how.sig().params).bytes())
            .collect();
        // (one that returns in registers has an entry of its own for that, and its calls are others)
        let is_plain =
            |k: usize| !how[k].takes_an_array() && !self.mv.contains_key(&intern(decls[k].name()));
        let calls = |(k, d): (usize, &&Decl)| {
            let Decl::Fdecl { body, .. } = d else {
                return Vec::new();
            };
            let ends = calls_at_ends(body);
            let callee = ends.into_iter().filter_map(|call| match call {
                Expr::Fap(f, ys) if !ys.is_empty() => at.get(f).copied(),
                _ => None,
            });
            let jumps = |g: &usize| {
                *g != k
                    && is_plain(k)
                    && is_plain(*g)
                    && how[k].sig().returns == how[*g].sig().returns
            };
            callee.filter(jumps).collect()
        };
        let calls: Vec<Vec<usize>> = decls.iter().enumerate().map(calls).collect();
        for (k, needed) in needed(&takes, &calls).into_iter().enumerate() {
            if needed == takes[k] {
                continue;
            }
            let given = Given::of(passing, &how[k].sig().params).with_bytes(needed);
            let sym = format!("{}$in", self.c_name(decls[k]));
            let sig = given.signature(how[k].sig());
            let id = self.m().declare_function(&sym, Linkage::Local, &sig);
            let id = id.map_err(|e| format!("{sym}: {e}"))?;
            self.inner.insert(intern(decls[k].name()), (id, needed));
        }
        Ok(())
    }

    /// Defines the entry of `d` for everybody but its circle, which calls its inner one.
    pub(super) fn define_outer(&mut self, d: &Decl) -> Result<(), String> {
        let id = intern(d.name());
        let (inner, bytes) = self.inner[&id];
        let (own, _) = self.defined[&id].clone();
        let how = self.convention(d, false);
        let passing = Passing::of(self.m_ref().isa()).expect("it has an inner entry");
        let given = Given::of(passing, &how.sig().params).with_bytes(bytes);
        aot::define_with(self, own, how.sig().clone(), d.name(), |t, params| {
            let args = given.laid_down(&mut t.b, &how.sig().params, params);
            let inner = t.func_ref(inner);
            let call = t.b.ins().call(inner, &args);
            let gives = t.b.inst_results(call).to_vec();
            t.b.ins().return_(&gives);
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 046 FR10: each function of a circle is given what the widest one takes, and nobody else more than it takes: not who calls into a circle, nor who's called out of one.
    #[test]
    fn each_of_a_circle_has_room_for_the_widest() {
        // 0 calls into the circle of 1, 2 and 3, which 4 is called out of; 5 and 6 are another one; 7 calls itself through 8 and 9, which are in no other
        let calls = [
            vec![1],
            vec![2],
            vec![3, 4],
            vec![1],
            vec![],
            vec![6],
            vec![5],
            vec![8],
            vec![9],
            vec![7, 5],
        ];
        let takes = [0, 0, 24, 8, 72, 0, 0, 1, 0, 0];
        assert_eq!(needed(&takes, &calls), [0, 24, 24, 24, 72, 0, 0, 1, 1, 1]);
        assert_eq!(needed(&[4, 0], &[vec![1], vec![]]), [4, 0]);
        assert!(needed(&[], &[]).is_empty());
    }
}
