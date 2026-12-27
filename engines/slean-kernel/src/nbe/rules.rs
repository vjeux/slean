//! The rules of the kernel that supported Lean versions have differently, as Lean v4.38.0 has them. `main` and every
//! version branch has its own version of this file and the same callers, so that merging `main` into a branch
//! cannot change one of them unseen (spec 036 FR13): a rule that starts to differ moves here, and gets a file in
//! slean-kernel-lean's `tests/data/kernel_rules/` with every version's answers (spec 036 FR12).

use slean_term::decl::ConstructorVal;
use slean_term::{ExprId, Terms as _};
use smallvec::SmallVec;

use super::Vk;
use super::block::BlockTc;
use super::value::{Tag, V};
use crate::error::{R, reject};
use crate::loader::EnvLoader;

impl<const OVERLAY: bool, const FLAT: bool, L: EnvLoader> Vk<'_, OVERLAY, FLAT, L> {
    /// `reduce_native` (src/kernel/type_checker.cpp), asked where v4.34.1's `whnf` and `lazy_delta_reduction`
    /// ask it: the value of `Lean.reduceBool c` or `Lean.reduceNat c`, from `c`'s compiled code. The kernel has
    /// no such rule since v4.35.0.
    #[inline(always)]
    pub(super) fn reduce_native(&mut self, _v: V) -> R<Option<V>> {
        Ok(None)
    }

    /// `inductive_reduce_rec` (src/kernel/inductive.h): what a recursor finds its rule by, of its major premise:
    /// `major` reduced, but a proof as it stands (GitHub #25).
    pub(super) fn major_for_its_rule(&mut self, major: V) -> R<V> {
        let t = self.type_of(major)?;
        if self.is_prop(t)? {
            Ok(major)
        } else {
            self.whnf(major)
        }
    }

    /// `is_def_eq_core` (src/kernel/type_checker.cpp): what decides two values before they are reduced, once
    /// they are not equal as they stand: that they are proofs of one proposition or of two.
    #[inline(always)]
    pub(super) fn def_eq_unreduced(&mut self, t: V, s: V) -> R<Option<bool>> {
        self.proof_irrel(t, s)
    }

    /// `is_def_eq_core`: what decides two values reduced as far as they are without unfolding a definition:
    /// nothing.
    #[inline(always)]
    pub(super) fn def_eq_reduced(&mut self, _t: V, _s: V) -> R<Option<bool>> {
        Ok(None)
    }

    /// `try_eta_struct_core` (src/kernel/type_checker.cpp) for `s`, constructor `c` of a structure applied to
    /// another number of arguments than its parameters and fields. With fewer: whether `t` has its type, and
    /// applied to the same new variables for the missing ones, its fields (GitHub #22). With more, as only a
    /// question can have it, `s` has no type: an error, once `t`'s type is found.
    pub(super) fn eta_struct_other_arity(&mut self, t: V, s: V, c: &ConstructorVal) -> R<bool> {
        let (t_type, s_type) = (self.type_of(t)?, self.type_of(s)?);
        if !self.def_eq(t_type, s_type)? {
            return Ok(false);
        }
        let mut opened: SmallVec<[V; 4]> = SmallVec::new();
        let r = self.eta_struct_applied(t, s, s_type, c, &mut opened);
        for &x in opened.iter().rev() {
            self.close(x);
        }
        r
    }

    /// [`Vk::eta_struct_other_arity`] past the types, the variables it makes added to `opened`, each named after its
    /// field. (`s_type` is read as written: a constructor's type is its parameters and fields, then its structure.)
    fn eta_struct_applied(
        &mut self,
        t: V,
        s: V,
        mut s_type: V,
        c: &ConstructorVal,
        opened: &mut SmallVec<[V; 4]>,
    ) -> R<bool> {
        while matches!(self.tag(s_type), Tag::Pi | Tag::PiTyped) {
            let d = self.dom(s_type)?;
            let x = self.open_local(d, V::NONE);
            self.note_binder(x, ExprId(self.node(s_type).a));
            opened.push(x);
            s_type = self.inst(s_type, x)?;
        }
        // Applications as they stand, `t` a lambda or not: a projection reduces its structure.
        let (t, s) = (self.mk_apps(t, opened), self.mk_apps(s, opened));
        let args = self.args(s);
        if args.len() != c.num_params as usize + c.num_fields as usize {
            return Ok(false);
        }
        for (i, &a) in args.iter().skip(c.num_params as usize).enumerate() {
            let p = self.mk_proj(c.induct, i as u32, t);
            if !self.def_eq(p, a)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// `environment::add_inductive` (src/kernel/inductive.cpp): what each type of the block and of its constructors
/// must be before anything is checked, besides free of metavariables, free variables and the names of auxiliary
/// types: free of variables no binder binds.
pub(super) fn check_block_type<const FLAT: bool, L: EnvLoader>(
    tc: &mut BlockTc<'_, '_, FLAT, L>,
    ty: ExprId,
) -> R<()> {
    if tc.st().expr(ty).loose_bvar_range() > 0 {
        return reject(super::terms::LOOSE_BVARS);
    }
    Ok(())
}

/// `check_uniform_ind_occs`, `elim_nested_inductive_fn` and `add_inductive_fn` (src/kernel/inductive.cpp): the number of parameters that
/// the kernel goes by, for the `nparams` of a declaration. One that is no scalar is refused, and any other is read as a `size_t`, whole.
pub(super) fn parameter_count(nparams: Option<usize>) -> R<usize> {
    match nparams {
        Some(n) => Ok(n),
        None => reject("invalid inductive datatype, number of parameters is too big"),
    }
}
