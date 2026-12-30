//! The rules of the kernel that supported Lean versions have differently, as Lean v4.37.0 has them. `main` and every
//! version branch has its own version of this file and the same callers, so that merging `main` into a branch
//! cannot change one of them unseen (spec 036 FR13): a rule that starts to differ moves here, and gets a file in
//! slean-kernel-lean's `tests/data/kernel_rules/` with every version's answers (spec 036 FR12).

use slean_term::decl::{ConstantInfo, ConstructorVal, RecursorVal};
use slean_term::{ExprId, LevelView, NameId, Shape, Terms as _};
use smallvec::SmallVec;

use super::Vk;
use super::block::BlockTc;
use super::value::{Tag, V};
use crate::error::{R, reject};
use crate::loader::EnvLoader;
use crate::names::Names;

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

    /// `to_cnstr_when_structure` (src/kernel/inductive.h): whether recursor `r` takes its major premise, no
    /// constructor application and of the structure type `e_type`, for the constructor applied to its
    /// projections: when `r` eliminates into every sort, whatever the major premise is (GitHub #33). Lean tells
    /// that by the number of `r`'s universe parameters, another than of the first type of its block. (For a
    /// proof, `r`'s type must say so too, as every recursor the kernel makes does: one made by hand with a
    /// universe parameter to spare could take data out of a proof.)
    pub(super) fn expands_major(&mut self, r: &RecursorVal, e_type: V) -> R<bool> {
        let Some(&first) = r.all.first() else {
            return Ok(false);
        };
        // (whatever constant has that name; a wrong import can have none: spec 014 FR113)
        let first = self.get(first)?.cval();
        let every_sort = first.level_params.len() != r.cval.level_params.len();
        Ok(every_sort && (!self.is_prop(e_type)? || self.motive_is_of_any_sort(r)))
    }

    /// Whether the type of `r`'s first motive ends in `Sort u`, for a universe parameter `u` of `r`'s that the
    /// first type of its block does not have.
    fn motive_is_of_any_sort(&self, r: &RecursorVal) -> bool {
        let mut t = r.cval.ty;
        for _ in 0..r.num_params {
            let Shape::Pi(_, b) = self.ex(t).shape() else {
                return false;
            };
            t = b;
        }
        let Shape::Pi(mut t, _) = self.ex(t).shape() else {
            return false;
        };
        while let Shape::Pi(_, b) = self.ex(t).shape() {
            t = b;
        }
        let Shape::Sort(l) = self.ex(t).shape() else {
            return false;
        };
        let LevelView::Param(u) = self.st.level_view(l) else {
            return false;
        };
        let own = match r.all.first().and_then(|&first| self.decl(first)) {
            Some(ConstantInfo::Induct(v)) => v.cval.level_params.contains(&u),
            _ => true,
        };
        r.cval.level_params.contains(&u) && !own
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
    ///
    /// So for a constructor whose numbers are its type's, as the kernel makes every one. A wrong import can say others, and Lean goes on whatever they are: where there are
    /// fewer arguments than they say, `s` gets all that its type still wants; and each argument behind so many parameters is compared with a field (none where there are no more),
    /// with an error where there's no such field.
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
        let is_short = self.args(s).len() < c.arity();
        while is_short && matches!(self.tag(s_type), Tag::Pi | Tag::PiTyped) {
            let d = self.dom(s_type)?;
            let x = self.open_local(d, V::NONE);
            self.note_binder(x, ExprId(self.node(s_type).a));
            opened.push(x);
            s_type = self.inst(s_type, x)?;
        }
        // Applications as they stand, `t` a lambda or not: a projection reduces its structure.
        let (t, s) = (self.mk_apps(t, opened), self.mk_apps(s, opened));
        let args = self.args(s);
        for (i, &a) in args.iter().skip(c.num_params as usize).enumerate() {
            let p = self.mk_proj(c.induct, i as u32, t);
            if !self.def_eq(p, a)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// spec 014 FR111: whether a check may leave a closed `Bool` to the machine that runs it as a program ([`crate::rules`]): no, the machine's steps are v4.36.0's. Here a recursor
/// asks what type its major premise has, and takes a proof as it stands ([`Vk::major_for_its_rule`]). The machine goes by no type, and reduces what its type's name doesn't call a
/// proof.
pub const HAS_THE_MACHINES_STEPS: bool = false;

/// The names that this release's kernel has a rule for, whatever constant has one, beside those of all releases (`Quot.lift`, `Quot.ind`, the operations on `Nat`): none. (Up to
/// v4.34.1 `Lean.reduceBool` and `Lean.reduceNat`: [`Vk::reduce_native`].)
pub(crate) fn names_with_a_rule(_n: &Names) -> [NameId; 0] {
    []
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
