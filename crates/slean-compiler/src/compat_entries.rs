//! Multi-version C-ABI compatibility entry trampolines for `slean-compiler` (spec 036 FR2, FR4).
//!
//! Referenced only from `crates/slean-compiler/ports-compat.txt` on non-default Lean versions.

#![forbid(unsafe_code)]

slean_version::if_lt_4_36! {
    use lean_obj::{LArray, Obj};
    use lean_types::init::prelude::Name;
    use lean_types::lean::compiler::lcnf::basic::{Arg, Code, LetValue, Purity};
    use lean_types::lean::compiler::lcnf::compiler_m::Phase;
    use lean_types::lean::compiler::lcnf::simp::constant_fold::Literal;
    use lean_types::lean::expr::FVarId;
    use lean_types::monad::{ExtractM, LcnfFolderM};

    pub fn let_value_update_fvar_imp(
        pu: Purity,
        e: &LetValue,
        fvar_id: FVarId,
        args: LArray<Arg>,
    ) -> LetValue {
        crate::lcnf::basic_ports::entries::let_value_update_fvar_imp(pu, e.clone(), fvar_id, args)
    }

    pub fn let_value_update_fap_imp(
        pu: Purity,
        e: &LetValue,
        decl_name: Name,
        args: LArray<Arg>,
    ) -> LetValue {
        crate::lcnf::basic_ports::entries::let_value_update_fap_imp(pu, e.clone(), decl_name, args)
    }

    pub fn let_value_update_pap_imp(
        pu: Purity,
        e: &LetValue,
        decl_name: Name,
        args: LArray<Arg>,
    ) -> LetValue {
        crate::lcnf::basic_ports::entries::let_value_update_pap_imp(pu, e.clone(), decl_name, args)
    }

    pub fn update_jmp_imp(pu: Purity, c: &Code, fvar_id: FVarId, args: LArray<Arg>) -> Code {
        crate::lcnf::basic_ports::entries::update_jmp_imp(pu, c.clone(), fvar_id, args)
    }

    pub fn extract_let_value_entry(
        m: &mut ExtractM<'_>,
        e: LetValue,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::lcnf::extract_closed::entries::extract_let_value_entry(m, &e)
    }

    pub fn replay_fn(
        phase: Phase,
        old_state: Obj,
        new_state: &Obj,
        new_consts: &lean_types::List<Name>,
        s: Obj,
    ) -> Obj {
        crate::phase_ext_startup::replay_fn(phase, &old_state, new_state, new_consts, s)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn folder_left_annihilator(
        fm: &mut LcnfFolderM<'_>,
        inst: Literal<Obj>,
        beq: lean_types::init::prelude::BEq<Obj>,
        annihilator: Obj,
        zero: Obj,
        op: &Obj,
        args: &LArray<Arg>,
    ) -> Result<lean_types::Option<LetValue>, lean_types::lean::exception::Exception> {
        crate::lcnf::constant_fold::folder_left_annihilator(
            fm,
            inst.clone(),
            beq,
            inst,
            annihilator,
            zero,
            op,
            args,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn folder_right_annihilator(
        fm: &mut LcnfFolderM<'_>,
        inst: Literal<Obj>,
        beq: lean_types::init::prelude::BEq<Obj>,
        annihilator: Obj,
        zero: Obj,
        op: &Obj,
        args: &LArray<Arg>,
    ) -> Result<lean_types::Option<LetValue>, lean_types::lean::exception::Exception> {
        crate::lcnf::constant_fold::folder_right_annihilator(
            fm,
            inst.clone(),
            beq,
            inst,
            annihilator,
            zero,
            op,
            args,
        )
    }
}
