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
        crate::compiler::lcnf::basic_ports::entries::let_value_update_fvar_imp(pu, e.clone(), fvar_id, args)
    }

    pub fn let_value_update_fap_imp(
        pu: Purity,
        e: &LetValue,
        decl_name: Name,
        args: LArray<Arg>,
    ) -> LetValue {
        crate::compiler::lcnf::basic_ports::entries::let_value_update_fap_imp(pu, e.clone(), decl_name, args)
    }

    pub fn let_value_update_pap_imp(
        pu: Purity,
        e: &LetValue,
        decl_name: Name,
        args: LArray<Arg>,
    ) -> LetValue {
        crate::compiler::lcnf::basic_ports::entries::let_value_update_pap_imp(pu, e.clone(), decl_name, args)
    }

    pub fn update_jmp_imp(pu: Purity, c: &Code, fvar_id: FVarId, args: LArray<Arg>) -> Code {
        crate::compiler::lcnf::basic_ports::entries::update_jmp_imp(pu, c.clone(), fvar_id, args)
    }

    pub fn extract_let_value_entry(
        m: &mut ExtractM<'_>,
        e: LetValue,
    ) -> Result<(), lean_types::lean::exception::Exception> {
        crate::compiler::lcnf::extract_closed::entries::extract_let_value_entry(m, &e)
    }

    pub fn replay_fn(
        phase: Phase,
        old_state: Obj,
        new_state: &Obj,
        new_consts: &lean_types::List<Name>,
        s: Obj,
    ) -> Obj {
        crate::compiler::phase_ext_startup::replay_fn(phase, &old_state, new_state, new_consts, s)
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
        crate::compiler::lcnf::constant_fold::folder_left_annihilator(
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
        crate::compiler::lcnf::constant_fold::folder_right_annihilator(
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

// v4.33 and v4.34: these take the value they update borrowed, and `quoteString` its string owned.
slean_version::if_lt_4_35! {
    pub fn let_value_update_reset_imp_v433(
        pu: lean_types::lean::compiler::lcnf::basic::Purity,
        e: &lean_types::lean::compiler::lcnf::basic::LetValue,
        n2: lean_obj::Nat,
        fvar_id2: lean_types::lean::expr::FVarId,
    ) -> lean_types::lean::compiler::lcnf::basic::LetValue {
        crate::compiler::lcnf::basic_ports::entries::let_value_update_reset_imp(pu, e.clone(), n2, fvar_id2)
    }

    pub fn let_value_update_box_imp_v433(
        pu: lean_types::lean::compiler::lcnf::basic::Purity,
        e: &lean_types::lean::compiler::lcnf::basic::LetValue,
        ty2: lean_types::lean::expr::Expr,
        fvar_id2: lean_types::lean::expr::FVarId,
    ) -> lean_types::lean::compiler::lcnf::basic::LetValue {
        crate::compiler::lcnf::basic_ports::entries::let_value_update_box_imp(pu, e.clone(), ty2, fvar_id2)
    }

    pub fn update_let_imp_v433(
        pu: lean_types::lean::compiler::lcnf::basic::Purity,
        c: &lean_types::lean::compiler::lcnf::basic::Code,
        decl2: lean_types::lean::compiler::lcnf::basic::LetDecl,
        k2: lean_types::lean::compiler::lcnf::basic::Code,
    ) -> lean_types::lean::compiler::lcnf::basic::Code {
        crate::compiler::lcnf::basic_ports::entries::update_let_imp(pu, c.clone(), decl2, k2)
    }

    pub fn update_fun_imp_v433(
        pu: lean_types::lean::compiler::lcnf::basic::Purity,
        c: &lean_types::lean::compiler::lcnf::basic::Code,
        decl2: lean_types::lean::compiler::lcnf::basic::FunDecl,
        k2: lean_types::lean::compiler::lcnf::basic::Code,
    ) -> lean_types::lean::compiler::lcnf::basic::Code {
        crate::compiler::lcnf::basic_ports::entries::update_fun_imp(pu, c.clone(), decl2, k2)
    }

    pub fn update_del_imp_v433(
        pu: lean_types::lean::compiler::lcnf::basic::Purity,
        c: &lean_types::lean::compiler::lcnf::basic::Code,
        fvar_id2: lean_types::lean::expr::FVarId,
        k2: lean_types::lean::compiler::lcnf::basic::Code,
    ) -> lean_types::lean::compiler::lcnf::basic::Code {
        crate::compiler::lcnf::basic_ports::entries::update_del_imp(pu, c.clone(), fvar_id2, k2)
    }

    pub fn quote_string_entry_v433(s: lean_obj::LString) -> lean_obj::LString {
        crate::compiler::lcnf::impure::emit_c::quote_string_entry(&s)
    }
}
