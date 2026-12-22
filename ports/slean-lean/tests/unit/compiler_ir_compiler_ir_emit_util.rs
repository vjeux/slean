//! Unit tests of `slean_lean::compiler_ir::compiler::ir::emit_util`, moved from `src/compiler_ir/compiler/ir/emit_util.rs` (the crate's library has no unit-test
//! target: spec 004 FR34).

#![allow(unused_imports)]

use lean_obj::LArray;
use lean_types::Prod;
use lean_types::init::prelude::Name;
use lean_types::lean::compiler::ir::basic::{
    ArgView, Decl, DeclView, ExprView, FnBody, FnBodyView, IRType, JoinPointId, Param, VarId,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::setup::IRPhases;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use lean_types::{List, ListApi, OptionApi};
use slean_lean::compiler_ir::compiler::init_attr::get_init_fn_name_for_q;
use slean_lean::compiler_ir::compiler::ir::basic::{
    alt_body_ref, decl_name_ref, fn_body_body_ref, fn_body_is_terminal, var_id_beq,
};
use slean_lean::compiler_ir::compiler::ir::emit_util::*;
use slean_rt::containers::TreeSetExt;
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::name::quick_cmp;

mod tests {
    use super::mk_var_jp_maps;
    use lean_obj::{LArray, Nat};
    use lean_types::init::prelude::Name;
    use lean_types::lean::compiler::ir::basic::{
        Alt, AltApi, Arg, ArgApi, CtorInfo, CtorInfoApi, Decl, DeclApi, DeclInfo, DeclInfoApi,
        Expr, ExprApi, FnBody, FnBodyApi, IRType, IRTypeApi, IRTypeView, JoinPointId,
        JoinPointIdApi, Param, ParamApi, VarId, VarIdApi,
    };
    use lean_types::{Option as LOption, OptionApi, ProdApi};
    use slean_rt::containers::hash_map::HashMapExt;

    /// `Name.anonymous` (`lean_box(0)`), built without Init's compiled `Name.anonymous`, which a unit
    /// test binary doesn't link.
    fn anon() -> Name {
        Name::from_obj(lean_obj::Obj::boxed(0))
    }

    fn v(i: u64) -> VarId {
        VarId::mk(Nat::from_u64(i))
    }

    fn call() -> Expr {
        Expr::fap(anon(), LArray::from_vec(vec![]))
    }

    /// spec 023 FR70: `mkVarJPMaps` records the type of every parameter and `let` variable and the
    /// parameters of every join point, inside join point bodies and case alternatives too.
    #[test]
    fn var_jp_maps_collect_every_binding() {
        let j = JoinPointId::mk(Nat::from_u64(1));
        let jp_params = LArray::from_vec(vec![Param::mk(v(2), false, IRType::uint32())]);
        let jp_body = FnBody::vdecl(v(3), IRType::object(), call(), FnBody::ret(Arg::var(v(3))));
        let n = || Nat::from_u64(0);
        let alt = Alt::ctor(
            CtorInfo::mk(anon(), n(), n(), n(), n()),
            FnBody::vdecl(
                v(4),
                IRType::uint64(),
                call(),
                FnBody::jmp(j.clone(), LArray::from_vec(vec![Arg::var(v(4))])),
            ),
        );
        let alts = LArray::from_vec(vec![alt, Alt::default(FnBody::ret(Arg::var(v(1))))]);
        let case = FnBody::case(anon(), v(1), IRType::uint8(), alts);
        let body = FnBody::vdecl(
            v(1),
            IRType::uint8(),
            call(),
            FnBody::jdecl(j.clone(), jp_params, jp_body, case),
        );
        let info = DeclInfo::mk(LOption::none(), Nat::from_u64(1), Nat::from_u64(4));
        let params = LArray::from_vec(vec![Param::mk(v(0), false, IRType::object())]);
        let d = Decl::fdecl(anon(), params, IRType::object(), body, info);
        let maps = mk_var_jp_maps(d);
        let (vs, js) = (maps.fst(), maps.snd());
        assert_eq!(vs.size(), 5);
        let ty = |i| vs.get(&v(i)).map(|t| t.view());
        assert!(matches!(ty(0), Some(IRTypeView::Object)));
        assert!(matches!(ty(1), Some(IRTypeView::Uint8)));
        assert!(matches!(ty(2), Some(IRTypeView::Uint32)));
        assert!(matches!(ty(3), Some(IRTypeView::Object)));
        assert!(matches!(ty(4), Some(IRTypeView::Uint64)));
        assert_eq!(js.size(), 1);
        let xs = js.get(&j).expect("the join point's parameters");
        assert_eq!(xs.len(), 1);
        assert_eq!(xs.get(0).map(|p| p.x().idx()), Some(&Nat::from_u64(2)));
    }
}
