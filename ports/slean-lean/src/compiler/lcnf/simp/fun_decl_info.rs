//! Port of `Lean.Compiler.LCNF.Simp.FunDeclInfo` (`src/Lean/Compiler/LCNF/Simp/FunDeclInfo.lean`):
//! the local function declarations' occurrence statistics that decide whether the simplifier
//! inlines them. A `FunDeclInfoMap` has one field, its `Std.HashMap FVarId FunDeclInfo`.
//! `FunDeclInfoMap.format` prints through lean-derive's `Repr FunDeclInfo`.

use crate::compiler::lcnf::simp::find_fun_decl_follow;
use lean_types::lean::compiler::lcnf::basic::{Arg, ArgView, Code, CodeView, LetValueView};
use lean_types::lean::compiler::lcnf::simp::fun_decl_info::{
    FunDeclInfo, FunDeclInfoMap, FunDeclInfoMapApi,
};
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::FVarId;
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::CompilerM;
use lean_types::{Boxed, prelude::*};
use slean_rt::containers::hash_map::HashMapExt;

type Map = HashMap<FVarId, Boxed<FunDeclInfo>>;

fn info(map: &Map, f: &FVarId) -> Option<FunDeclInfo> {
    map.get(f).map(|b| b.get())
}

fn set(map: Map, f: &FVarId, i: FunDeclInfo) -> Map {
    map.insert(f.clone(), Boxed::new(i))
}

/// `FunDeclInfoMap.add`: a first occurrence is `.once`, a second `.many`.
pub(crate) fn add_occ(map: Map, f: &FVarId) -> Map {
    match info(&map, f) {
        Some(FunDeclInfo::Once) => set(map, f, FunDeclInfo::Many),
        None => set(map, f, FunDeclInfo::Once),
        _ => map,
    }
}

/// `FunDeclInfoMap.addHo`: an occurrence as an argument makes the function `.many`.
pub(crate) fn add_ho_occ(map: Map, f: &FVarId) -> Map {
    match info(&map, f) {
        Some(FunDeclInfo::Once) | None => set(map, f, FunDeclInfo::Many),
        _ => map,
    }
}

/// `FunDeclInfoMap.update`'s traversal (`go`, `addLetValueOccs`, `addArgOcc`).
fn update_map(
    m: &mut CompilerM<'_>,
    mut map: Map,
    code: &Code,
    must_inline: bool,
) -> Result<Map, Exception> {
    fn arg_occ(m: &mut CompilerM<'_>, map: Map, a: &Arg) -> Result<Map, Exception> {
        Ok(match a.view() {
            ArgView::Fvar { fvar_id } => match find_fun_decl_follow(m, fvar_id)? {
                Some(fd) => add_ho_occ(map, fd.fvar_id()),
                None => map,
            },
            _ => map,
        })
    }
    let mut c = code;
    loop {
        match c.view() {
            CodeView::Let { decl, k } => {
                match decl.value().view() {
                    LetValueView::Const { args, .. } => {
                        for a in args.iter() {
                            map = arg_occ(m, map, a)?;
                        }
                    }
                    LetValueView::Fvar { fvar_id, args } => {
                        if let Some(fd) = find_fun_decl_follow(m, fvar_id)? {
                            map = add_occ(map, fd.fvar_id());
                            for a in args.iter() {
                                map = arg_occ(m, map, a)?;
                            }
                        }
                    }
                    _ => {}
                }
                c = k;
            }
            CodeView::Fun { decl, k } => {
                if must_inline {
                    map = set(map, decl.fvar_id(), FunDeclInfo::MustInline);
                }
                map = update_map(m, map, decl.value(), must_inline)?;
                c = k;
            }
            CodeView::Jp { decl, k } => {
                map = update_map(m, map, decl.value(), must_inline)?;
                c = k;
            }
            CodeView::Cases { cases } => {
                for alt in cases.alts().iter() {
                    map = update_map(
                        m,
                        map,
                        crate::compiler::lcnf::basic::alt_code(alt),
                        must_inline,
                    )?;
                }
                return Ok(map);
            }
            CodeView::Jmp { fvar_id, args } => {
                let fd = crate::compiler::lcnf::compiler_m_ports::get_fun_decl(
                    m,
                    lean_types::lean::compiler::lcnf::basic::Purity::Pure,
                    fvar_id,
                )?;
                map = add_occ(map, fd.fvar_id());
                for a in args.iter() {
                    map = arg_occ(m, map, a)?;
                }
                return Ok(map);
            }
            _ => return Ok(map),
        }
    }
}

/// Port entries of `Lean.Compiler.LCNF.Simp.FunDeclInfo`.
pub mod entries {
    use super::*;

    /// `FunDeclInfoMap.add`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.FunDeclInfoMap.add")]
    pub fn add(s: FunDeclInfoMap, f: FVarId) -> FunDeclInfoMap {
        FunDeclInfoMap::mk(add_occ(s.map().clone(), &f))
    }
    /// `FunDeclInfoMap.addHo`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.FunDeclInfoMap.addHo")]
    pub fn add_ho(s: FunDeclInfoMap, f: FVarId) -> FunDeclInfoMap {
        FunDeclInfoMap::mk(add_ho_occ(s.map().clone(), &f))
    }
    /// `FunDeclInfoMap.addMustInline`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.FunDeclInfoMap.addMustInline")]
    pub fn add_must_inline(s: FunDeclInfoMap, f: FVarId) -> FunDeclInfoMap {
        FunDeclInfoMap::mk(set(s.map().clone(), &f, FunDeclInfo::MustInline))
    }
    /// `FunDeclInfoMap.restore`: the entry erased (`none`) or put back.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.FunDeclInfoMap.restore")]
    pub fn restore(
        s: FunDeclInfoMap,
        f: FVarId,
        saved: lean_types::Option<Boxed<FunDeclInfo>>,
    ) -> FunDeclInfoMap {
        let map = s.map().clone();
        FunDeclInfoMap::mk(match saved.get() {
            None => map.erase(&f),
            Some(i) => map.insert(f, i.clone()),
        })
    }
    /// `FunDeclInfoMap.update s code mustInline`.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.FunDeclInfoMap.update", boxed)]
    pub fn update(
        m: &mut CompilerM<'_>,
        s: FunDeclInfoMap,
        code: Code,
        must_inline: bool,
    ) -> Result<FunDeclInfoMap, Exception> {
        Ok(FunDeclInfoMap::mk(update_map(
            m,
            s.map().clone(),
            &code,
            must_inline,
        )?))
    }

    /// `FunDeclInfoMap.format s`: `\n<binder name> ↦ <repr info>` per entry, in the order of
    /// `s.map.toList` (the hash map's fold order); the `Repr` is lean-derive's.
    #[lean_obj::lean_export("Lean.Compiler.LCNF.Simp.FunDeclInfoMap.format", boxed)]
    pub fn format(
        m: &mut CompilerM<'_>,
        s: &FunDeclInfoMap,
    ) -> Result<lean_types::init::data::format::basic::Format, Exception> {
        use lean_types::init::data::format::basic::{Format, FormatApi};
        let entries = s.map().fold(Vec::new(), |mut acc, f, info| {
            acc.push((f.clone(), info.get()));
            acc
        });
        let mut result = Format::nil();
        for (f, info) in entries {
            let name = crate::compiler::lcnf::compiler_m_ports::get_binder_name(m, &f)?;
            let name = Format::text(
                slean_init::core_data::init::data::to_string::name::name_to_string(name, true),
            );
            let repr = ::lean_types::lean::compiler::lcnf::simp::fun_decl_info::lean_compiler_lcnf_simp_inst_repr_fun_decl_info_repr::<crate::data::derive_rt::Rt>(
                info,
                &lean_obj::Nat::from_u64(0),
            );
            let line = Format::append(
                Format::append(name, Format::text(lean_obj::LString::new(" ↦ "))),
                repr,
            );
            result = Format::append(
                Format::append(result, Format::text(lean_obj::LString::new("\n"))),
                line,
            );
        }
        Ok(result)
    }
}
