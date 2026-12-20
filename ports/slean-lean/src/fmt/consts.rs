//! Closed constants (`lean_consts`) for `Lean.Fmt.{Core,FmtM}` modules.

#![forbid(unsafe_code)]
/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    lean_obj::global! {
        pub static G_L_LEAN_FMT_INSTINHABITEDCOMMENT_DEFAULT: lean_obj::Obj = "l_Lean_Fmt_instInhabitedComment_default";
        pub static G_L_LEAN_FMT_INSTINHABITEDTAGGEDDOC_DEFAULT: lean_obj::Obj = "l_Lean_Fmt_instInhabitedTaggedDoc_default";
    }
    use lean_obj::cst::{boxed, ctor, obj, s};
    lean_obj::import! {
        fn f_l_lean_parser_term_explicitbinder(a0: u8) -> lean_obj::Obj = "l_Lean_Parser_Term_explicitBinder";
        fn f_l_lean_parser_term_implicitbinder(a0: u8) -> lean_obj::Obj = "l_Lean_Parser_Term_implicitBinder";
        fn f_l_lean_parser_term_strictimplicitbinder(a0: u8) -> lean_obj::Obj = "l_Lean_Parser_Term_strictImplicitBinder";
        fn f_lean_mk_array(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "lean_mk_array";
    }

    const fn newline_failure_set() -> u16 {
        let mut acc = 0u16;
        let mut i = 0u16;
        while i < 16 {
            let is_full_after = (i & 1) != 0;
            let is_initial_before = (i & 8) != 0;
            if is_full_after || is_initial_before {
                acc |= 1u16 << i;
            }
            i += 1;
        }
        acc
    }

    const fn text_failure_set(is_empty: bool) -> u16 {
        let mut acc = 0u16;
        let mut i = 0u16;
        while i < 16 {
            let full_before = (i & 2) != 0;
            let full_after = (i & 1) != 0;
            let init_before = (i & 8) != 0;
            let init_after = (i & 4) != 0;
            let fail_full =
                (!full_before && full_after) || (full_before && full_after && !is_empty);
            let fail_init =
                (!init_before && init_after) || (init_before && init_after && !is_empty);
            if fail_full || fail_init {
                acc |= 1u16 << i;
            }
            i += 1;
        }
        acc
    }

    fn doc_newline(f: &str) -> lean_obj::Obj {
        let empty = f.is_empty();
        let fs = newline_failure_set();
        let nfs = !fs;
        let max_nl = ctor(1, [boxed(1)], 0).finish();
        ctor(1, [max_nl, s(f)], 8)
            .u16(0, fs)
            .u16(2, nfs)
            .u8(4, if empty { 1 } else { 2 })
            .u8(5, if empty { 1 } else { 0 })
            .u8(6, 1)
            .u8(7, 0)
            .finish()
    }

    fn doc_text(text: &str) -> lean_obj::Obj {
        let empty = text.is_empty();
        let fs = text_failure_set(empty);
        let nfs = !fs;
        let nls = text.bytes().filter(|&b| b == b'\n').count();
        let max_nl = ctor(1, [boxed(nls)], 0).finish();
        ctor(2, [max_nl, s(text)], 8)
            .u16(0, fs)
            .u16(2, nfs)
            .u8(4, if empty { 0 } else { 2 })
            .u8(5, if empty { 1 } else { 0 })
            .u8(6, 0)
            .u8(7, 0)
            .finish()
    }

    fn doc_unflattenable_nl() -> lean_obj::Obj {
        let d = doc_newline(" ");
        let max_nl = ctor(1, [boxed(1)], 0).finish();
        // `unflattenable` = tag 5: failureSet=0, neverFailsSet=0, alwaysEmptiness=2, alwaysNonEmptiness=0, atomicness=4 (nonAtomic), containsGuarded=0
        ctor(5, [max_nl, d], 8)
            .u16(0, 0)
            .u16(2, 0)
            .u8(4, 2)
            .u8(5, 0)
            .u8(6, 4)
            .u8(7, 0)
            .finish()
    }

    fn doc_either_space_hard_nl() -> lean_obj::Obj {
        let a = doc_text(" ");
        let b = doc_unflattenable_nl();
        let fs = text_failure_set(false) & 0;
        let nfs = !text_failure_set(false) | 0;
        let max_nl = ctor(1, [boxed(1)], 0).finish();
        // `either` = tag 14: alwaysEmptiness=max(2,2)=2, alwaysNonEmptiness=max(0,0)=0, atomicness=4, containsGuarded=0
        ctor(14, [max_nl, a, b], 8)
            .u16(0, fs)
            .u16(2, nfs)
            .u8(4, 2)
            .u8(5, 0)
            .u8(6, 4)
            .u8(7, 0)
            .finish()
    }

    fn untagged(d: lean_obj::Obj) -> lean_obj::Obj {
        ctor(0, [d, boxed(0)], 0).finish()
    }
    #[lean_obj::lean_export("Lean.Fmt.instInhabitedFullnessState", module = "Lean.Fmt.Core.Basic")]
    pub fn c_l_lean_fmt_instinhabitedfullnessstate() -> u8 {
        0
    }
    #[lean_obj::lean_export(
        "Lean.Fmt.instInhabitedFullnessState._aux_1",
        module = "Lean.Fmt.Core.Basic"
    )]
    pub fn c_l_lean_fmt_instinhabitedfullnessstate_aux_1() -> u8 {
        0
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedTagId", module = "Lean.Fmt.Core.Basic")] pub c_l_lean_fmt_instinhabitedtagid "Lean.Fmt.instInhabitedTagId" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedTagId._aux_1", module = "Lean.Fmt.Core.Basic")] pub c_l_lean_fmt_instinhabitedtagid_aux_1 "Lean.Fmt.instInhabitedTagId._aux_1" = {
        let x_1 = boxed(0);
        x_1
    } }
    #[lean_obj::lean_export("Lean.Fmt.newlineFailureSet", module = "Lean.Fmt.Core.Basic")]
    pub fn c_l_lean_fmt_newlinefailureset() -> u16 {
        newline_failure_set()
    }
    #[lean_obj::lean_export(
        "_private.Lean.Fmt.Core.Basic.0.Lean.Fmt.textFailureSet.emptyTextFailureSet",
        module = "Lean.Fmt.Core.Basic"
    )]
    pub fn c_l_private_lean_fmt_core_basic_0_lean_fmt_textfailureset_emptytextfailureset() -> u16 {
        text_failure_set(true)
    }
    #[lean_obj::lean_export(
        "_private.Lean.Fmt.Core.Basic.0.Lean.Fmt.textFailureSet.nonEmptyTextFailureSet",
        module = "Lean.Fmt.Core.Basic"
    )]
    pub fn c_l_private_lean_fmt_core_basic_0_lean_fmt_textfailureset_nonemptytextfailureset() -> u16
    {
        text_failure_set(false)
    }
    #[lean_obj::lean_export(
        "Lean.Fmt.instInhabitedFormattingError",
        module = "Lean.Fmt.Core.Formatter"
    )]
    pub fn c_l_lean_fmt_instinhabitedformattingerror() -> u8 {
        0
    }
    #[lean_obj::lean_export(
        "Lean.Fmt.instInhabitedFormattingError.default",
        module = "Lean.Fmt.Core.Formatter"
    )]
    pub fn c_l_lean_fmt_instinhabitedformattingerror_default() -> u8 {
        0
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedPendingComment.default", module = "Lean.Fmt.FmtM.Comments")] pub c_l_lean_fmt_instinhabitedpendingcomment_default "Lean.Fmt.instInhabitedPendingComment.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedpendingcomment_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedpendingcomment_default_closed_0 "Lean.Fmt.instInhabitedPendingComment.default._closed_0" = {
        let x_1 = boxed(0);
        let x_2 = c_l_private_init_data_array_basic_0_array_mapfinidxmunsafe_map_at_00_private_lean_fmt_fmtm_comments_0_string_indent_spec_3_redarg_closed_0();
        let x_3 = G_L_LEAN_FMT_INSTINHABITEDCOMMENT_DEFAULT.get().clone();
        let x_4 = ctor(0, [x_3.clone(), x_2.clone(), x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
        x_4
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_init_data_array_basic_0_array_mapfinidxmunsafe_map_at_00_private_lean_fmt_fmtm_comments_0_string_indent_spec_3_redarg_closed_0 "_private.Init.Data.Array.Basic.0.Array.mapFinIdxMUnsafe.map._at_._private.Lean.Fmt.FmtM.Comments.0.String.indent.spec_3._redArg._closed_0" = {
        let x_1 = s("");
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Fmt.FmtM.Comments.0.Lean.Fmt.instInhabitedPendingComment", module = "Lean.Fmt.FmtM.Comments")] pub c_l_private_lean_fmt_fmtm_comments_0_lean_fmt_instinhabitedpendingcomment "_private.Lean.Fmt.FmtM.Comments.0.Lean.Fmt.instInhabitedPendingComment" = {
        let x_1 = c_l_lean_fmt_instinhabitedpendingcomment_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.explicitBinderF", module = "Lean.Fmt.FmtM.CommonFormatters")] pub c_l_lean_fmt_explicitbinderf "Lean.Fmt.explicitBinderF" = {
        let x_1 = c_l_lean_fmt_explicitbinderf_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_explicitbinderf_closed_0 "Lean.Fmt.explicitBinderF._closed_0" = {
        let x_1 = 0u8;
        let x_2 = f_l_lean_parser_term_explicitbinder(x_1);
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.implicitBinderF", module = "Lean.Fmt.FmtM.CommonFormatters")] pub c_l_lean_fmt_implicitbinderf "Lean.Fmt.implicitBinderF" = {
        let x_1 = c_l_lean_fmt_implicitbinderf_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_implicitbinderf_closed_0 "Lean.Fmt.implicitBinderF._closed_0" = {
        let x_1 = 0u8;
        let x_2 = f_l_lean_parser_term_implicitbinder(x_1);
        x_2
    } }
    #[lean_obj::lean_export(
        "Lean.Fmt.instInhabitedBinderKind.default",
        module = "Lean.Fmt.FmtM.CommonFormatters"
    )]
    pub fn c_l_lean_fmt_instinhabitedbinderkind_default() -> u8 {
        0
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedPendingBinderGroup.default", module = "Lean.Fmt.FmtM.CommonFormatters")] pub c_l_lean_fmt_instinhabitedpendingbindergroup_default "Lean.Fmt.instInhabitedPendingBinderGroup.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedpendingbindergroup_default_closed_3();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedpendingbindergroup_default_closed_0 "Lean.Fmt.instInhabitedPendingBinderGroup.default._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedpendingbindergroup_default_closed_1 "Lean.Fmt.instInhabitedPendingBinderGroup.default._closed_1" = {
        let x_1 = boxed(0);
        let x_2 = boxed(16);
        let x_3 = f_lean_mk_array(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedpendingbindergroup_default_closed_2 "Lean.Fmt.instInhabitedPendingBinderGroup.default._closed_2" = {
        let x_1 = c_l_lean_fmt_instinhabitedpendingbindergroup_default_closed_1();
        let x_2 = boxed(0);
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedpendingbindergroup_default_closed_3 "Lean.Fmt.instInhabitedPendingBinderGroup.default._closed_3" = {
        let x_1 = c_l_lean_fmt_instinhabitedpendingbindergroup_default_closed_2();
        let x_2 = c_l_lean_fmt_instinhabitedpendingbindergroup_default_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone(), x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.strictImplicitBinderF", module = "Lean.Fmt.FmtM.CommonFormatters")] pub c_l_lean_fmt_strictimplicitbinderf "Lean.Fmt.strictImplicitBinderF" = {
        let x_1 = c_l_lean_fmt_strictimplicitbinderf_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_strictimplicitbinderf_closed_0 "Lean.Fmt.strictImplicitBinderF._closed_0" = {
        let x_1 = 0u8;
        let x_2 = f_l_lean_parser_term_strictimplicitbinder(x_1);
        x_2
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Fmt.FmtM.CommonFormatters.0.Lean.Fmt.PendingBinderGroup.empty", module = "Lean.Fmt.FmtM.CommonFormatters")] pub c_l_private_lean_fmt_fmtm_commonformatters_0_lean_fmt_pendingbindergroup_empty "_private.Lean.Fmt.FmtM.CommonFormatters.0.Lean.Fmt.PendingBinderGroup.empty" = {
        let x_1 = c_l_private_lean_fmt_fmtm_commonformatters_0_lean_fmt_pendingbindergroup_empty_closed_1();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_fmt_fmtm_commonformatters_0_lean_fmt_pendingbindergroup_empty_closed_0 "_private.Lean.Fmt.FmtM.CommonFormatters.0.Lean.Fmt.PendingBinderGroup.empty._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_private_lean_fmt_fmtm_commonformatters_0_lean_fmt_pendingbindergroup_empty_closed_1 "_private.Lean.Fmt.FmtM.CommonFormatters.0.Lean.Fmt.PendingBinderGroup.empty._closed_1" = {
        let x_1 = c_l_lean_fmt_instinhabitedpendingbindergroup_default_closed_2();
        let x_2 = c_l_private_lean_fmt_fmtm_commonformatters_0_lean_fmt_pendingbindergroup_empty_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone(), x_1.clone(), x_1.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    #[lean_obj::lean_export(
        "_private.Lean.Fmt.FmtM.CommonFormatters.0.Lean.Fmt.instInhabitedBinderKind",
        module = "Lean.Fmt.FmtM.CommonFormatters"
    )]
    pub fn c_l_private_lean_fmt_fmtm_commonformatters_0_lean_fmt_instinhabitedbinderkind() -> u8 {
        0
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Fmt.FmtM.CommonFormatters.0.Lean.Fmt.instInhabitedPendingBinderGroup", module = "Lean.Fmt.FmtM.CommonFormatters")] pub c_l_private_lean_fmt_fmtm_commonformatters_0_lean_fmt_instinhabitedpendingbindergroup "_private.Lean.Fmt.FmtM.CommonFormatters.0.Lean.Fmt.instInhabitedPendingBinderGroup" = {
        let x_1 = c_l_lean_fmt_instinhabitedpendingbindergroup_default();
        x_1
    } }
    #[lean_obj::lean_export("Lean.Fmt.instInhabitedInternalError", module = "Lean.Fmt.FmtM.Error")]
    pub fn c_l_lean_fmt_instinhabitedinternalerror() -> u8 {
        0
    }
    #[lean_obj::lean_export(
        "Lean.Fmt.instInhabitedInternalError.default",
        module = "Lean.Fmt.FmtM.Error"
    )]
    pub fn c_l_lean_fmt_instinhabitedinternalerror_default() -> u8 {
        0
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.Layouts.Types.instInhabitedBlock", module = "Lean.Fmt.FmtM.Layouts")] pub c_l_lean_fmt_layouts_types_instinhabitedblock "Lean.Fmt.Layouts.Types.instInhabitedBlock" = {
        let x_1 = c_l_lean_fmt_layouts_types_instinhabitedblock_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.Layouts.Types.instInhabitedBlock.default", module = "Lean.Fmt.FmtM.Layouts")] pub c_l_lean_fmt_layouts_types_instinhabitedblock_default "Lean.Fmt.Layouts.Types.instInhabitedBlock.default" = {
        let x_1 = c_l_lean_fmt_layouts_types_instinhabitedblock_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_layouts_types_instinhabitedblock_default_closed_0 "Lean.Fmt.Layouts.Types.instInhabitedBlock.default._closed_0" = {
        let x_1 = 1u8;
        let x_2 = G_L_LEAN_FMT_INSTINHABITEDTAGGEDDOC_DEFAULT.get().clone();
        let x_3 = ctor(0, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedRenderingCheckFailure", module = "Lean.Fmt.FmtM.Main")] pub c_l_lean_fmt_instinhabitedrenderingcheckfailure "Lean.Fmt.instInhabitedRenderingCheckFailure" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedRenderingCheckFailure.default", module = "Lean.Fmt.FmtM.Main")] pub c_l_lean_fmt_instinhabitedrenderingcheckfailure_default "Lean.Fmt.instInhabitedRenderingCheckFailure.default" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.instInhabitedSyntaxRanges.default", module = "Lean.Fmt.FmtM.Main")] pub c_l_lean_fmt_instinhabitedsyntaxranges_default "Lean.Fmt.instInhabitedSyntaxRanges.default" = {
        let x_1 = c_l_lean_fmt_instinhabitedsyntaxranges_default_closed_3();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedsyntaxranges_default_closed_0 "Lean.Fmt.instInhabitedSyntaxRanges.default._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedsyntaxranges_default_closed_1 "Lean.Fmt.instInhabitedSyntaxRanges.default._closed_1" = {
        let x_1 = boxed(0);
        let x_2 = boxed(16);
        let x_3 = f_lean_mk_array(x_2.clone(), x_1.clone());
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedsyntaxranges_default_closed_2 "Lean.Fmt.instInhabitedSyntaxRanges.default._closed_2" = {
        let x_1 = c_l_lean_fmt_instinhabitedsyntaxranges_default_closed_1();
        let x_2 = boxed(0);
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_instinhabitedsyntaxranges_default_closed_3 "Lean.Fmt.instInhabitedSyntaxRanges.default._closed_3" = {
        let x_1 = c_l_lean_fmt_instinhabitedsyntaxranges_default_closed_2();
        let x_2 = c_l_lean_fmt_instinhabitedsyntaxranges_default_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone()], 0).finish();
        x_3
    } }
    #[lean_obj::lean_export("Lean.Fmt.instInhabitedUnitMismatch", module = "Lean.Fmt.FmtM.Main")]
    pub fn c_l_lean_fmt_instinhabitedunitmismatch() -> u8 {
        0
    }
    #[lean_obj::lean_export(
        "Lean.Fmt.instInhabitedUnitMismatch.default",
        module = "Lean.Fmt.FmtM.Main"
    )]
    pub fn c_l_lean_fmt_instinhabitedunitmismatch_default() -> u8 {
        0
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Lean.Fmt.FmtM.Main.0.Lean.Fmt.instInhabitedSyntaxRanges", module = "Lean.Fmt.FmtM.Main")] pub c_l_private_lean_fmt_fmtm_main_0_lean_fmt_instinhabitedsyntaxranges "_private.Lean.Fmt.FmtM.Main.0.Lean.Fmt.instInhabitedSyntaxRanges" = {
        let x_1 = c_l_lean_fmt_instinhabitedsyntaxranges_default();
        x_1
    } }
    #[lean_obj::lean_export(
        "Lean.Fmt.TaggedDoc.instInhabitedPseudoAligned",
        module = "Lean.Fmt.FmtM.Primitives"
    )]
    pub fn c_l_lean_fmt_taggeddoc_instinhabitedpseudoaligned() -> u8 {
        0
    }
    #[lean_obj::lean_export(
        "Lean.Fmt.TaggedDoc.instInhabitedPseudoAligned.default",
        module = "Lean.Fmt.FmtM.Primitives"
    )]
    pub fn c_l_lean_fmt_taggeddoc_instinhabitedpseudoaligned_default() -> u8 {
        0
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instInhabitedPseudoDedented", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instinhabitedpseudodedented "Lean.Fmt.TaggedDoc.instInhabitedPseudoDedented" = {
        let x_1 = G_L_LEAN_FMT_INSTINHABITEDTAGGEDDOC_DEFAULT.get().clone();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instInhabitedPseudoDedented.default", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instinhabitedpseudodedented_default "Lean.Fmt.TaggedDoc.instInhabitedPseudoDedented.default" = {
        let x_1 = G_L_LEAN_FMT_INSTINHABITEDTAGGEDDOC_DEFAULT.get().clone();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instInhabitedRawFallback", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instinhabitedrawfallback "Lean.Fmt.TaggedDoc.instInhabitedRawFallback" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instInhabitedRawFallback.default", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instinhabitedrawfallback_default "Lean.Fmt.TaggedDoc.instInhabitedRawFallback.default" = {
        let x_1 = boxed(0);
        x_1
    } }
    #[lean_obj::lean_export(
        "Lean.Fmt.TaggedDoc.instInhabitedSelfDelimited",
        module = "Lean.Fmt.FmtM.Primitives"
    )]
    pub fn c_l_lean_fmt_taggeddoc_instinhabitedselfdelimited() -> u8 {
        0
    }
    #[lean_obj::lean_export(
        "Lean.Fmt.TaggedDoc.instInhabitedSelfDelimited.default",
        module = "Lean.Fmt.FmtM.Primitives"
    )]
    pub fn c_l_lean_fmt_taggeddoc_instinhabitedselfdelimited_default() -> u8 {
        0
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instInhabitedSticky", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instinhabitedsticky "Lean.Fmt.TaggedDoc.instInhabitedSticky" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instinhabitedsticky_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.instInhabitedSticky.default", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_instinhabitedsticky_default "Lean.Fmt.TaggedDoc.instInhabitedSticky.default" = {
        let x_1 = c_l_lean_fmt_taggeddoc_instinhabitedsticky_default_closed_0();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_fmt_taggeddoc_instinhabitedsticky_default_closed_0 "Lean.Fmt.TaggedDoc.instInhabitedSticky.default._closed_0" = {
        let x_1 = 0u8;
        let x_2 = G_L_LEAN_FMT_INSTINHABITEDTAGGEDDOC_DEFAULT.get().clone();
        let x_3 = ctor(0, [x_2.clone()], 1).u8(0, x_1).finish();
        x_3
    } }
    #[lean_obj::lean_export(
        "Lean.Fmt.TaggedDoc.instInhabitedStickynessKind",
        module = "Lean.Fmt.FmtM.Primitives"
    )]
    pub fn c_l_lean_fmt_taggeddoc_instinhabitedstickynesskind() -> u8 {
        0
    }
    #[lean_obj::lean_export(
        "Lean.Fmt.TaggedDoc.instInhabitedStickynessKind.default",
        module = "Lean.Fmt.FmtM.Primitives"
    )]
    pub fn c_l_lean_fmt_taggeddoc_instinhabitedstickynesskind_default() -> u8 {
        0
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.firstSyntaxTagId", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_firstsyntaxtagid "Lean.Fmt.firstSyntaxTagId" = {
        let x_1 = boxed(1);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.multiLineRawTagId", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_multilinerawtagid "Lean.Fmt.multiLineRawTagId" = {
        let x_1 = boxed(0);
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.failure", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_failure "Lean.Fmt.TaggedDoc.failure" = {
        untagged(boxed(0))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.nl", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_nl "Lean.Fmt.TaggedDoc.nl" = {
        untagged(doc_newline(" "))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.break", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_break "Lean.Fmt.TaggedDoc.break" = {
        untagged(doc_newline(""))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.hardNl", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_hardnl "Lean.Fmt.TaggedDoc.hardNl" = {
        untagged(doc_unflattenable_nl())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.empty", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_empty "Lean.Fmt.TaggedDoc.empty" = {
        untagged(doc_text(""))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.space", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_space "Lean.Fmt.TaggedDoc.space" = {
        untagged(doc_text(" "))
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Fmt.TaggedDoc.softSpace", module = "Lean.Fmt.FmtM.Primitives")] pub c_l_lean_fmt_taggeddoc_softspace "Lean.Fmt.TaggedDoc.softSpace" = {
        untagged(doc_either_space_hard_nl())
    } }
}
