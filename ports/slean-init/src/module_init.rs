//! The initializers of this crate's swapped modules (spec 016): per module, its imports, the
//! imports each phase initializes when they differ from every import at run time, the globals its
//! init entries set, its init steps in its compiled initializer's order and its `@[extern]`
//! declarations' boxed forms. Hand-maintained; `cargo xtask abi-verify` checks it against the IR
//! (`cargo xtask abi-gen --module-init --crate <crate>` rewrites it from the IR).

lean_obj::lean_module_init! {
    "Init" {
        imports [
            "Init.Prelude",
            "Init.Notation",
            "Init.Tactics",
            "Init.TacticsExtra",
            "Init.RCases",
            "Init.Control.StateRef",
            "Init.Control.Lawful.Basic",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.Nat.ExtendedGcd",
            "Init.Data.Nat.Bitwise",
            "Init.Data.Nat.Power2.Basic",
            "Init.Data.Nat.Power2.Lemmas",
            "Init.Data.Nat.Internal.SOM",
            "Init.Data.Nat.Compare",
            "Init.Data.Nat.Fold",
            "Init.Data.String.Basic",
            "Init.Data.String.Length",
            "Init.Data.Order.PackageFactories",
            "Init.Data.Int.DivMod",
            "Init.Data.Char.Ordinal",
            "Init.Data.Char.Package",
            "Init.Data.String.Extra",
            "Init.Data.String.Modify",
            "Init.Data.String.TakeDrop",
            "Init.Data.String.Lemmas.SliceOrder",
            "Init.Data.Range.Basic",
            "Init.Data.Array.Subarray",
            "Init.Data.String.Hashable",
            "Init.Data.List.Sort.Basic",
            "Init.Data.List.Sort.Impl",
            "Init.Data.Int.Package",
            "Init.Data.Array.QSort.Basic",
            "Init.Data.Array.InsertionSort",
            "Init.Data.Array.BasicAux",
            "Init.Data.Array.Range",
            "Init.Data.Array.Sort.Basic",
            "Init.Data.ByteArray.Extra",
            "Init.Data.FloatArray.Basic",
            "Init.Data.UInt.Log2",
            "Init.Data.UInt.IntToBitVec",
            "Init.Data.Float.Float32",
            "Init.Data.SInt.IntToBitVec",
            "Init.Data.SInt.Package",
            "Init.Data.Float",
            "Init.Data.Random",
            "Init.Data.ToString.Name",
            "Init.Data.OfScientific",
            "Init.Data.Format.Instances",
            "Init.Data.Format.Syntax",
            "Init.Data.Vector.OfFn",
            "Init.Data.Vector.Range",
            "Init.Data.Range.Polymorphic.Fin",
            "Init.Data.Range.Polymorphic.Char",
            "Init.Data.Range.Polymorphic.UInt",
            "Init.Data.Range.Polymorphic.SInt",
            "Init.Data.Rat",
            "Init.Data.Dyadic.Basic",
            "Init.System.Uri",
            "Init.System.Promise",
            "Init.System.CancelToken",
            "Init.Dynamic",
            "Init.ShareCommon",
            "Init.Simproc",
            "Init.CbvSimproc",
            "Init.Sym.Simp.SimprocDSL",
            "Init.Sym.DSimp.DSimprocDSL",
            "Init.Internal.Order.Basic",
            "Init.Try",
            "Init.Task",
            "Init.Data.Nat.BigRuntime",
        ];
        runtime [
            "Init.Prelude",
            "Init.Notation",
            "Init.Tactics",
            "Init.TacticsExtra",
            "Init.RCases",
            "Init.Control.StateRef",
            "Init.Control.Lawful.Basic",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.Nat.ExtendedGcd",
            "Init.Data.Nat.Bitwise",
            "Init.Data.Nat.Power2.Basic",
            "Init.Data.Nat.Power2.Lemmas",
            "Init.Data.Nat.Internal.SOM",
            "Init.Data.Nat.Compare",
            "Init.Data.Nat.Fold",
            "Init.Data.String.Basic",
            "Init.Data.String.Length",
            "Init.Data.Order.PackageFactories",
            "Init.Data.Int.DivMod",
            "Init.Data.Char.Ordinal",
            "Init.Data.Char.Package",
            "Init.Data.String.Extra",
            "Init.Data.String.Modify",
            "Init.Data.String.TakeDrop",
            "Init.Data.String.Lemmas.SliceOrder",
            "Init.Data.Range.Basic",
            "Init.Data.Array.Subarray",
            "Init.Data.String.Hashable",
            "Init.Data.List.Sort.Basic",
            "Init.Data.List.Sort.Impl",
            "Init.Data.Int.Package",
            "Init.Data.Array.QSort.Basic",
            "Init.Data.Array.InsertionSort",
            "Init.Data.Array.BasicAux",
            "Init.Data.Array.Range",
            "Init.Data.Array.Sort.Basic",
            "Init.Data.ByteArray.Extra",
            "Init.Data.FloatArray.Basic",
            "Init.Data.UInt.Log2",
            "Init.Data.UInt.IntToBitVec",
            "Init.Data.Float.Float32",
            "Init.Data.SInt.IntToBitVec",
            "Init.Data.SInt.Package",
            "Init.Data.Float",
            "Init.Data.Random",
            "Init.Data.ToString.Name",
            "Init.Data.OfScientific",
            "Init.Data.Format.Instances",
            "Init.Data.Format.Syntax",
            "Init.Data.Vector.OfFn",
            "Init.Data.Vector.Range",
            "Init.Data.Range.Polymorphic.Fin",
            "Init.Data.Range.Polymorphic.Char",
            "Init.Data.Range.Polymorphic.UInt",
            "Init.Data.Range.Polymorphic.SInt",
            "Init.Data.Rat",
            "Init.Data.Dyadic.Basic",
            "Init.System.Uri",
            "Init.System.Promise",
            "Init.System.CancelToken",
            "Init.Dynamic",
            "Init.ShareCommon",
            "Init.Simproc",
            "Init.CbvSimproc",
            "Init.Sym.Simp.SimprocDSL",
            "Init.Sym.DSimp.DSimprocDSL",
            "Init.Syntax",
            "Init.Internal.Order.Basic",
            "Init.Try",
            "Init.Task",
            "Init.Data.Nat.BigRuntime",
        ];
        meta ["Init.Try"];
    }
    "Init.Coe" {
        imports ["Init.Prelude"];
        meta ["Init.Prelude"];
        steps [exported l_boolToProp, exported l_boolToSort];
    }
    "Init.Control.Basic" {
        imports ["Init.Core"];
    }
    "Init.Control.Except" {
        imports ["Init.Control.Basic", "Init.Control.Id"];
    }
    "Init.Control.Id" {
        imports ["Init.Core"];
    }
    "Init.Control.Option" {
        imports ["Init.Data.Option.Basic"];
    }
    "Init.Control.Reader" {
        imports ["Init.Control.Except"];
    }
    "Init.Control.State" {
        imports ["Init.Control.Except"];
    }
    "Init.Control.StateRef" {
        imports ["Init.System.ST", "Init.Control.Reader"];
    }
    "Init.Conv" {
        imports ["Init.Tactics", "Init.Meta"];
        runtime ["Init.Tactics"];
        meta ["Init.Meta"];
        meta_steps [
            exported l_Lean_Parser_Category_conv,
            exported l_Lean_Parser_Tactic_Conv_ext,
            exported l_Lean_Parser_Tactic_Conv_rewrite,
            exported l_Lean_Parser_Tactic_Conv_simp,
            exported l_Lean_Parser_Tactic_Conv_simpTrace,
            exported l_Lean_Parser_Tactic_Conv_dsimp,
            exported l_Lean_Parser_Tactic_Conv_dsimpTrace,
            exported l_Lean_Parser_Tactic_Conv_case,
            exported l_Lean_Parser_Tactic_Conv_case_x27,
            exported l_Lean_Parser_Tactic_Conv_convNext_____x3d_x3e__,
            exported l_Lean_Parser_Tactic_Conv_convRw____,
            exported l_Lean_Parser_Tactic_Conv_convErw____,
            exported l_Lean_Parser_Tactic_Conv_convIntro______,
            exported l_Lean_Parser_Tactic_Conv_enterArg,
            exported l_Lean_Parser_Tactic_Conv_enter,
            exported l_Lean_Parser_Tactic_Conv_extractLets,
            exported l_Lean_Parser_Tactic_Conv_liftLets,
        ];
    }
    "Init.Core" {
        imports ["Init.Notation", "Init.Tactics"];
        steps [
            exported l_Task_Priority_default,
            exported l_Task_Priority_max,
            exported l_Task_Priority_dedicated,
            exported l_instDecidableTrue,
            exported l_instDecidableFalse,
            exported l_instInhabitedProp,
            exported l_instInhabitedNonScalar_default,
            exported l_instInhabitedNonScalar,
            exported l_instInhabitedPNonScalar_default,
            exported l_instInhabitedPNonScalar,
            exported l_instInhabitedTrue,
            exported l_instInhabitedPUnit,
        ];
        extern_boxed [
            l_Task_bind___boxed = lean_task_bind(void, void, O, O, O, u8) -> O;
            l_Task_get___boxed = lean_task_get_own(void, O) -> O;
            l_Task_map___boxed = lean_task_map(void, void, O, O, O, u8) -> O;
            l_Task_pure___boxed = lean_task_pure(void, O) -> O;
            l_Task_spawn___boxed = lean_task_spawn(void, O, O) -> O;
            l_Thunk_get___boxed = lean_thunk_get_own(void, O borrowed) -> O;
            l_Thunk_mk___boxed = lean_mk_thunk(void, O) -> O;
            l_Thunk_pure___boxed = lean_thunk_pure(void, O) -> O;
            l_strictAnd___boxed = lean_strict_and(u8, u8) -> u8;
            l_strictOr___boxed = lean_strict_or(u8, u8) -> u8;
        ];
    }
    "Init.Data.AC" {
        imports ["Init.GetElem", "Init.NotationExtra"];
    }
    "Init.Data.Array.Basic" {
        imports [
            "Init.Control.Except",
            "Init.Control.Option",
            "Init.GetElem",
            "Init.Data.List.ToArrayImpl",
            "Init.Data.Array.Set",
        ];
        meta ["Init.MetaTypes"];
        meta_steps [
            exported l_Array_swap___auto__1,
            exported l_Array_swap___auto__3,
            exported l_Array_back___auto__1,
            exported l_Array_swapAt___auto__1,
            exported l_Array_eraseIdx___auto__1,
            exported l_Array_insertIdx___auto__1,
        ];
        extern_boxed [
            l_Array_markLinear___boxed = lean_array_mark_linear(void, O) -> O;
            l_Array_pop___boxed = lean_array_pop(void, O) -> O;
            l_Array_propagateMark___boxed = lean_array_propagate_mark(void, void, O borrowed, O) -> O;
            l_Array_replicate___boxed = lean_mk_array(void, O, O) -> O;
        ];
    }
    "Init.Data.Array.BasicAux" {
        imports ["Init.Data.Array.Basic", "Init.Data.Nat.Internal.Linear"];
    }
    "Init.Data.Array.QSort.Basic" {
        imports ["Init.Data.Vector.Basic", "Init.Data.Ord.Basic"];
        meta_steps [
            exported l_Array_qpartition___auto__1,
            exported l_Array_qpartition___auto__3,
            exported l_Array_qpartition___auto__5,
            exported l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__2,
            exported l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__4,
            exported l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition___auto__6,
            exported l_Array_qsort___auto__1,
            exported l___private_Init_Data_Array_QSort_Basic_0__Array_qsort___auto__2,
            exported l___private_Init_Data_Array_QSort_Basic_0__Array_qsort___auto__4,
            exported l___private_Init_Data_Array_QSort_Basic_0__Array_qsort___auto__6,
        ];
    }
    "Init.Data.Array.Subarray" {
        imports [
            "Init.Data.Array.Basic",
            "Init.Data.Slice.Basic",
            "Init.NotationExtra",
            "Init.RCases",
            "Init.Control.Lawful.Basic",
            "Init.Control.StateRef",
            "Init.WFExtrinsicFix",
        ];
    }
    "Init.Data.Array.Subarray.Split" {
        imports ["Init.Data.Array.Subarray", "Init.Omega"];
    }
    "Init.Data.BitVec.Basic" {
        imports [
            "Init.Data.Int.Bitwise.Basic",
            "Init.Data.Bool",
            "Init.Data.Int.DivMod.Basic",
            "Init.Data.Nat.Log2",
            "Init.Data.Nat.Bitwise.Lemmas",
        ];
        steps [exported l_BitVec_nil, exported l_BitVec_toHex___boxed__const__1];
    }
    "Init.Data.BitVec.BasicAux" {
        imports ["Init.Grind.Tactics", "Init.Data.Nat.Basic"];
    }
    "Init.Data.BitVec.Bootstrap" {
        imports ["Init.Data.BitVec.Basic", "Init.Data.Nat.Div.Lemmas"];
    }
    "Init.Data.Bool" {
        imports ["Init.NotationExtra"];
        steps [exported l_Bool_instLE, exported l_Bool_instLT];
    }
    "Init.Data.ByteArray.Basic" {
        imports [
            "Init.Data.UInt.BasicAux",
            "Init.Data.Array.Basic",
            "Init.Data.Nat.Log2",
            "Init.TacticsExtra",
            "Init.Data.Nat.Internal.Linear",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.BinderPredicates",
            "Init.Grind.Annotated",
            "Init.Grind.Util",
            "Init.Data.Array.Lemmas",
        ];
        steps [
            exported l_ByteArray_instInhabited,
            exported l_ByteArray_instEmptyCollection,
            exported l_ByteArray_instInhabitedIterator_default,
            exported l_ByteArray_instInhabitedIterator,
        ];
        meta_steps [
            exported l_ByteArray_uget___auto__1,
            exported l_ByteArray_get___auto__1,
            exported l_ByteArray_set___auto__1,
            exported l_ByteArray_uset___auto__1,
        ];
        extern_boxed [
            l_ByteArray_beq___boxed = lean_sarray_dec_eq(O borrowed, O borrowed) -> u8;
            l_ByteArray_copySlice___boxed = lean_byte_array_copy_slice(O borrowed, O borrowed, O, O borrowed, O borrowed, u8) -> O;
            l_ByteArray_decEq___boxed = lean_sarray_dec_eq(O borrowed, O borrowed) -> u8;
            l_ByteArray_get___boxed = lean_byte_array_fget(O borrowed, O borrowed, void) -> u8;
            l_ByteArray_get_x21___boxed = lean_byte_array_get(O borrowed, O borrowed) -> u8;
            l_ByteArray_hash___boxed = lean_byte_array_hash(O borrowed) -> u64;
            l_ByteArray_markLinear___boxed = lean_sarray_mark_linear(O) -> O;
            l_ByteArray_propagateMark___boxed = lean_sarray_propagate_mark(O borrowed, O) -> O;
            l_ByteArray_set___boxed = lean_byte_array_fset(O, O borrowed, u8, void) -> O;
            l_ByteArray_set_x21___boxed = lean_byte_array_set(O, O borrowed, u8) -> O;
            l_ByteArray_uget___boxed = lean_byte_array_uget(O borrowed, usize, void) -> u8;
            l_ByteArray_uset___boxed = lean_byte_array_uset(O, usize, u8, void) -> O;
            l_ByteArray_usize___boxed = lean_sarray_size(O borrowed) -> usize;
        ];
    }
    "Init.Data.ByteArray.Extra" {
        imports ["Init.Data.ByteArray.Basic", "Init.Data.String.Defs", "Init.Data.UInt.Basic"];
        meta_steps [
            exported l_ByteArray_ugetUInt32LE___auto__1,
            exported l_ByteArray_usetUInt32LE___auto__1,
            exported l_ByteArray_ugetUInt16LE___auto__1,
            exported l_ByteArray_usetUInt16LE___auto__1,
            exported l_ByteArray_ugetUInt64LE___auto__1,
            exported l_ByteArray_usetUInt64LE___auto__1,
        ];
        extern_boxed [
            l_ByteArray_replicate___boxed = lean_byte_array_replicate(O borrowed, u8) -> O;
            l_ByteArray_shrink___boxed = lean_byte_array_shrink(O, O borrowed) -> O;
            l_ByteArray_ugetUInt16LE___boxed = lean_byte_array_uget_uint16_le(O borrowed, usize, void) -> u16;
            l_ByteArray_ugetUInt32LE___boxed = lean_byte_array_uget_uint32_le(O borrowed, usize, void) -> u32;
            l_ByteArray_ugetUInt64LE___boxed = lean_byte_array_uget_uint64_le(O borrowed, usize, void) -> u64;
            l_ByteArray_usetUInt16LE___boxed = lean_byte_array_uset_uint16_le(O, usize, u16, void) -> O;
            l_ByteArray_usetUInt32LE___boxed = lean_byte_array_uset_uint32_le(O, usize, u32, void) -> O;
            l_ByteArray_usetUInt64LE___boxed = lean_byte_array_uset_uint64_le(O, usize, u64, void) -> O;
        ];
    }
    "Init.Data.ByteArray.Lex" {
        imports [
            "Init.Data.Order.PackageFactories",
            "Init.Data.ByteArray.Basic",
            "Init.Data.Array.Lex.Basic",
            "Init.Data.Nat.Compare",
            "Init.Data.Ord.UInt",
            "Init.Data.UInt.Package",
        ];
        steps [
            exported l_ByteArray_instLT,
            exported l_ByteArray_instLE,
            exported l_ByteArray_instLinearOrderPackage,
        ];
        extern_boxed [
            l_ByteArray_compare___boxed = lean_byte_array_compare(O borrowed, O borrowed) -> u8;
            l_ByteArray_decidableLT___boxed = lean_byte_array_dec_lt(O borrowed, O borrowed) -> u8;
        ];
    }
    "Init.Data.Char.Basic" {
        imports ["Init.Data.UInt.BasicAux"];
        steps [exported l_Char_instLT, exported l_Char_instLE, exported l_Char_instInhabited];
    }
    "Init.Data.Char.Ordinal" {
        imports [
            "Init.Data.Fin.Basic",
            "Init.RCases",
            "Init.NotationExtra",
            "Init.Data.Nat.PowMod",
            "Init.Data.UInt.Lemmas",
            "Init.Grind",
        ];
        steps [
            exported l_Char_numSurrogates,
            exported l_Char_numCodePoints,
            exported l_Char_succ_x3f___closed__0___boxed__const__1,
        ];
    }
    "Init.Data.Dyadic.Basic" {
        imports [
            "Init.Data.Int.Bitwise.Basic",
            "Init.Data.Int.DivMod.Basic",
            "Init.TacticsExtra",
            "Init.NotationExtra",
            "Init.Data.Bool",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.Int.Pow",
            "Init.Data.Nat.Bitwise.Lemmas",
            "Init.Data.Rat.Basic",
        ];
        steps [exported l_Dyadic_instLT, exported l_Dyadic_instLE];
    }
    "Init.Data.Fin.Basic" {
        imports ["Init.Data.Nat.Bitwise.Basic"];
    }
    "Init.Data.Fin.Bitwise" {
        imports ["Init.Data.Fin.Basic", "Init.Data.Nat.Bitwise.Lemmas"];
    }
    "Init.Data.Float" {
        imports ["Init.Data.Float.Float", "Init.Data.Float.Float32", "Init.Data.Float.Model"];
    }
    "Init.Data.Float.Float" {
        imports ["Init.Data.ToString.Basic", "Init.Data.Float.Model.Float"];
        steps [
            exported l_Float_nan,
            exported l_Float_inf,
            exported l_instLTFloat,
            exported l_instLEFloat,
            exported l_instInhabitedFloat,
            exported l_instReprAtomFloat,
        ];
        extern_boxed [
            l_Float_acos___boxed = acos(f64) -> f64;
            l_Float_acosh___boxed = acosh(f64) -> f64;
            l_Float_add___boxed = lean_float_add(f64, f64) -> f64;
            l_Float_asin___boxed = asin(f64) -> f64;
            l_Float_asinh___boxed = asinh(f64) -> f64;
            l_Float_atan2___boxed = atan2(f64, f64) -> f64;
            l_Float_atan___boxed = atan(f64) -> f64;
            l_Float_atanh___boxed = atanh(f64) -> f64;
            l_Float_beq___boxed = lean_float_beq(f64, f64) -> u8;
            l_Float_cbrt___boxed = cbrt(f64) -> f64;
            l_Float_ceil___boxed = ceil(f64) -> f64;
            l_Float_cos___boxed = cos(f64) -> f64;
            l_Float_cosh___boxed = cosh(f64) -> f64;
            l_Float_decLe___boxed = lean_float_decLe(f64, f64) -> u8;
            l_Float_decLt___boxed = lean_float_decLt(f64, f64) -> u8;
            l_Float_div___boxed = lean_float_div(f64, f64) -> f64;
            l_Float_exp2___boxed = exp2(f64) -> f64;
            l_Float_exp___boxed = exp(f64) -> f64;
            l_Float_floor___boxed = floor(f64) -> f64;
            l_Float_fma___boxed = fma(f64, f64, f64) -> f64;
            l_Float_frExp___boxed = lean_float_frexp(f64) -> O;
            l_Float_isFinite___boxed = lean_float_isfinite(f64) -> u8;
            l_Float_isInf___boxed = lean_float_isinf(f64) -> u8;
            l_Float_isNaN___boxed = lean_float_isnan(f64) -> u8;
            l_Float_le___boxed = lean_float_decLe(f64, f64) -> u8;
            l_Float_log10___boxed = log10(f64) -> f64;
            l_Float_log1p___boxed = log1p(f64) -> f64;
            l_Float_log2___boxed = log2(f64) -> f64;
            l_Float_log___boxed = log(f64) -> f64;
            l_Float_lt___boxed = lean_float_decLt(f64, f64) -> u8;
            l_Float_maximumNumber___boxed = lean_float_maximum_number(f64, f64) -> f64;
            l_Float_maximum___boxed = lean_float_maximum(f64, f64) -> f64;
            l_Float_minimumNumber___boxed = lean_float_minimum_number(f64, f64) -> f64;
            l_Float_minimum___boxed = lean_float_minimum(f64, f64) -> f64;
            l_Float_mul___boxed = lean_float_mul(f64, f64) -> f64;
            l_Float_neg___boxed = lean_float_negate(f64) -> f64;
            l_Float_ofBits___boxed = lean_float_of_bits(u64) -> f64;
            l_Float_ofModel___boxed = lean_float_of_bits(u64) -> f64;
            l_Float_pow___boxed = pow(f64, f64) -> f64;
            l_Float_round___boxed = round(f64) -> f64;
            l_Float_scaleB___boxed = lean_float_scaleb(f64, O borrowed) -> f64;
            l_Float_sin___boxed = sin(f64) -> f64;
            l_Float_sinh___boxed = sinh(f64) -> f64;
            l_Float_sqrt___boxed = sqrt(f64) -> f64;
            l_Float_sub___boxed = lean_float_sub(f64, f64) -> f64;
            l_Float_tan___boxed = tan(f64) -> f64;
            l_Float_tanh___boxed = tanh(f64) -> f64;
            l_Float_toBits___boxed = lean_float_to_bits(f64) -> u64;
            l_Float_toModel___boxed = lean_float_to_bits(f64) -> u64;
            l_Float_toString___boxed = lean_float_to_string(f64) -> O;
            l_Float_toUInt16___boxed = lean_float_to_uint16(f64) -> u16;
            l_Float_toUInt32___boxed = lean_float_to_uint32(f64) -> u32;
            l_Float_toUInt64___boxed = lean_float_to_uint64(f64) -> u64;
            l_Float_toUInt8___boxed = lean_float_to_uint8(f64) -> u8;
            l_Float_toUSize___boxed = lean_float_to_usize(f64) -> usize;
            l_UInt16_toFloat___boxed = lean_uint16_to_float(u16) -> f64;
            l_UInt32_toFloat___boxed = lean_uint32_to_float(u32) -> f64;
            l_UInt64_toFloat___boxed = lean_uint64_to_float(u64) -> f64;
            l_UInt8_toFloat___boxed = lean_uint8_to_float(u8) -> f64;
            l_USize_toFloat___boxed = lean_usize_to_float(usize) -> f64;
        ];
    }
    "Init.Data.Float.Float32" {
        imports ["Init.Data.Float.Float", "Init.Data.Float.Model.Float32"];
        steps [
            exported l_Float32_nan,
            exported l_Float32_inf,
            exported l_instLTFloat32,
            exported l_instLEFloat32,
            exported l_instInhabitedFloat32,
            exported l_instReprAtomFloat32,
        ];
        extern_boxed [
            l_Float32_acos___boxed = acosf(f32) -> f32;
            l_Float32_acosh___boxed = acoshf(f32) -> f32;
            l_Float32_add___boxed = lean_float32_add(f32, f32) -> f32;
            l_Float32_asin___boxed = asinf(f32) -> f32;
            l_Float32_asinh___boxed = asinhf(f32) -> f32;
            l_Float32_atan2___boxed = atan2f(f32, f32) -> f32;
            l_Float32_atan___boxed = atanf(f32) -> f32;
            l_Float32_atanh___boxed = atanhf(f32) -> f32;
            l_Float32_beq___boxed = lean_float32_beq(f32, f32) -> u8;
            l_Float32_cbrt___boxed = cbrtf(f32) -> f32;
            l_Float32_ceil___boxed = ceilf(f32) -> f32;
            l_Float32_cos___boxed = cosf(f32) -> f32;
            l_Float32_cosh___boxed = coshf(f32) -> f32;
            l_Float32_decLe___boxed = lean_float32_decLe(f32, f32) -> u8;
            l_Float32_decLt___boxed = lean_float32_decLt(f32, f32) -> u8;
            l_Float32_div___boxed = lean_float32_div(f32, f32) -> f32;
            l_Float32_exp2___boxed = exp2f(f32) -> f32;
            l_Float32_exp___boxed = expf(f32) -> f32;
            l_Float32_floor___boxed = floorf(f32) -> f32;
            l_Float32_fma___boxed = fmaf(f32, f32, f32) -> f32;
            l_Float32_frExp___boxed = lean_float32_frexp(f32) -> O;
            l_Float32_isFinite___boxed = lean_float32_isfinite(f32) -> u8;
            l_Float32_isInf___boxed = lean_float32_isinf(f32) -> u8;
            l_Float32_isNaN___boxed = lean_float32_isnan(f32) -> u8;
            l_Float32_le___boxed = lean_float32_decLe(f32, f32) -> u8;
            l_Float32_log10___boxed = log10f(f32) -> f32;
            l_Float32_log1p___boxed = log1pf(f32) -> f32;
            l_Float32_log2___boxed = log2f(f32) -> f32;
            l_Float32_log___boxed = logf(f32) -> f32;
            l_Float32_lt___boxed = lean_float32_decLt(f32, f32) -> u8;
            l_Float32_maximumNumber___boxed = lean_float32_maximum_number(f32, f32) -> f32;
            l_Float32_maximum___boxed = lean_float32_maximum(f32, f32) -> f32;
            l_Float32_minimumNumber___boxed = lean_float32_minimum_number(f32, f32) -> f32;
            l_Float32_minimum___boxed = lean_float32_minimum(f32, f32) -> f32;
            l_Float32_mul___boxed = lean_float32_mul(f32, f32) -> f32;
            l_Float32_neg___boxed = lean_float32_negate(f32) -> f32;
            l_Float32_ofBits___boxed = lean_float32_of_bits(u32) -> f32;
            l_Float32_ofModel___boxed = lean_float32_of_bits(u32) -> f32;
            l_Float32_pow___boxed = powf(f32, f32) -> f32;
            l_Float32_round___boxed = roundf(f32) -> f32;
            l_Float32_scaleB___boxed = lean_float32_scaleb(f32, O borrowed) -> f32;
            l_Float32_sin___boxed = sinf(f32) -> f32;
            l_Float32_sinh___boxed = sinhf(f32) -> f32;
            l_Float32_sqrt___boxed = sqrtf(f32) -> f32;
            l_Float32_sub___boxed = lean_float32_sub(f32, f32) -> f32;
            l_Float32_tan___boxed = tanf(f32) -> f32;
            l_Float32_tanh___boxed = tanhf(f32) -> f32;
            l_Float32_toBits___boxed = lean_float32_to_bits(f32) -> u32;
            l_Float32_toFloat___boxed = lean_float32_to_float(f32) -> f64;
            l_Float32_toModel___boxed = lean_float32_to_bits(f32) -> u32;
            l_Float32_toString___boxed = lean_float32_to_string(f32) -> O;
            l_Float32_toUInt16___boxed = lean_float32_to_uint16(f32) -> u16;
            l_Float32_toUInt32___boxed = lean_float32_to_uint32(f32) -> u32;
            l_Float32_toUInt64___boxed = lean_float32_to_uint64(f32) -> u64;
            l_Float32_toUInt8___boxed = lean_float32_to_uint8(f32) -> u8;
            l_Float32_toUSize___boxed = lean_float32_to_usize(f32) -> usize;
            l_Float_toFloat32___boxed = lean_float_to_float32(f64) -> f32;
            l_UInt16_toFloat32___boxed = lean_uint16_to_float32(u16) -> f32;
            l_UInt32_toFloat32___boxed = lean_uint32_to_float32(u32) -> f32;
            l_UInt64_toFloat32___boxed = lean_uint64_to_float32(u64) -> f32;
            l_UInt8_toFloat32___boxed = lean_uint8_to_float32(u8) -> f32;
            l_USize_toFloat32___boxed = lean_usize_to_float32(usize) -> f32;
        ];
    }
    "Init.Data.Float.Model" {
        imports [
            "Init.Data.Float.Model.Format.Basic",
            "Init.Data.Float.Model.Format.Valid",
            "Init.Data.Float.Model.Unpacked.Round",
            "Init.Data.Float.Model.Unpacked.Pack.Lemmas",
            "Init.Data.Float.Model.Unpacked.Operations",
            "Init.Data.Float.Model.Float",
            "Init.Data.Float.Model.Float32",
        ];
    }
    "Init.Data.Float.Model.Float" {
        imports [
            "Init.Data.Float.Model.Format.Valid",
            "Init.Data.Float.Model.Unpacked.Pack.Lemmas",
            "Init.Data.Float.Model.Unpacked.Operations",
        ];
        steps [
            exported l_Float_Model_nan,
            exported l_Float_Model_inf,
            exported l_Float_Model_instLE,
            exported l_Float_Model_instLT,
            exported l_Float_Model_instInhabited,
        ];
    }
    "Init.Data.Float.Model.Float32" {
        imports [
            "Init.Data.Float.Model.Format.Valid",
            "Init.Data.Float.Model.Unpacked.Pack.Lemmas",
            "Init.Data.Float.Model.Unpacked.Operations",
        ];
        steps [
            exported l_Float32_Model_nan,
            exported l_Float32_Model_inf,
            exported l_Float32_Model_instLE,
            exported l_Float32_Model_instLT,
            exported l_Float32_Model_instInhabited,
        ];
    }
    "Init.Data.Float.Model.Format.Basic" {
        imports ["Init.Data.Nat.Log2"];
        meta_steps [
            exported l_Float_Model_Format_hm___autoParam,
            exported l_Float_Model_Format_he___autoParam,
        ];
    }
    "Init.Data.Float.Model.Format.Valid" {
        imports ["Init.Data.Float.Model.Unpacked.Pack.Basic"];
    }
    "Init.Data.Float.Model.Unpacked.Operations" {
        imports [
            "Init.Data.Float.Model.Unpacked.Round",
            "Init.Data.Float.Model.Unpacked.Operations.OfNat",
        ];
    }
    "Init.Data.Float.Model.Unpacked.Operations.OfNat" {
        imports ["Init.Data.Float.Model.Unpacked.Round", "Init.Data.SInt.Basic"];
    }
    "Init.Data.Float.Model.Unpacked.Pack.Basic" {
        imports [
            "Init.Data.Float.Model.Unpacked.Sign",
            "Init.Data.Int.Repr",
            "Init.Data.Float.Model.Format.Basic",
            "Init.Data.Nat.Bitwise",
            "Init.Data.BitVec.Bootstrap",
            "Init.Grind.Norm",
        ];
    }
    "Init.Data.Float.Model.Unpacked.Pack.Lemmas" {
        imports [
            "Init.Data.Float.Model.Unpacked.Pack.Basic",
            "Init.Data.Float.Model.Format.Valid",
        ];
    }
    "Init.Data.Float.Model.Unpacked.Round" {
        imports [
            "Init.Data.Float.Model.Unpacked.Sign",
            "Init.Data.Int.Repr",
            "Init.Data.Float.Model.Format.Basic",
        ];
    }
    "Init.Data.Float.Model.Unpacked.Sign" {
        imports ["Init.Data.Int.Basic", "Init.Data.BitVec.Basic", "Init.Data.Ord.Basic"];
    }
    "Init.Data.FloatArray.Basic" {
        imports ["Init.Data.Float.Float"];
        steps [
            exported l_FloatArray_empty,
            exported l_FloatArray_instInhabited,
            exported l_FloatArray_instEmptyCollection,
        ];
        meta_steps [
            exported l_FloatArray_get___auto__1,
            exported l_FloatArray_uset___auto__1,
            exported l_FloatArray_set___auto__1,
        ];
        extern_boxed [
            l_FloatArray_data___boxed = lean_float_array_data(O) -> O;
            l_FloatArray_emptyWithCapacity___boxed = lean_mk_empty_float_array(O borrowed) -> O;
            l_FloatArray_get___boxed = lean_float_array_fget(O borrowed, O borrowed, void) -> f64;
            l_FloatArray_get_x21___boxed = lean_float_array_get(O borrowed, O borrowed) -> f64;
            l_FloatArray_markLinear___boxed = lean_sarray_mark_linear(O) -> O;
            l_FloatArray_mk___boxed = lean_float_array_mk(O) -> O;
            l_FloatArray_propagateMark___boxed = lean_sarray_propagate_mark(O borrowed, O) -> O;
            l_FloatArray_push___boxed = lean_float_array_push(O, f64) -> O;
            l_FloatArray_set___boxed = lean_float_array_fset(O, O borrowed, f64, void) -> O;
            l_FloatArray_set_x21___boxed = lean_float_array_set(O, O borrowed, f64) -> O;
            l_FloatArray_size___boxed = lean_float_array_size(O borrowed) -> O;
            l_FloatArray_uget___boxed = lean_float_array_uget(O borrowed, usize, void) -> f64;
            l_FloatArray_uset___boxed = lean_float_array_uset(O, usize, f64, void) -> O;
            l_FloatArray_usize___boxed = lean_sarray_size(O borrowed) -> usize;
        ];
    }
    "Init.Data.Format.Basic" {
        imports ["Init.Data.Int.Basic", "Init.Data.String.Bootstrap", "Init.Control.State"];
        steps [
            exported l_Std_Format_instInhabitedFlattenBehavior_default,
            exported l_Std_Format_instInhabitedFlattenBehavior,
            exported l_Std_instInhabitedFormat_default,
            exported l_Std_instInhabitedFormat,
            exported l_Std_Format_defIndent,
            exported l_Std_Format_defUnicode,
            exported l_Std_Format_defWidth,
        ];
    }
    "Init.Data.Format.Instances" {
        imports ["Init.Data.String.Search"];
    }
    "Init.Data.Format.Syntax" {
        imports ["Init.Data.ToString.Name", "Init.Data.Format.Instances"];
    }
    "Init.Data.Hashable" {
        imports ["Init.Data.Array.Basic", "Init.Data.UInt.Basic"];
    }
    "Init.Data.Int.Basic" {
        imports ["Init.Coe", "Init.Data.Nat.Basic"];
        steps [
            exported l_Int_instInhabited,
            exported l_Int_instLEInt,
            exported l_Int_instLTInt,
            exported l_Int_instDvd,
        ];
        extern_boxed [
            l_Int_add___boxed = lean_int_add(O borrowed, O borrowed) -> O;
            l_Int_decEq___boxed = lean_int_dec_eq(O borrowed, O borrowed) -> u8;
            l_Int_decLe___boxed = lean_int_dec_le(O borrowed, O borrowed) -> u8;
            l_Int_decLt___boxed = lean_int_dec_lt(O borrowed, O borrowed) -> u8;
            l_Int_decNonneg___boxed = lean_int_dec_nonneg(O borrowed) -> u8;
            l_Int_mul___boxed = lean_int_mul(O borrowed, O borrowed) -> O;
            l_Int_natAbs___boxed = lean_nat_abs(O borrowed) -> O;
            l_Int_negSucc___boxed = lean_int_neg_succ_of_nat(O) -> O;
            l_Int_neg___boxed = lean_int_neg(O borrowed) -> O;
            l_Int_ofNat___boxed = lean_nat_to_int(O) -> O;
            l_Int_sub___boxed = lean_int_sub(O borrowed, O borrowed) -> O;
        ];
    }
    "Init.Data.Int.Bitwise.Basic" {
        imports ["Init.Data.Int.Basic", "Init.Data.Nat.Bitwise.Basic"];
        extern_boxed [l_Int_trailingZeros___boxed = lean_int_trailing_zeros(O borrowed) -> O];
    }
    "Init.Data.Int.DivMod" {
        imports [
            "Init.Data.Int.DivMod.Basic",
            "Init.Data.Int.DivMod.Bootstrap",
            "Init.TacticsExtra",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.Int.DivMod.Pow",
        ];
    }
    "Init.Data.Int.DivMod.Basic" {
        imports ["Init.Data.Int.Basic", "Init.Data.Nat.Div.Basic"];
        extern_boxed [
            l_Int_divExact___boxed = lean_int_div_exact(O borrowed, O borrowed, void) -> O;
            l_Int_ediv___boxed = lean_int_ediv(O borrowed, O borrowed) -> O;
            l_Int_emod___boxed = lean_int_emod(O borrowed, O borrowed) -> O;
            l_Int_tdiv___boxed = lean_int_div(O borrowed, O borrowed) -> O;
            l_Int_tmod___boxed = lean_int_mod(O borrowed, O borrowed) -> O;
        ];
    }
    "Init.Data.Int.DivMod.Bootstrap" {
        imports [
            "Init.Data.Int.DivMod.Basic",
            "Init.Data.Int.Lemmas",
            "Init.Data.Int.Order",
            "Init.RCases",
        ];
    }
    "Init.Data.Int.DivMod.Pow" {
        imports [
            "Init.Data.Int.DivMod.Basic",
            "Init.Data.Int.DivMod.Bootstrap",
            "Init.TacticsExtra",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.Int.Pow",
        ];
    }
    "Init.Data.Int.Lemmas" {
        imports ["Init.Data.Int.Basic", "Init.NotationExtra"];
    }
    "Init.Data.Int.LemmasAux" {
        imports ["Init.Data.Int.Lemmas", "Init.Data.Int.Pow"];
    }
    "Init.Data.Int.Linear" {
        imports [
            "Init.NotationExtra",
            "Init.RCases",
            "Init.Data.Nat.Log2",
            "Init.TacticsExtra",
            "Init.Data.Nat.Internal.Linear",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.Int.Pow",
            "Init.Data.AC",
            "Init.Data.Int.LemmasAux",
        ];
        steps [
            exported l_Int_Internal_Linear_instInhabitedExpr_default,
            exported l_Int_Internal_Linear_instInhabitedExpr,
            exported l_Int_Internal_Linear_hugeFuel,
        ];
    }
    "Init.Data.Int.Order" {
        imports ["Init.Data.Order.Factories", "Init.Data.Bool", "Init.Data.Int.Lemmas"];
    }
    "Init.Data.Int.Pow" {
        imports [
            "Init.Data.Int.Basic",
            "Init.Data.Nat.Bitwise.Basic",
            "Init.Data.Nat.Log2",
            "Init.TacticsExtra",
            "Init.Data.Nat.Internal.Linear",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
        ];
    }
    "Init.Data.Int.Repr" {
        imports ["Init.Data.Repr", "Init.Data.String.Defs"];
    }
    "Init.Data.List.Basic" {
        imports ["Init.Grind.Tactics", "Init.Data.Nat.Basic"];
        runtime ["Init.Notation", "Init.Tactics", "Init.Grind.Tactics", "Init.Data.Nat.Basic"];
        meta_steps [exported l_List_lex___auto__1];
    }
    "Init.Data.List.BasicAux" {
        imports ["Init.GetElem", "Init.NotationExtra", "Init.Data.Nat.Internal.Linear"];
    }
    "Init.Data.List.Control" {
        imports ["Init.Control.Lawful.Basic", "Init.Control.StateRef"];
    }
    "Init.Data.List.Impl" {
        imports [
            "Init.RCases",
            "Init.Data.List.Control",
            "Init.Data.List.BasicAux",
            "Init.BinderPredicates",
            "Init.Grind.Annotated",
            "Init.TacticsExtra",
        ];
    }
    "Init.Data.List.ToArrayImpl" {
        imports ["Init.Prelude", "Init.Data.List.Basic"];
    }
    "Init.Data.Nat.Basic" {
        imports ["Init.Core", "Init.Grind.Tactics"];
    }
    "Init.Data.Nat.Big.Basic" {
        imports [
            "Init.Data.ByteArray.Basic",
            "Init.Data.ByteArray.Extra",
            "Init.Data.Ord.Basic",
            "Init.Data.UInt.Log2",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
            "Init.Data.String.Length",
        ];
        globals [l_Lean_Runtime_Big_renderDecimal___boxed__const__1];
        steps [
            exported l_Lean_Runtime_Big_maxBytes,
            exported l_Lean_Runtime_Big_BigNat_empty,
            exported l_Lean_Runtime_Big_BigNat_instInhabited,
            exported l_Lean_Runtime_Big_instMonadRes,
            constant l_Lean_Runtime_Big_renderDecimal___boxed__const__1 "Lean.Runtime.Big.renderDecimal._boxed_const_1" box u32 0,
        ];
        extern_boxed [
            l_Lean_Runtime_Big_BigNat_outOfMemory___boxed = lean_bignum_panic_out_of_memory(O) -> O;
        ];
    }
    "Init.Data.Nat.Big.Div" {
        imports ["Init.Data.Nat.Big.Basic"];
        globals [l_Lean_Runtime_Big_chunksPadded___boxed__const__1];
        steps [
            exported l_Lean_Runtime_Big_decimalBasecaseDigits,
            exported l_Lean_Runtime_Big_decimalSplitDigits,
            constant l_Lean_Runtime_Big_chunksPadded___boxed__const__1 "Lean.Runtime.Big.chunksPadded._boxed_const_1" box u32 0,
            exported l_Lean_Runtime_Big_parseBasecaseDigits,
        ];
    }
    "Init.Data.Nat.BigRuntime" {
        imports ["Init.Data.Nat.Big", "Init.Data.SInt.Basic"];
        steps [
            exported l_Lean_Runtime_maxSmallNat,
            exported l_Lean_Runtime_smallIntBound,
            exported l_Lean_Runtime_uintMax,
        ];
    }
    "Init.Data.Nat.Bitwise" {
        imports ["Init.Data.Nat.Bitwise.Basic", "Init.Data.Nat.Bitwise.Lemmas"];
    }
    "Init.Data.Nat.Bitwise.Basic" {
        imports ["Init.Grind.Tactics", "Init.Data.Nat.Div.Basic"];
        meta ["Init.MetaTypes"];
        extern_boxed [
            l_Nat_land___boxed = lean_nat_land(O borrowed, O borrowed) -> O;
            l_Nat_lor___boxed = lean_nat_lor(O borrowed, O borrowed) -> O;
            l_Nat_shiftLeft___boxed = lean_nat_shiftl(O borrowed, O borrowed) -> O;
            l_Nat_shiftRight___boxed = lean_nat_shiftr(O borrowed, O borrowed) -> O;
            l_Nat_trailingZeros___boxed = lean_nat_trailing_zeros(O borrowed) -> O;
            l_Nat_xor___boxed = lean_nat_lxor(O borrowed, O borrowed) -> O;
        ];
    }
    "Init.Data.Nat.Bitwise.Lemmas" {
        imports [
            "Init.Data.Nat.Bitwise.Basic",
            "Init.BinderPredicates",
            "Init.Data.Bool",
            "Init.Data.Nat.Log2",
            "Init.Data.Int.Pow",
        ];
        meta_steps [
            exported l_Nat_bitwise__div__two__pow___auto__9,
            exported l_Nat_bitwise__mod__two__pow___auto__9,
            exported l_Nat_bitwise__mul__two__pow___auto__9,
            exported l_Nat_shiftLeft__bitwise__distrib___auto__5,
            exported l_Nat_shiftRight__bitwise__distrib___auto__5,
        ];
    }
    "Init.Data.Nat.Compare" {
        imports ["Init.Data.Ord.Basic"];
    }
    "Init.Data.Nat.Div.Basic" {
        imports ["Init.Tactics", "Init.Core", "Init.WF", "Init.MetaTypes"];
        runtime ["Init.Tactics", "Init.Core", "Init.WF"];
        meta ["Init.MetaTypes"];
        steps [exported l_Nat_instDvd];
        extern_boxed [
            l_Nat_divExact___boxed = lean_nat_div_exact(O borrowed, O borrowed, void) -> O;
        ];
    }
    "Init.Data.Nat.Div.Lemmas" {
        imports [
            "Init.TacticsExtra",
            "Init.NotationExtra",
            "Init.Data.Nat.Log2",
            "Init.Data.Nat.Internal.Linear",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
            "Init.Data.Nat.Simproc",
        ];
    }
    "Init.Data.Nat.ExtendedGcd" {
        imports ["Init.NotationExtra", "Init.RCases", "Init.Data.Int.Repr", "Init.Data.AC"];
        steps [
            exported l_Nat_instInhabitedExtendedGcdResult_default,
            exported l_Nat_instInhabitedExtendedGcdResult,
        ];
    }
    "Init.Data.Nat.Fold" {
        imports [
            "Init.Control.Lawful.Basic",
            "Init.NotationExtra",
            "Init.Data.Nat.PowMod",
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.BinderPredicates",
            "Init.Grind.Annotated",
            "Init.Grind.Util",
        ];
        meta_steps [
            exported l___private_Init_Data_Nat_Fold_0__Nat_dfoldCast___auto__1,
            exported l___private_Init_Data_Nat_Fold_0__Nat_dfoldCast__eq__dfoldCast__iff___auto__9,
            exported l___private_Init_Data_Nat_Fold_0__Nat_apply__dfoldCast___auto__3,
            exported l_Nat_dfold___auto__1,
            exported l_Nat_dfoldRev___auto__1,
            exported l_Nat_dfold__zero___auto__1,
            exported l___private_Init_Data_Nat_Fold_0__Nat_dfold__loop__succ___auto__5,
            exported l_Nat_dfold__succ___auto__3,
            exported l_Nat_dfold__congr___auto__1,
            exported l_Nat_dfold__add___auto__5,
            exported l_Nat_dfoldRev__zero___auto__1,
            exported l_Nat_dfoldRev__succ___auto__3,
            exported l_Nat_dfoldRev__congr___auto__1,
            exported l_Nat_dfoldRev__add___auto__5,
        ];
    }
    "Init.Data.Nat.Internal.Linear" {
        imports ["Init.GetElem", "Init.NotationExtra", "Init.Data.Bool"];
        steps [exported l_Nat_Internal_Linear_fixedVar, exported l_Nat_Internal_Linear_hugeFuel];
    }
    "Init.Data.Nat.Internal.SOM" {
        imports ["Init.Data.Nat.Internal.Linear", "Init.Data.List.BasicAux"];
        runtime ["Init.Data.Nat.Internal.Linear", "Init.Data.List.BasicAux", "Init.Meta"];
    }
    "Init.Data.Nat.Log2" {
        imports ["Init.Grind.Tactics", "Init.Data.Nat.Div.Basic", "Init.NotationExtra"];
        extern_boxed [l_Nat_log2___boxed = lean_nat_log2(O borrowed) -> O];
    }
    "Init.Data.Nat.MinMax" {
        imports ["Init.Data.Nat.Basic", "Init.NotationExtra"];
    }
    "Init.Data.Nat.Order" {
        imports ["Init.Data.Nat.Basic", "Init.Data.Nat.MinMax", "Init.Data.Order.Factories"];
    }
    "Init.Data.Nat.PowMod" {
        imports [
            "Init.Data.Nat.Bitwise.Basic",
            "Init.Data.Nat.Log2",
            "Init.TacticsExtra",
            "Init.Data.Nat.Internal.Linear",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
        ];
        extern_boxed [
            l_Nat_powMod___boxed = lean_nat_powmod(O borrowed, O borrowed, O borrowed) -> O;
        ];
    }
    "Init.Data.Nat.Power2.Basic" {
        imports ["Init.Grind.Tactics", "Init.Data.Nat.Internal.Linear"];
    }
    "Init.Data.Nat.Power2.Lemmas" {
        imports [
            "Init.Data.Nat.Power2.Basic",
            "Init.Data.Nat.Log2",
            "Init.TacticsExtra",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
        ];
    }
    "Init.Data.Nat.Simproc" {
        imports [
            "Init.Grind.Tactics",
            "Init.Data.Bool",
            "Init.Data.Nat.Log2",
            "Init.TacticsExtra",
            "Init.Data.Nat.Internal.Linear",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
        ];
    }
    "Init.Data.OfScientific" {
        imports ["Init.Prelude", "Init.Data.Float.Float32"];
        steps [
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__1,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__2,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__3,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__4,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__5,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__6,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__7,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__8,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__9,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__10,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__11,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__12,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__13,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__14,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__15,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__16,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__17,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__18,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__19,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__20,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__21,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__22,
            exported l_Float_exactlyRepresentablePowersOfTen___closed__23___boxed__const__23,
            exported l_Float_exactlyRepresentablePowersOfTen,
            exported l_Float32_exactlyRepresentablePowersOfTen___closed__11___boxed__const__1,
            exported l_Float32_exactlyRepresentablePowersOfTen___closed__11___boxed__const__2,
            exported l_Float32_exactlyRepresentablePowersOfTen___closed__11___boxed__const__3,
            exported l_Float32_exactlyRepresentablePowersOfTen___closed__11___boxed__const__4,
            exported l_Float32_exactlyRepresentablePowersOfTen___closed__11___boxed__const__5,
            exported l_Float32_exactlyRepresentablePowersOfTen___closed__11___boxed__const__6,
            exported l_Float32_exactlyRepresentablePowersOfTen___closed__11___boxed__const__7,
            exported l_Float32_exactlyRepresentablePowersOfTen___closed__11___boxed__const__8,
            exported l_Float32_exactlyRepresentablePowersOfTen___closed__11___boxed__const__9,
            exported l_Float32_exactlyRepresentablePowersOfTen___closed__11___boxed__const__10,
            exported l_Float32_exactlyRepresentablePowersOfTen___closed__11___boxed__const__11,
            exported l_Float32_exactlyRepresentablePowersOfTen,
        ];
    }
    "Init.Data.Option.Basic" {
        imports ["Init.Control.Basic", "Init.Grind.Tactics"];
    }
    "Init.Data.Ord.Array" {
        imports ["Init.Data.Ord.Basic", "Init.Omega"];
    }
    "Init.Data.Ord.Basic" {
        imports ["Init.Grind.Tactics", "Init.RCases", "Init.NotationExtra"];
        steps [exported l_instInhabitedOrdering_default, exported l_instInhabitedOrdering];
    }
    "Init.Data.Ord.SInt" {
        imports [
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.BinderPredicates",
            "Init.Grind.Annotated",
            "Init.TacticsExtra",
            "Init.Data.Nat.Log2",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
            "Init.Data.Array.Lemmas",
            "Init.Data.Ord.Array",
            "Init.Data.SInt.Basic",
            "Init.Data.SInt.Lemmas",
        ];
    }
    "Init.Data.Ord.UInt" {
        imports [
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.BinderPredicates",
            "Init.Grind.Annotated",
            "Init.TacticsExtra",
            "Init.Data.Nat.Log2",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
            "Init.Data.Array.Lemmas",
            "Init.Data.Ord.Array",
            "Init.Data.UInt.Basic",
            "Init.Data.UInt.Lemmas",
        ];
    }
    "Init.Data.Order.PackageFactories" {
        imports [
            "Init.Grind.Tactics",
            "Init.NotationExtra",
            "Init.Data.Ord.Basic",
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.BinderPredicates",
            "Init.Grind.Annotated",
            "Init.TacticsExtra",
            "Init.Data.Nat.Log2",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
            "Init.Data.Array.Lemmas",
            "Init.Data.Ord.Array",
        ];
        meta_steps [
            exported l_Std_Packages_PreorderOfLEArgs_le___autoParam,
            exported l_Std_Packages_PreorderOfLEArgs_decidableLE___autoParam,
            exported l_Std_Packages_PreorderOfLEArgs_lt___autoParam,
            exported l_Std_Packages_PreorderOfLEArgs_beq___autoParam,
            exported l_Std_Packages_PreorderOfLEArgs_lt__iff___autoParam,
            exported l_Std_Packages_PreorderOfLEArgs_decidableLT___autoParam,
            exported l_Std_Packages_PreorderOfLEArgs_beq__iff__le__and__ge___autoParam,
            exported l_Std_Packages_PreorderOfLEArgs_le__refl___autoParam,
            exported l_Std_Packages_PreorderOfLEArgs_le__trans___autoParam,
            exported l_Std_PreorderPackage_ofLE___auto__1,
            exported l_Std_Packages_PartialOrderOfLEArgs_le__antisymm___autoParam,
            exported l_Std_PartialOrderPackage_ofLE___auto__1,
            exported l_Std_Packages_LinearPreorderOfLEArgs_ord___autoParam,
            exported l_Std_Packages_LinearPreorderOfLEArgs_le__total___autoParam,
            exported l_Std_Packages_LinearPreorderOfLEArgs_isLE__compare___autoParam,
            exported l_Std_Packages_LinearPreorderOfLEArgs_isGE__compare___autoParam,
            exported l_Std_LinearPreorderPackage_ofLE___auto__1,
            exported l_Std_Packages_LinearOrderOfLEArgs_min___autoParam,
            exported l_Std_Packages_LinearOrderOfLEArgs_max___autoParam,
            exported l_Std_Packages_LinearOrderOfLEArgs_min__eq___autoParam,
            exported l_Std_Packages_LinearOrderOfLEArgs_max__eq___autoParam,
            exported l_Std_LinearOrderPackage_ofLE___auto__1,
            exported l_Std_Packages_LinearPreorderOfOrdArgs_ord___autoParam,
            exported l_Std_Packages_LinearPreorderOfOrdArgs_transOrd___autoParam,
            exported l_Std_Packages_LinearPreorderOfOrdArgs_le___autoParam,
            exported l_Std_Packages_LinearPreorderOfOrdArgs_lawfulOrderOrd___autoParam,
            exported l_Std_Packages_LinearPreorderOfOrdArgs_decidableLE___autoParam,
            exported l_Std_Packages_LinearPreorderOfOrdArgs_lt___autoParam,
            exported l_Std_Packages_LinearPreorderOfOrdArgs_lt__iff___autoParam,
            exported l_Std_Packages_LinearPreorderOfOrdArgs_decidableLT___autoParam,
            exported l_Std_Packages_LinearPreorderOfOrdArgs_beq___autoParam,
            exported l_Std_Packages_LinearPreorderOfOrdArgs_beq__iff___autoParam,
            exported l_Std_LinearPreorderPackage_ofOrd___auto__1,
            exported l_Std_Packages_LinearOrderOfOrdArgs_eq__of__compare___autoParam,
            exported l_Std_Packages_LinearOrderOfOrdArgs_min___autoParam,
            exported l_Std_Packages_LinearOrderOfOrdArgs_max___autoParam,
            exported l_Std_Packages_LinearOrderOfOrdArgs_min__eq___autoParam,
            exported l_Std_Packages_LinearOrderOfOrdArgs_max__eq___autoParam,
            exported l_Std_LinearOrderPackage_ofOrd___auto__1,
        ];
    }
    "Init.Data.Random" {
        imports ["Init.System.IO", "Init.Data.ByteArray.Extra"];
        globals [l_IO_stdGenRef];
        steps [
            exported l_instInhabitedStdGen,
            init l___private_Init_Data_Random_0__initFn_00___x40_Init_Data_Random_2456098205____hygCtx___hyg_2_ -> l_IO_stdGenRef,
        ];
    }
    "Init.Data.Range.Polymorphic.Char" {
        imports ["Init.Data.Char.Ordinal", "Init.Data.Range.Polymorphic.Fin"];
        steps [
            exported l_Char_instLeast_x3f___closed__0___boxed__const__1,
            exported l_Char_instLeast_x3f,
        ];
    }
    "Init.Data.Rat" {
        imports ["Init.Data.Rat.Basic"];
    }
    "Init.Data.Rat.Basic" {
        imports [
            "Init.NotationExtra",
            "Init.RCases",
            "Init.Data.Int.DivMod.Basic",
            "Init.Data.String.Defs",
            "Init.Data.ToString.Extra",
            "Init.Data.Hashable",
            "Init.Data.Nat.Div.Lemmas",
        ];
        steps [exported l_instInhabitedRat, exported l_Rat_instLT, exported l_Rat_instLE];
        meta_steps [
            exported l_Rat_den__nz___autoParam,
            exported l_Rat_reduced___autoParam,
            exported l_Rat_normalize___auto__1,
        ];
    }
    "Init.Data.Repr" {
        imports ["Init.Data.Format.Basic"];
        steps [
            exported l___private_Init_Data_Repr_0__Nat_reprArray,
            exported l_instReprAtomBool,
            exported l_instReprAtomNat,
            exported l_instReprAtomInt,
            exported l_instReprAtomChar,
            exported l_instReprAtomString,
            exported l_instReprAtomUInt8,
            exported l_instReprAtomUInt16,
            exported l_instReprAtomUInt32,
            exported l_instReprAtomUInt64,
            exported l_instReprAtomUSize,
        ];
        extern_boxed [l_USize_repr___boxed = lean_string_of_usize(usize) -> O];
    }
    "Init.Data.SInt.Basic" {
        imports ["Init.Data.UInt.Basic", "Init.Data.ToString.Extra"];
        steps [
            exported l_Int8_size,
            exported l_instReprAtomInt8,
            exported l_Int8_maxValue,
            exported l_Int8_minValue,
            exported l_instInhabitedInt8,
            exported l_instLTInt8,
            exported l_instLEInt8,
            exported l_Int16_size,
            exported l_instReprAtomInt16,
            exported l_Int16_maxValue,
            exported l_Int16_minValue,
            exported l_instInhabitedInt16,
            exported l_instLTInt16,
            exported l_instLEInt16,
            exported l_Int32_size,
            exported l_instReprAtomInt32,
            exported l_Int32_maxValue,
            exported l_Int32_minValue,
            exported l_instInhabitedInt32,
            exported l_instLTInt32,
            exported l_instLEInt32,
            exported l_Int64_size,
            exported l_instReprAtomInt64,
            exported l_Int64_maxValue,
            exported l_Int64_minValue,
            exported l_instInhabitedInt64,
            exported l_instLTInt64,
            exported l_instLEInt64,
            exported l_ISize_size,
            exported l_instReprAtomISize,
            exported l_ISize_maxValue,
            exported l_ISize_minValue,
            exported l_instInhabitedISize,
            exported l_instLTISize,
            exported l_instLEISize,
        ];
        extern_boxed [
            l_Bool_toISize___boxed = lean_bool_to_isize(u8) -> usize;
            l_Bool_toInt16___boxed = lean_bool_to_int16(u8) -> u16;
            l_Bool_toInt32___boxed = lean_bool_to_int32(u8) -> u32;
            l_Bool_toInt64___boxed = lean_bool_to_int64(u8) -> u64;
            l_Bool_toInt8___boxed = lean_bool_to_int8(u8) -> u8;
            l_ISize_abs___boxed = lean_isize_abs(usize) -> usize;
            l_ISize_add___boxed = lean_isize_add(usize, usize) -> usize;
            l_ISize_complement___boxed = lean_isize_complement(usize) -> usize;
            l_ISize_decEq___boxed = lean_isize_dec_eq(usize, usize) -> u8;
            l_ISize_decLe___boxed = lean_isize_dec_le(usize, usize) -> u8;
            l_ISize_decLt___boxed = lean_isize_dec_lt(usize, usize) -> u8;
            l_ISize_div___boxed = lean_isize_div(usize, usize) -> usize;
            l_ISize_land___boxed = lean_isize_land(usize, usize) -> usize;
            l_ISize_lor___boxed = lean_isize_lor(usize, usize) -> usize;
            l_ISize_mod___boxed = lean_isize_mod(usize, usize) -> usize;
            l_ISize_mul___boxed = lean_isize_mul(usize, usize) -> usize;
            l_ISize_neg___boxed = lean_isize_neg(usize) -> usize;
            l_ISize_ofInt___boxed = lean_isize_of_int(O borrowed) -> usize;
            l_ISize_ofNat___boxed = lean_isize_of_nat(O borrowed) -> usize;
            l_ISize_shiftLeft___boxed = lean_isize_shift_left(usize, usize) -> usize;
            l_ISize_shiftRight___boxed = lean_isize_shift_right(usize, usize) -> usize;
            l_ISize_sub___boxed = lean_isize_sub(usize, usize) -> usize;
            l_ISize_toInt16___boxed = lean_isize_to_int16(usize) -> u16;
            l_ISize_toInt32___boxed = lean_isize_to_int32(usize) -> u32;
            l_ISize_toInt64___boxed = lean_isize_to_int64(usize) -> u64;
            l_ISize_toInt8___boxed = lean_isize_to_int8(usize) -> u8;
            l_ISize_toInt___boxed = lean_isize_to_int(usize) -> O;
            l_ISize_xor___boxed = lean_isize_xor(usize, usize) -> usize;
            l_Int16_abs___boxed = lean_int16_abs(u16) -> u16;
            l_Int16_add___boxed = lean_int16_add(u16, u16) -> u16;
            l_Int16_complement___boxed = lean_int16_complement(u16) -> u16;
            l_Int16_decEq___boxed = lean_int16_dec_eq(u16, u16) -> u8;
            l_Int16_decLe___boxed = lean_int16_dec_le(u16, u16) -> u8;
            l_Int16_decLt___boxed = lean_int16_dec_lt(u16, u16) -> u8;
            l_Int16_div___boxed = lean_int16_div(u16, u16) -> u16;
            l_Int16_land___boxed = lean_int16_land(u16, u16) -> u16;
            l_Int16_lor___boxed = lean_int16_lor(u16, u16) -> u16;
            l_Int16_mod___boxed = lean_int16_mod(u16, u16) -> u16;
            l_Int16_mul___boxed = lean_int16_mul(u16, u16) -> u16;
            l_Int16_neg___boxed = lean_int16_neg(u16) -> u16;
            l_Int16_ofInt___boxed = lean_int16_of_int(O borrowed) -> u16;
            l_Int16_ofNat___boxed = lean_int16_of_nat(O borrowed) -> u16;
            l_Int16_shiftLeft___boxed = lean_int16_shift_left(u16, u16) -> u16;
            l_Int16_shiftRight___boxed = lean_int16_shift_right(u16, u16) -> u16;
            l_Int16_sub___boxed = lean_int16_sub(u16, u16) -> u16;
            l_Int16_toISize___boxed = lean_int16_to_isize(u16) -> usize;
            l_Int16_toInt32___boxed = lean_int16_to_int32(u16) -> u32;
            l_Int16_toInt64___boxed = lean_int16_to_int64(u16) -> u64;
            l_Int16_toInt8___boxed = lean_int16_to_int8(u16) -> u8;
            l_Int16_toInt___boxed = lean_int16_to_int(u16) -> O;
            l_Int16_xor___boxed = lean_int16_xor(u16, u16) -> u16;
            l_Int32_abs___boxed = lean_int32_abs(u32) -> u32;
            l_Int32_add___boxed = lean_int32_add(u32, u32) -> u32;
            l_Int32_complement___boxed = lean_int32_complement(u32) -> u32;
            l_Int32_decEq___boxed = lean_int32_dec_eq(u32, u32) -> u8;
            l_Int32_decLe___boxed = lean_int32_dec_le(u32, u32) -> u8;
            l_Int32_decLt___boxed = lean_int32_dec_lt(u32, u32) -> u8;
            l_Int32_div___boxed = lean_int32_div(u32, u32) -> u32;
            l_Int32_land___boxed = lean_int32_land(u32, u32) -> u32;
            l_Int32_lor___boxed = lean_int32_lor(u32, u32) -> u32;
            l_Int32_mod___boxed = lean_int32_mod(u32, u32) -> u32;
            l_Int32_mul___boxed = lean_int32_mul(u32, u32) -> u32;
            l_Int32_neg___boxed = lean_int32_neg(u32) -> u32;
            l_Int32_ofInt___boxed = lean_int32_of_int(O borrowed) -> u32;
            l_Int32_ofNat___boxed = lean_int32_of_nat(O borrowed) -> u32;
            l_Int32_shiftLeft___boxed = lean_int32_shift_left(u32, u32) -> u32;
            l_Int32_shiftRight___boxed = lean_int32_shift_right(u32, u32) -> u32;
            l_Int32_sub___boxed = lean_int32_sub(u32, u32) -> u32;
            l_Int32_toISize___boxed = lean_int32_to_isize(u32) -> usize;
            l_Int32_toInt16___boxed = lean_int32_to_int16(u32) -> u16;
            l_Int32_toInt64___boxed = lean_int32_to_int64(u32) -> u64;
            l_Int32_toInt8___boxed = lean_int32_to_int8(u32) -> u8;
            l_Int32_toInt___boxed = lean_int32_to_int(u32) -> O;
            l_Int32_xor___boxed = lean_int32_xor(u32, u32) -> u32;
            l_Int64_abs___boxed = lean_int64_abs(u64) -> u64;
            l_Int64_add___boxed = lean_int64_add(u64, u64) -> u64;
            l_Int64_complement___boxed = lean_int64_complement(u64) -> u64;
            l_Int64_decEq___boxed = lean_int64_dec_eq(u64, u64) -> u8;
            l_Int64_decLe___boxed = lean_int64_dec_le(u64, u64) -> u8;
            l_Int64_decLt___boxed = lean_int64_dec_lt(u64, u64) -> u8;
            l_Int64_div___boxed = lean_int64_div(u64, u64) -> u64;
            l_Int64_land___boxed = lean_int64_land(u64, u64) -> u64;
            l_Int64_lor___boxed = lean_int64_lor(u64, u64) -> u64;
            l_Int64_mod___boxed = lean_int64_mod(u64, u64) -> u64;
            l_Int64_mul___boxed = lean_int64_mul(u64, u64) -> u64;
            l_Int64_neg___boxed = lean_int64_neg(u64) -> u64;
            l_Int64_ofInt___boxed = lean_int64_of_int(O borrowed) -> u64;
            l_Int64_ofNat___boxed = lean_int64_of_nat(O borrowed) -> u64;
            l_Int64_shiftLeft___boxed = lean_int64_shift_left(u64, u64) -> u64;
            l_Int64_shiftRight___boxed = lean_int64_shift_right(u64, u64) -> u64;
            l_Int64_sub___boxed = lean_int64_sub(u64, u64) -> u64;
            l_Int64_toISize___boxed = lean_int64_to_isize(u64) -> usize;
            l_Int64_toInt16___boxed = lean_int64_to_int16(u64) -> u16;
            l_Int64_toInt32___boxed = lean_int64_to_int32(u64) -> u32;
            l_Int64_toInt8___boxed = lean_int64_to_int8(u64) -> u8;
            l_Int64_toInt___boxed = lean_int64_to_int_sint(u64) -> O;
            l_Int64_xor___boxed = lean_int64_xor(u64, u64) -> u64;
            l_Int8_abs___boxed = lean_int8_abs(u8) -> u8;
            l_Int8_add___boxed = lean_int8_add(u8, u8) -> u8;
            l_Int8_complement___boxed = lean_int8_complement(u8) -> u8;
            l_Int8_decEq___boxed = lean_int8_dec_eq(u8, u8) -> u8;
            l_Int8_decLe___boxed = lean_int8_dec_le(u8, u8) -> u8;
            l_Int8_decLt___boxed = lean_int8_dec_lt(u8, u8) -> u8;
            l_Int8_div___boxed = lean_int8_div(u8, u8) -> u8;
            l_Int8_land___boxed = lean_int8_land(u8, u8) -> u8;
            l_Int8_lor___boxed = lean_int8_lor(u8, u8) -> u8;
            l_Int8_mod___boxed = lean_int8_mod(u8, u8) -> u8;
            l_Int8_mul___boxed = lean_int8_mul(u8, u8) -> u8;
            l_Int8_neg___boxed = lean_int8_neg(u8) -> u8;
            l_Int8_ofInt___boxed = lean_int8_of_int(O borrowed) -> u8;
            l_Int8_ofNat___boxed = lean_int8_of_nat(O borrowed) -> u8;
            l_Int8_shiftLeft___boxed = lean_int8_shift_left(u8, u8) -> u8;
            l_Int8_shiftRight___boxed = lean_int8_shift_right(u8, u8) -> u8;
            l_Int8_sub___boxed = lean_int8_sub(u8, u8) -> u8;
            l_Int8_toISize___boxed = lean_int8_to_isize(u8) -> usize;
            l_Int8_toInt16___boxed = lean_int8_to_int16(u8) -> u16;
            l_Int8_toInt32___boxed = lean_int8_to_int32(u8) -> u32;
            l_Int8_toInt64___boxed = lean_int8_to_int64(u8) -> u64;
            l_Int8_toInt___boxed = lean_int8_to_int(u8) -> O;
            l_Int8_xor___boxed = lean_int8_xor(u8, u8) -> u8;
        ];
    }
    "Init.Data.SInt.Bitwise" {
        imports [
            "Init.Data.UInt.Basic",
            "Init.Data.Nat.PowMod",
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.Grind.Annotated",
            "Init.Data.List.Impl",
            "Init.Grind.Util",
            "Init.Data.BitVec.Bootstrap",
            "Init.Grind.Norm",
            "Init.Data.SInt.Basic",
            "Init.Data.Int.DivMod",
            "Init.Data.SInt.Lemmas",
        ];
    }
    "Init.Data.SInt.IntToBitVec" {
        imports ["Init.Data.SInt.Lemmas", "Init.Data.SInt.Bitwise", "Init.Data.UInt.IntToBitVec"];
    }
    "Init.Data.SInt.Lemmas" {
        imports [
            "Init.Data.Nat.Bitwise.Basic",
            "Init.Data.SInt.Basic",
            "Init.Data.BitVec.Bootstrap",
            "Init.Grind.Norm",
            "Init.Data.Int.DivMod",
            "Init.Data.UInt.Lemmas",
        ];
    }
    "Init.Data.String.Basic" {
        imports [
            "Init.Data.Char.Basic",
            "Init.RCases",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
        ];
        steps [exported l_panic___at___00String_Slice_Pos_get_x21_spec__0___boxed__const__1];
        extern_boxed [
            l_ByteArray_validateUTF8___boxed = lean_string_validate_utf8(O borrowed) -> u8;
            l_String_Pos_Raw_atEnd___boxed = lean_string_utf8_at_end(O borrowed, O borrowed) -> u8;
            l_String_Pos_Raw_extract___boxed = lean_string_utf8_extract(O borrowed, O borrowed, O borrowed) -> O;
            l_String_Pos_Raw_get___boxed = lean_string_utf8_get(O borrowed, O borrowed) -> u32;
            l_String_Pos_Raw_get_x21___boxed = lean_string_utf8_get_bang(O borrowed, O borrowed) -> u32;
            l_String_Pos_Raw_get_x27___boxed = lean_string_utf8_get_fast(O borrowed, O borrowed, void) -> u32;
            l_String_Pos_Raw_get_x3f___boxed = lean_string_utf8_get_opt(O borrowed, O borrowed) -> O;
            l_String_Pos_Raw_isValid___boxed = lean_string_is_valid_pos(O borrowed, O borrowed) -> u8;
            l_String_Pos_Raw_next___boxed = lean_string_utf8_next(O borrowed, O borrowed) -> O;
            l_String_Pos_Raw_next_x27___boxed = lean_string_utf8_next_fast(O borrowed, O borrowed, void) -> O;
            l_String_Pos_Raw_prev___boxed = lean_string_utf8_prev(O borrowed, O borrowed) -> O;
            l_String_Pos_next___boxed = lean_string_utf8_next_fast(O borrowed, O borrowed, void) -> O;
            l_String_atEnd___boxed = lean_string_utf8_at_end(O borrowed, O borrowed) -> u8;
            l_String_decodeChar___boxed = lean_string_utf8_get_fast(O borrowed, O borrowed, void) -> u32;
            l_String_extract___boxed = lean_string_utf8_extract_fast(O borrowed, O borrowed, O borrowed) -> O;
            l_String_get___boxed = lean_string_utf8_get(O borrowed, O borrowed) -> u32;
            l_String_get_x21___boxed = lean_string_utf8_get_bang(O borrowed, O borrowed) -> u32;
            l_String_get_x27___boxed = lean_string_utf8_get_fast(O borrowed, O borrowed, void) -> u32;
            l_String_get_x3f___boxed = lean_string_utf8_get_opt(O borrowed, O borrowed) -> O;
            l_String_next___boxed = lean_string_utf8_next(O borrowed, O borrowed) -> O;
            l_String_next_x27___boxed = lean_string_utf8_next_fast(O borrowed, O borrowed, void) -> O;
            l_String_prev___boxed = lean_string_utf8_prev(O borrowed, O borrowed) -> O;
        ];
    }
    "Init.Data.String.Bootstrap" {
        imports ["Init.Data.List.Basic", "Init.Data.UInt.BasicAux", "Init.Data.Char.Basic"];
        steps [exported l_String_instOfNatRaw];
        extern_boxed [
            l_String_Internal_any___boxed = lean_string_any(O, O) -> u8;
            l_String_Internal_append___boxed = lean_string_append(O, O borrowed) -> O;
            l_String_Internal_atEnd___boxed = lean_string_utf8_at_end(O borrowed, O borrowed) -> u8;
            l_String_Internal_capitalize___boxed = lean_string_capitalize(O) -> O;
            l_String_Internal_contains___boxed = lean_string_contains(O, u32) -> u8;
            l_String_Internal_dropRight___boxed = lean_string_dropright(O, O) -> O;
            l_String_Internal_drop___boxed = lean_string_drop(O, O) -> O;
            l_String_Internal_extract___boxed = lean_string_utf8_extract(O borrowed, O borrowed, O borrowed) -> O;
            l_String_Internal_foldl___boxed = lean_string_foldl(O, O, O) -> O;
            l_String_Internal_front___boxed = lean_string_front(O) -> u32;
            l_String_Internal_getUTF8Byte___boxed = lean_string_get_byte_fast(O borrowed, O, void) -> u8;
            l_String_Internal_get___boxed = lean_string_utf8_get(O borrowed, O borrowed) -> u32;
            l_String_Internal_intercalate___boxed = lean_string_intercalate(O, O) -> O;
            l_String_Internal_isEmpty___boxed = lean_string_isempty(O) -> u8;
            l_String_Internal_isPrefixOf___boxed = lean_string_isprefixof(O, O) -> u8;
            l_String_Internal_length___boxed = lean_string_length(O borrowed) -> O;
            l_String_Internal_nextWhile___boxed = lean_string_nextwhile(O, O, O) -> O;
            l_String_Internal_next___boxed = lean_string_utf8_next(O borrowed, O borrowed) -> O;
            l_String_Internal_offsetOfPos___boxed = lean_string_offsetofpos(O, O) -> O;
            l_String_Internal_posOf___boxed = lean_string_posof(O, u32) -> O;
            l_String_Internal_pushn___boxed = lean_string_pushn(O, u32, O) -> O;
            l_String_Internal_trim___boxed = lean_string_trim(O) -> O;
            l_String_Internal_ugetUTF8Byte___boxed = lean_string_uget_byte_fast(O borrowed, usize, void) -> u8;
            l_String_Pos_Raw_Internal_min___boxed = lean_string_pos_min(O, O) -> O;
            l_String_Pos_Raw_Internal_sub___boxed = lean_string_pos_sub(O, O) -> O;
            l_String_mk___boxed = lean_string_mk(O) -> O;
            l_String_push___boxed = lean_string_push(O, u32) -> O;
            l_Substring_Raw_Internal_all___boxed = lean_substring_all(O, O) -> u8;
            l_Substring_Raw_Internal_beq___boxed = lean_substring_beq(O, O) -> u8;
            l_Substring_Raw_Internal_drop___boxed = lean_substring_drop(O, O) -> O;
            l_Substring_Raw_Internal_extract___boxed = lean_substring_extract(O, O, O) -> O;
            l_Substring_Raw_Internal_front___boxed = lean_substring_front(O) -> u32;
            l_Substring_Raw_Internal_get___boxed = lean_substring_get(O, O) -> u32;
            l_Substring_Raw_Internal_isEmpty___boxed = lean_substring_isempty(O) -> u8;
            l_Substring_Raw_Internal_prev___boxed = lean_substring_prev(O, O) -> O;
            l_Substring_Raw_Internal_takeWhile___boxed = lean_substring_takewhile(O, O) -> O;
            l_Substring_Raw_Internal_toString___boxed = lean_substring_tostring(O) -> O;
        ];
    }
    "Init.Data.String.Compare" {
        imports ["Init.Data.ByteArray.Lex", "Init.Data.String.Basic"];
        steps [
            exported l_String_instLT,
            exported l_String_instLE,
            exported l_String_instLinearOrderPackage,
        ];
        extern_boxed [
            l_String_compare___boxed = lean_string_compare(O borrowed, O borrowed) -> u8;
            l_String_decidableLT___boxed = lean_string_dec_lt(O borrowed, O borrowed) -> u8;
        ];
    }
    "Init.Data.String.Defs" {
        imports ["Init.Data.String.PosRaw"];
        extern_boxed [
            l_String_append___boxed = lean_string_append(O, O borrowed) -> O;
            l_String_markLinear___boxed = lean_string_mark_linear(O) -> O;
            l_String_propagateMark___boxed = lean_string_propagate_mark(O borrowed, O) -> O;
        ];
    }
    "Init.Data.String.Extra" {
        imports [
            "Init.Data.ByteArray.Basic",
            "Init.Data.String.Basic",
            "Init.Data.String.Search",
            "Init.Data.String.Length",
        ];
    }
    "Init.Data.String.FindPos" {
        imports ["Init.Data.String.Basic", "Init.Data.String.OrderInstances"];
    }
    "Init.Data.String.Hashable" {
        imports ["Init.Data.Hashable", "Init.Data.String.Defs", "Init.Data.String.Subslice"];
    }
    "Init.Data.String.Iterate" {
        imports ["Init.Data.String.Basic", "Init.Data.String.FindPos", "Init.WFExtrinsicFix"];
    }
    "Init.Data.String.Length" {
        imports ["Init.Data.String.Basic"];
        extern_boxed [l_String_length___boxed = lean_string_length(O borrowed) -> O];
    }
    "Init.Data.String.Modify" {
        imports ["Init.Data.String.Basic", "Init.Data.String.FindPos"];
        extern_boxed [
            l_String_Pos_Raw_set___boxed = lean_string_utf8_set(O, O borrowed, u32) -> O;
            l_String_Pos_set___boxed = lean_string_utf8_set(O, O, u32, void) -> O;
            l_String_set___boxed = lean_string_utf8_set(O, O borrowed, u32) -> O;
        ];
    }
    "Init.Data.String.OrderInstances" {
        imports ["Init.Data.String.Defs", "Init.Data.Order.PackageFactories"];
        steps [exported l_String_Pos_Raw_instLinearOrderPackage];
    }
    "Init.Data.String.Pattern.Pred" {
        imports [
            "Init.NotationExtra",
            "Init.RCases",
            "Init.Control.Lawful.Basic",
            "Init.Control.StateRef",
            "Init.WFExtrinsicFix",
            "Init.Data.String.Defs",
            "Init.Data.String.Basic",
            "Init.Data.String.FindPos",
        ];
    }
    "Init.Data.String.Pattern.String" {
        imports [
            "Init.NotationExtra",
            "Init.RCases",
            "Init.Control.Lawful.Basic",
            "Init.Control.StateRef",
            "Init.WFExtrinsicFix",
            "Init.Data.String.Defs",
            "Init.Data.String.Basic",
            "Init.Data.String.FindPos",
            "Init.Data.Ord.UInt",
            "Init.Data.Vector.Basic",
        ];
    }
    "Init.Data.String.PosRaw" {
        imports ["Init.Data.ByteArray.Basic"];
        steps [exported l_String_instLERaw, exported l_String_instLTRaw];
        extern_boxed [
            l_String_getUTF8Byte___boxed = lean_string_get_byte_fast(O borrowed, O, void) -> u8;
            l_String_getUtf8Byte___boxed = lean_string_get_byte_fast(O, O, void) -> u8;
        ];
    }
    "Init.Data.String.Search" {
        imports ["Init.Data.String.Slice.Pattern", "Init.Data.String.Slice.Numeric"];
    }
    "Init.Data.String.Slice.Basic" {
        imports ["Init.Data.String.Basic", "Init.Data.String.FindPos", "Init.Data.String.Compare"];
        steps [exported l_String_Slice_instLT, exported l_String_Slice_instLE];
        extern_boxed [l_String_Slice_hash___boxed = lean_slice_hash(O borrowed) -> u64];
    }
    "Init.Data.String.Slice.Numeric" {
        imports [
            "Init.Data.String.Basic",
            "Init.Data.String.Iterate",
            "Init.Data.String.Slice.Pattern",
        ];
        extern_boxed [l_String_Slice_toNat_x3f___boxed = lean_string_slice_to_nat(O) -> O];
    }
    "Init.Data.String.Slice.Pattern" {
        imports [
            "Init.Data.String.Slice.Basic",
            "Init.WFExtrinsicFix",
            "Init.Data.String.Pattern.Pred",
            "Init.Data.String.Pattern.String",
            "Init.Data.String.Subslice",
        ];
    }
    "Init.Data.String.Subslice" {
        imports ["Init.Data.String.Basic", "Init.Data.String.OrderInstances"];
    }
    "Init.Data.String.Substring" {
        imports ["Init.Data.String.Slice.Pattern", "Init.Data.String.Iterate"];
    }
    "Init.Data.String.TakeDrop" {
        imports ["Init.Data.String.Substring"];
    }
    "Init.Data.ToString.Basic" {
        imports ["Init.Data.Repr"];
    }
    "Init.Data.ToString.Extra" {
        imports ["Init.Data.String.Defs", "Init.Data.Int.Repr"];
    }
    "Init.Data.ToString.Name" {
        imports [
            "Init.Data.String.Substring",
            "Init.Data.String.TakeDrop",
            "Init.Data.String.Search",
        ];
    }
    "Init.Data.UInt.Basic" {
        imports ["Init.Data.BitVec.Basic"];
        steps [
            exported l_instLTUInt16,
            exported l_instLEUInt16,
            exported l_instLTUInt64,
            exported l_instLEUInt64,
        ];
        extern_boxed [
            l_Bool_toUInt16___boxed = lean_bool_to_uint16(u8) -> u16;
            l_Bool_toUInt32___boxed = lean_bool_to_uint32(u8) -> u32;
            l_Bool_toUInt64___boxed = lean_bool_to_uint64(u8) -> u64;
            l_Bool_toUInt8___boxed = lean_bool_to_uint8(u8) -> u8;
            l_Bool_toUSize___boxed = lean_bool_to_usize(u8) -> usize;
            l_UInt16_add___boxed = lean_uint16_add(u16, u16) -> u16;
            l_UInt16_complement___boxed = lean_uint16_complement(u16) -> u16;
            l_UInt16_decLe___boxed = lean_uint16_dec_le(u16, u16) -> u8;
            l_UInt16_decLt___boxed = lean_uint16_dec_lt(u16, u16) -> u8;
            l_UInt16_div___boxed = lean_uint16_div(u16, u16) -> u16;
            l_UInt16_land___boxed = lean_uint16_land(u16, u16) -> u16;
            l_UInt16_lor___boxed = lean_uint16_lor(u16, u16) -> u16;
            l_UInt16_mod___boxed = lean_uint16_mod(u16, u16) -> u16;
            l_UInt16_mul___boxed = lean_uint16_mul(u16, u16) -> u16;
            l_UInt16_neg___boxed = lean_uint16_neg(u16) -> u16;
            l_UInt16_shiftLeft___boxed = lean_uint16_shift_left(u16, u16) -> u16;
            l_UInt16_shiftRight___boxed = lean_uint16_shift_right(u16, u16) -> u16;
            l_UInt16_sub___boxed = lean_uint16_sub(u16, u16) -> u16;
            l_UInt16_toUSize___boxed = lean_uint16_to_usize(u16) -> usize;
            l_UInt16_xor___boxed = lean_uint16_xor(u16, u16) -> u16;
            l_UInt32_complement___boxed = lean_uint32_complement(u32) -> u32;
            l_UInt32_div___boxed = lean_uint32_div(u32, u32) -> u32;
            l_UInt32_land___boxed = lean_uint32_land(u32, u32) -> u32;
            l_UInt32_lor___boxed = lean_uint32_lor(u32, u32) -> u32;
            l_UInt32_mod___boxed = lean_uint32_mod(u32, u32) -> u32;
            l_UInt32_mul___boxed = lean_uint32_mul(u32, u32) -> u32;
            l_UInt32_neg___boxed = lean_uint32_neg(u32) -> u32;
            l_UInt32_shiftLeft___boxed = lean_uint32_shift_left(u32, u32) -> u32;
            l_UInt32_shiftRight___boxed = lean_uint32_shift_right(u32, u32) -> u32;
            l_UInt32_toUSize___boxed = lean_uint32_to_usize(u32) -> usize;
            l_UInt32_xor___boxed = lean_uint32_xor(u32, u32) -> u32;
            l_UInt64_add___boxed = lean_uint64_add(u64, u64) -> u64;
            l_UInt64_complement___boxed = lean_uint64_complement(u64) -> u64;
            l_UInt64_decLe___boxed = lean_uint64_dec_le(u64, u64) -> u8;
            l_UInt64_decLt___boxed = lean_uint64_dec_lt(u64, u64) -> u8;
            l_UInt64_div___boxed = lean_uint64_div(u64, u64) -> u64;
            l_UInt64_land___boxed = lean_uint64_land(u64, u64) -> u64;
            l_UInt64_lor___boxed = lean_uint64_lor(u64, u64) -> u64;
            l_UInt64_mod___boxed = lean_uint64_mod(u64, u64) -> u64;
            l_UInt64_mul___boxed = lean_uint64_mul(u64, u64) -> u64;
            l_UInt64_neg___boxed = lean_uint64_neg(u64) -> u64;
            l_UInt64_shiftLeft___boxed = lean_uint64_shift_left(u64, u64) -> u64;
            l_UInt64_shiftRight___boxed = lean_uint64_shift_right(u64, u64) -> u64;
            l_UInt64_sub___boxed = lean_uint64_sub(u64, u64) -> u64;
            l_UInt64_toUSize___boxed = lean_uint64_to_usize(u64) -> usize;
            l_UInt64_xor___boxed = lean_uint64_xor(u64, u64) -> u64;
            l_UInt8_add___boxed = lean_uint8_add(u8, u8) -> u8;
            l_UInt8_complement___boxed = lean_uint8_complement(u8) -> u8;
            l_UInt8_div___boxed = lean_uint8_div(u8, u8) -> u8;
            l_UInt8_land___boxed = lean_uint8_land(u8, u8) -> u8;
            l_UInt8_lor___boxed = lean_uint8_lor(u8, u8) -> u8;
            l_UInt8_mod___boxed = lean_uint8_mod(u8, u8) -> u8;
            l_UInt8_mul___boxed = lean_uint8_mul(u8, u8) -> u8;
            l_UInt8_neg___boxed = lean_uint8_neg(u8) -> u8;
            l_UInt8_shiftLeft___boxed = lean_uint8_shift_left(u8, u8) -> u8;
            l_UInt8_shiftRight___boxed = lean_uint8_shift_right(u8, u8) -> u8;
            l_UInt8_sub___boxed = lean_uint8_sub(u8, u8) -> u8;
            l_UInt8_toUSize___boxed = lean_uint8_to_usize(u8) -> usize;
            l_UInt8_xor___boxed = lean_uint8_xor(u8, u8) -> u8;
            l_USize_complement___boxed = lean_usize_complement(usize) -> usize;
            l_USize_div___boxed = lean_usize_div(usize, usize) -> usize;
            l_USize_land___boxed = lean_usize_land(usize, usize) -> usize;
            l_USize_lor___boxed = lean_usize_lor(usize, usize) -> usize;
            l_USize_mod___boxed = lean_usize_mod(usize, usize) -> usize;
            l_USize_mul___boxed = lean_usize_mul(usize, usize) -> usize;
            l_USize_neg___boxed = lean_usize_neg(usize) -> usize;
            l_USize_ofNat32___boxed = lean_usize_of_nat(O borrowed, void) -> usize;
            l_USize_shiftLeft___boxed = lean_usize_shift_left(usize, usize) -> usize;
            l_USize_shiftRight___boxed = lean_usize_shift_right(usize, usize) -> usize;
            l_USize_toUInt16___boxed = lean_usize_to_uint16(usize) -> u16;
            l_USize_toUInt32___boxed = lean_usize_to_uint32(usize) -> u32;
            l_USize_toUInt64___boxed = lean_usize_to_uint64(usize) -> u64;
            l_USize_toUInt8___boxed = lean_usize_to_uint8(usize) -> u8;
            l_USize_xor___boxed = lean_usize_xor(usize, usize) -> usize;
        ];
    }
    "Init.Data.UInt.BasicAux" {
        imports ["Init.Data.BitVec.BasicAux", "Init.Data.Fin.Basic"];
        steps [exported l_instLTUSize, exported l_instLEUSize];
        extern_boxed [
            l_UInt16_ofNat___boxed = lean_uint16_of_nat(O borrowed) -> u16;
            l_UInt16_toNat___boxed = lean_uint16_to_nat(u16) -> O;
            l_UInt16_toUInt32___boxed = lean_uint16_to_uint32(u16) -> u32;
            l_UInt16_toUInt64___boxed = lean_uint16_to_uint64(u16) -> u64;
            l_UInt16_toUInt8___boxed = lean_uint16_to_uint8(u16) -> u8;
            l_UInt32_add___boxed = lean_uint32_add(u32, u32) -> u32;
            l_UInt32_ofNat___boxed = lean_uint32_of_nat(O borrowed) -> u32;
            l_UInt32_sub___boxed = lean_uint32_sub(u32, u32) -> u32;
            l_UInt32_toUInt16___boxed = lean_uint32_to_uint16(u32) -> u16;
            l_UInt32_toUInt64___boxed = lean_uint32_to_uint64(u32) -> u64;
            l_UInt32_toUInt8___boxed = lean_uint32_to_uint8(u32) -> u8;
            l_UInt64_ofNat___boxed = lean_uint64_of_nat(O borrowed) -> u64;
            l_UInt64_toNat___boxed = lean_uint64_to_nat(u64) -> O;
            l_UInt64_toUInt16___boxed = lean_uint64_to_uint16(u64) -> u16;
            l_UInt64_toUInt32___boxed = lean_uint64_to_uint32(u64) -> u32;
            l_UInt64_toUInt8___boxed = lean_uint64_to_uint8(u64) -> u8;
            l_UInt8_toNat___boxed = lean_uint8_to_nat(u8) -> O;
            l_UInt8_toUInt16___boxed = lean_uint8_to_uint16(u8) -> u16;
            l_UInt8_toUInt32___boxed = lean_uint8_to_uint32(u8) -> u32;
            l_UInt8_toUInt64___boxed = lean_uint8_to_uint64(u8) -> u64;
            l_USize_add___boxed = lean_usize_add(usize, usize) -> usize;
            l_USize_decLe___boxed = lean_usize_dec_le(usize, usize) -> u8;
            l_USize_decLt___boxed = lean_usize_dec_lt(usize, usize) -> u8;
            l_USize_ofNat___boxed = lean_usize_of_nat(O borrowed) -> usize;
            l_USize_sub___boxed = lean_usize_sub(usize, usize) -> usize;
            l_USize_toNat___boxed = lean_usize_to_nat(usize) -> O;
        ];
    }
    "Init.Data.UInt.Bitwise" {
        imports [
            "Init.Data.BitVec.Basic",
            "Init.Data.UInt.Basic",
            "Init.Data.Nat.Bitwise",
            "Init.Data.BitVec.Bootstrap",
            "Init.Data.Nat.PowMod",
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.Grind.Annotated",
            "Init.Data.List.Impl",
            "Init.Grind.Util",
            "Init.Grind.Norm",
            "Init.Data.Fin.Bitwise",
            "Init.Data.UInt.Lemmas",
        ];
    }
    "Init.Data.UInt.IntToBitVec" {
        imports ["Init.Data.UInt.Lemmas", "Init.Data.UInt.Bitwise"];
    }
    "Init.Data.UInt.Lemmas" {
        imports [
            "Init.Data.UInt.Basic",
            "Init.Data.Fin.Bitwise",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.BitVec.Bootstrap",
            "Init.Data.Nat.PowMod",
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.Grind.Annotated",
            "Init.Data.List.Impl",
            "Init.Grind.Util",
            "Init.Grind.Norm",
            "Init.System.Platform",
        ];
    }
    "Init.Data.UInt.Log2" {
        imports ["Init.Prelude", "Init.Data.Nat.Log2"];
        extern_boxed [
            l_UInt16_log2___boxed = lean_uint16_log2(u16) -> u16;
            l_UInt32_log2___boxed = lean_uint32_log2(u32) -> u32;
            l_UInt64_log2___boxed = lean_uint64_log2(u64) -> u64;
            l_UInt8_log2___boxed = lean_uint8_log2(u8) -> u8;
            l_USize_log2___boxed = lean_usize_log2(usize) -> usize;
        ];
    }
    "Init.Dynamic" {
        imports ["Init.Prelude", "Init.Core"];
        steps [exported l___private_Init_Dynamic_0__DynamicPointed];
    }
    "Init.GetElem" {
        imports ["Init.Util", "Init.Data.Option.Basic"];
        meta_steps [
            exported l_LawfulGetElem_getElem_x3f__def___autoParam,
            exported l_LawfulGetElem_getElem_x21__def___autoParam,
        ];
    }
    "Init.Grind" {
        imports [
            "Init.Grind.Norm",
            "Init.Grind.Lemmas",
            "Init.Grind.Cases",
            "Init.Grind.Propagator",
            "Init.Grind.PP",
            "Init.Grind.Ring",
            "Init.Grind.ToInt",
            "Init.Grind.Module",
            "Init.Grind.Ordered",
            "Init.Grind.Ext",
            "Init.Grind.AC",
            "Init.Grind.Injective",
            "Init.Grind.Order",
            "Init.Grind.Lint",
            "Init.Grind.FieldNormNum",
            "Init.Grind.Config",
            "Init.Grind.Homo",
        ];
    }
    "Init.Grind.AC" {
        imports ["Init.Data.Bool"];
        steps [exported l_Lean_Grind_AC_hugeFuel];
    }
    "Init.Grind.Annotated" {
        imports ["Init.Notation"];
    }
    "Init.Grind.Attr" {
        imports ["Init.Tactics"];
        meta_steps [
            exported l_Lean_Parser_Attr_grindNorm,
            exported l_Lean_Parser_Category_grind__mod,
        ];
    }
    "Init.Grind.Cases" {
        imports ["Init.Grind.Tactics"];
    }
    "Init.Grind.Config" {
        imports ["Init.Core"];
    }
    "Init.Grind.Ext" {
        imports ["Init.RCases"];
    }
    "Init.Grind.FieldNormNum" {
        imports ["Init.Grind.Ring.Field", "Init.Data.Rat.Basic"];
    }
    "Init.Grind.Homo" {
        imports [
            "Init.Data.Rat.Basic",
            "Init.Data.SInt.Basic",
            "Init.Data.String.Compare",
            "Init.Data.String.Lemmas.Decode",
            "Init.Grind.Homo.BitVec",
            "Init.Grind.Homo.Fin",
            "Init.Grind.Homo.Extra",
            "Init.Grind.Homo.UInt8",
            "Init.Grind.Homo.UInt16",
            "Init.Grind.Homo.UInt32",
            "Init.Grind.Homo.UInt64",
            "Init.Grind.Homo.USize",
            "Init.Grind.Homo.Int8",
            "Init.Grind.Homo.Int16",
            "Init.Grind.Homo.Int32",
            "Init.Grind.Homo.Int64",
            "Init.Grind.Homo.ISize",
        ];
    }
    "Init.Grind.Homo.BitVec" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.BitVec.Bootstrap",
            "Init.Data.Nat.PowMod",
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.Grind.Annotated",
            "Init.Data.List.Impl",
            "Init.Grind.Util",
            "Init.Grind.Norm",
            "Init.Data.Int.DivMod",
        ];
    }
    "Init.Grind.Homo.Extra" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.Nat.Bitwise.Basic",
            "Init.Data.Nat.Log2",
            "Init.TacticsExtra",
            "Init.Data.Nat.Internal.Linear",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
            "Init.Data.Nat.Bitwise.Lemmas",
            "Init.Data.Int.LemmasAux",
            "Init.Data.Int.Bitwise.Basic",
            "Init.Data.Nat.Div.Lemmas",
        ];
    }
    "Init.Grind.Homo.Fin" {
        imports [
            "Init.Grind.Attr",
            "Init.RCases",
            "Init.NotationExtra",
            "Init.Data.Nat.PowMod",
            "Init.Data.Fin.Bitwise",
            "Init.Data.Nat.Div.Lemmas",
        ];
    }
    "Init.Grind.Homo.ISize" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
            "Init.Data.SInt.Lemmas",
            "Init.Data.SInt.Bitwise",
        ];
    }
    "Init.Grind.Homo.Int16" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
            "Init.Data.SInt.Lemmas",
            "Init.Data.SInt.Bitwise",
        ];
    }
    "Init.Grind.Homo.Int32" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
            "Init.Data.SInt.Lemmas",
            "Init.Data.SInt.Bitwise",
        ];
    }
    "Init.Grind.Homo.Int64" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
            "Init.Data.SInt.Lemmas",
            "Init.Data.SInt.Bitwise",
        ];
    }
    "Init.Grind.Homo.Int8" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
            "Init.Data.SInt.Lemmas",
            "Init.Data.SInt.Bitwise",
        ];
    }
    "Init.Grind.Homo.UInt16" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
            "Init.Data.SInt.Lemmas",
            "Init.Data.SInt.Bitwise",
        ];
    }
    "Init.Grind.Homo.UInt32" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
            "Init.Data.SInt.Lemmas",
            "Init.Data.SInt.Bitwise",
        ];
    }
    "Init.Grind.Homo.UInt64" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
            "Init.Data.SInt.Lemmas",
            "Init.Data.SInt.Bitwise",
        ];
    }
    "Init.Grind.Homo.UInt8" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
            "Init.Data.SInt.Lemmas",
            "Init.Data.SInt.Bitwise",
        ];
    }
    "Init.Grind.Homo.USize" {
        imports [
            "Init.Grind.Attr",
            "Init.Data.UInt.Lemmas",
            "Init.Data.UInt.Bitwise",
            "Init.Data.SInt.Lemmas",
            "Init.Data.SInt.Bitwise",
        ];
    }
    "Init.Grind.Injective" {
        imports ["Init.Grind.Tactics", "Init.NotationExtra"];
    }
    "Init.Grind.Interactive" {
        imports ["Init.Grind.Attr"];
        meta_steps [
            exported l_Lean_Parser_Tactic_grindLemma,
            exported l_Lean_Parser_Tactic_grindLemmaMin,
            exported l_Lean_Parser_Tactic_grindParam,
            exported l_Lean_Parser_Category_grind__filter,
            exported l_Lean_Parser_Category_grind,
            exported l_Lean_Parser_Tactic_Grind_thm,
            exported l_Lean_Parser_Tactic_Grind_instantiate,
            exported l_Lean_Parser_Tactic_Grind_use,
            exported l_Lean_Parser_Category_grind__ref,
            exported l_Lean_Parser_Tactic_Grind_finish,
            exported l_Lean_Parser_Tactic_Grind_finishTrace,
            exported l_Lean_Parser_Tactic_Grind_next,
            exported l_Lean_Parser_Tactic_Grind_case,
            exported l_Lean_Parser_Tactic_Grind_renameI,
            exported l_Lean_Parser_Tactic_Grind_setConfig,
            exported l_Lean_Parser_Tactic_Grind_symIntro,
            exported l_Lean_Parser_Tactic_Grind_symIntroLight,
            exported l_Lean_Parser_Tactic_Grind_symRw,
            exported l_Lean_Parser_Tactic_Grind_bvNormalize,
            exported l_Lean_Parser_Tactic_Grind_bvDecide,
            exported l_Lean_Parser_Tactic_Grind_bvTrace,
            exported l_Lean_Parser_Tactic_Grind_bvCheck,
            exported l_Lean_Parser_Tactic_Grind_bvDecidePush,
        ];
    }
    "Init.Grind.Lemmas" {
        imports ["Init.Grind.Ring.Basic"];
    }
    "Init.Grind.Lint" {
        imports ["Init.Tactics"];
        meta_steps [exported l_Lean_Grind_grindLintCheck, exported l_Lean_Grind_grindLintInspect];
    }
    "Init.Grind.Module" {
        imports [
            "Init.Grind.Module.Basic",
            "Init.Grind.Module.Envelope",
            "Init.Grind.Module.OfNatModule",
            "Init.Grind.Module.NatModuleNorm",
        ];
    }
    "Init.Grind.Module.Basic" {
        imports ["Init.Data.Int.DivMod.Basic", "Init.Data.Int.Lemmas"];
    }
    "Init.Grind.Module.Envelope" {
        imports ["Init.Grind.Ordered.Module", "Init.Data.AC"];
    }
    "Init.Grind.Module.NatModuleNorm" {
        imports ["Init.Grind.Ordered.Linarith"];
    }
    "Init.Grind.Module.OfNatModule" {
        imports ["Init.Grind.Module.Envelope"];
    }
    "Init.Grind.Norm" {
        imports [
            "Init.Data.Int.Lemmas",
            "Init.Data.Int.Linear",
            "Init.Data.Rat.Basic",
            "Init.Grind.Ring.OfScientific",
            "Init.Data.BitVec.Bootstrap",
        ];
    }
    "Init.Grind.Order" {
        imports ["Init.Grind.Ordered.Ring"];
    }
    "Init.Grind.Ordered" {
        imports [
            "Init.Grind.Ordered.Order",
            "Init.Grind.Ordered.Module",
            "Init.Grind.Ordered.Ring",
            "Init.Grind.Ordered.Field",
            "Init.Grind.Ordered.Int",
            "Init.Grind.Ordered.Rat",
            "Init.Grind.Ordered.Linarith",
        ];
    }
    "Init.Grind.Ordered.Field" {
        imports ["Init.Grind.Ring.Field", "Init.Grind.Ordered.Ring"];
    }
    "Init.Grind.Ordered.Int" {
        imports ["Init.Grind.Ordered.Ring", "Init.GrindInstances.Ring.Int"];
    }
    "Init.Grind.Ordered.Linarith" {
        imports [
            "Init.Grind.Ordered.Ring",
            "Init.Grind.Ring.Field",
            "Init.Data.Ord.Basic",
            "Init.Data.AC",
            "Init.Data.Int.Repr",
        ];
        steps [
            exported l_Lean_Grind_Linarith_instInhabitedExpr_default,
            exported l_Lean_Grind_Linarith_instInhabitedExpr,
        ];
    }
    "Init.Grind.Ordered.Module" {
        imports [
            "Init.Grind.Module.Basic",
            "Init.Data.Nat.Log2",
            "Init.TacticsExtra",
            "Init.Data.Nat.Internal.Linear",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
            "Init.Grind.Ordered.Order",
        ];
    }
    "Init.Grind.Ordered.Order" {
        imports ["Init.Core", "Init.Grind.Tactics", "Init.Data.Order.Factories", "Init.Data.Bool"];
    }
    "Init.Grind.Ordered.Rat" {
        imports ["Init.Grind.Ordered.Ring", "Init.Grind.Ring.OfScientific", "Init.Data.Rat.Basic"];
    }
    "Init.Grind.Ordered.Ring" {
        imports ["Init.Grind.Ring.Basic", "Init.Grind.Ordered.Module"];
    }
    "Init.Grind.PP" {
        imports ["Init.Data.String.Defs"];
        runtime ["Init.Grind.Tactics"];
        meta ["Init.Data.String.Defs"];
    }
    "Init.Grind.Propagator" {
        imports ["Init.Meta"];
        runtime ["Init.Tactics", "Init.Meta.Defs"];
        meta ["Init.Meta"];
        meta_steps [
            exported l_Lean_Parser_command__Grind__propagator_______x28___x29_x3a_x3d__,
            exported l_Lean_Parser_command__Builtin__grind__propagator_________x3a_x3d__,
            exported l_Lean_Parser_grindPropagatorBuiltinAttr,
        ];
    }
    "Init.Grind.Ring" {
        imports [
            "Init.Grind.Ring.Basic",
            "Init.Grind.Ring.Field",
            "Init.Grind.Ring.OfScientific",
            "Init.Grind.Ring.Envelope",
            "Init.Grind.Ring.CommSolver",
            "Init.Grind.Ring.FieldSolver",
            "Init.Grind.Ring.IntSolver",
            "Init.Grind.Ring.CommSemiringAdapter",
        ];
    }
    "Init.Grind.Ring.Basic" {
        imports [
            "Init.Grind.Module.Basic",
            "Init.TacticsExtra",
            "Init.Data.Bool",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.Int.LemmasAux",
        ];
        meta_steps [
            exported l_Lean_Grind_Semiring_ofNat__succ___autoParam,
            exported l_Lean_Grind_Semiring_ofNat__eq__natCast___autoParam,
            exported l_Lean_Grind_Semiring_nsmul__eq__natCast__mul___autoParam,
            exported l_Lean_Grind_Ring_zsmul__natCast__eq__nsmul___autoParam,
            exported l_Lean_Grind_Ring_intCast__ofNat___autoParam,
            exported l_Lean_Grind_Ring_intCast__neg___autoParam,
            exported l_Lean_Grind_CommSemiring_one__mul___autoParam,
            exported l_Lean_Grind_CommSemiring_mul__zero___autoParam,
            exported l_Lean_Grind_CommSemiring_right__distrib___autoParam,
        ];
    }
    "Init.Grind.Ring.CommSemiringAdapter" {
        imports ["Init.Grind.Ring.Envelope", "Init.Grind.Ring.CommSolver"];
    }
    "Init.Grind.Ring.CommSolver" {
        imports [
            "Init.Data.Ord.Basic",
            "Init.Grind.Ring.Field",
            "Init.Grind.Ordered.Ring",
            "Init.GrindInstances.Ring.Int",
            "Init.Data.Hashable",
            "Init.Data.Int.Repr",
        ];
        steps [
            exported l_Lean_Grind_CommRing_instInhabitedExpr_default,
            exported l_Lean_Grind_CommRing_instInhabitedExpr,
            exported l_Lean_Grind_CommRing_instInhabitedMon_default,
            exported l_Lean_Grind_CommRing_instInhabitedMon,
            exported l_Lean_Grind_CommRing_instInhabitedPoly_default,
            exported l_Lean_Grind_CommRing_instInhabitedPoly,
        ];
    }
    "Init.Grind.Ring.Envelope" {
        imports ["Init.Grind.Ordered.Ring", "Init.Data.AC"];
    }
    "Init.Grind.Ring.Field" {
        imports ["Init.Grind.Ring.Basic"];
    }
    "Init.Grind.Ring.FieldSolver" {
        imports ["Init.Grind.Ring.CommSolver", "Init.Grind.Ordered.Field"];
        steps [
            exported l_Lean_Grind_CommRing_instInhabitedPolyQ_default,
            exported l_Lean_Grind_CommRing_instInhabitedPolyQ,
        ];
    }
    "Init.Grind.Ring.IntSolver" {
        imports ["Init.Grind.Ring.CommSolver", "Init.Data.Int.Linear"];
    }
    "Init.Grind.Ring.OfScientific" {
        imports ["Init.Grind.Ring.Field"];
    }
    "Init.Grind.Tactics" {
        imports ["Init.Core", "Init.Grind.Interactive"];
        meta_steps [
            exported l_Lean_Parser_Tactic_grind,
            exported l_Lean_Parser_Tactic_grindTrace,
            exported l_Lean_Parser_Tactic_sym,
            exported l_Lean_Parser_Tactic_grindNorm,
            exported l_Lean_Parser_Tactic_cutsat,
            exported l_Lean_Parser_Tactic_lia,
            exported l_Lean_Parser_Tactic_grind__order,
            exported l_Lean_Parser_Tactic_grind__linarith,
            exported l_Lean_Parser_Tactic_grobner,
        ];
    }
    "Init.Grind.ToInt" {
    }
    "Init.Grind.Util" {
        imports ["Init.Coe", "Init.Grind.Tactics", "Init.NotationExtra"];
        meta ["Init.Grind.Tactics"];
    }
    "Init.GrindInstances.Ring.Int" {
        imports ["Init.Grind.Ring.Basic"];
        steps [exported l_Lean_Grind_instCommRingInt];
    }
    "Init.Meta.Defs" {
        imports ["Init.Prelude", "Init.Data.Array.Basic"];
        runtime ["Init.Prelude", "Init.Data.Array.Basic", "Init.MetaTypes"];
        meta ["Init.MetaTypes"];
        steps [
            exported l_Lean_version_major,
            exported l_Lean_version_minor,
            exported l_Lean_version_patch,
            exported l_Lean_githash,
            exported l_Lean_version_isRelease,
            exported l_Lean_version_specialDesc,
            exported l_Lean_versionStringCore,
            exported l_Lean_versionString,
            exported l_Lean_toolchain,
            exported l_Lean_idBeginEscape,
            exported l_Lean_idEndEscape,
            exported l_Lean_Syntax_decodeQuotedChar___boxed__const__1,
            exported l_Lean_Syntax_decodeQuotedChar___boxed__const__2,
            exported l_Lean_Syntax_decodeQuotedChar___boxed__const__3,
            exported l_Lean_Syntax_decodeQuotedChar___boxed__const__4,
            exported l_Lean_Syntax_decodeQuotedChar___boxed__const__5,
            exported l_Lean_Syntax_decodeQuotedChar___boxed__const__6,
            exported l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__1,
            exported l___private_Init_Meta_Defs_0__Lean_Syntax_splitNameLitAux___closed__1___boxed__const__2,
            exported l___private_Init_Meta_Defs_0__Lean_Syntax_decodeInterpStrQuotedChar___boxed__const__1,
        ];
        extern_boxed [
            l_Lean_Internal_hasLLVMBackend___boxed = lean_internal_has_llvm_backend(O) -> u8;
            l_Lean_Internal_isStage0___boxed = lean_internal_is_stage0(O) -> u8;
            l_Lean_getGithash___boxed = lean_get_githash(O) -> O;
            l_Lean_version_getIsRelease___boxed = lean_version_get_is_release(O) -> u8;
            l_Lean_version_getSpecialDesc___boxed = lean_version_get_special_desc(O) -> O;
        ];
    }
    "Init.MetaTypes" {
        imports ["Init.Core"];
        steps [
            exported l_Lean_Meta_instInhabitedTransparencyMode_default,
            exported l_Lean_Meta_instInhabitedTransparencyMode,
            exported l_Lean_Meta_instInhabitedEtaStructMode_default,
            exported l_Lean_Meta_instInhabitedEtaStructMode,
            exported l_Lean_Meta_Simp_defaultMaxSteps,
            exported l_Lean_Meta_instInhabitedOccurrences_default,
            exported l_Lean_Meta_instInhabitedOccurrences,
        ];
    }
    "Init.Notation" {
        imports ["Init.Coe"];
        meta_steps [
            exported l_Lean_Parser_Category_command,
            exported l_Lean_Parser_Category_term,
            exported l_Lean_Parser_Category_tactic,
            exported l_Lean_Parser_Category_doElem,
            exported l_Lean_Parser_Category_structInstFieldDecl,
            exported l_Lean_Parser_Category_level,
            exported l_Lean_Parser_Category_attr,
            exported l_Lean_Parser_Category_stx,
            exported l_Lean_Parser_Category_prio,
            exported l_Lean_Parser_Category_prec,
            exported l_Lean_Parser_Category_rawStx,
        ];
    }
    "Init.NotationExtra" {
        imports ["Init.Conv"];
        runtime ["Init.Conv", "Init.GetElem", "Init.Meta.Defs"];
        meta_steps [
            exported l_Lean_unbracketedExplicitBinders,
            exported l_Lean_bracketedExplicitBinders,
            exported l_Lean_explicitBinders,
            exported l_term_u2203___x2c__,
            exported l_termExists___x2c__,
            exported l_term_u03a3___x2c__,
            exported l_term_u03a3_x27___x2c__,
            exported l_term___xd7____1,
            exported l_term___xd7_x27____1,
        ];
    }
    "Init.Omega" {
        imports [
            "Init.Omega.Int",
            "Init.Omega.IntList",
            "Init.Omega.LinearCombo",
            "Init.Omega.Constraint",
            "Init.Omega.Logic",
            "Init.Data.Nat.Order",
        ];
    }
    "Init.Omega.Coeffs" {
        imports ["Init.Omega.IntList"];
    }
    "Init.Omega.Constraint" {
        imports ["Init.Omega.Coeffs", "Init.Omega.Int"];
        steps [exported l_Lean_Omega_Constraint_impossible];
    }
    "Init.Omega.Int" {
        imports [
            "Init.Data.Fin.Basic",
            "Init.Data.Int.DivMod.Basic",
            "Init.Data.Int.Lemmas",
            "Init.Data.Int.Order",
        ];
    }
    "Init.Omega.IntList" {
        imports ["Init.Data.Int.DivMod.Bootstrap"];
    }
    "Init.Omega.LinearCombo" {
        imports ["Init.Omega.Coeffs"];
        steps [exported l_Lean_Omega_LinearCombo_instInhabited];
    }
    "Init.Omega.Logic" {
        imports ["Init.Grind.Tactics", "Init.NotationExtra"];
    }
    "Init.Prelude" {
        steps [
            exported l_Unit_unit,
            exported l_instInhabitedSort,
            exported l_instInhabitedBool_default,
            exported l_instInhabitedBool,
            exported l_instInhabitedNonemptyType,
            exported l_instInhabitedNat,
            exported l_instLENat,
            exported l_instLTNat,
            exported l_System_Platform_numBits,
            exported l_UInt8_size,
            exported l_instInhabitedUInt8,
            exported l_instLTUInt8,
            exported l_instLEUInt8,
            exported l_UInt16_size,
            exported l_instInhabitedUInt16,
            exported l_UInt32_size,
            exported l_instInhabitedUInt32,
            exported l_instLTUInt32,
            exported l_instLEUInt32,
            exported l_UInt64_size,
            exported l_instInhabitedUInt64,
            exported l_USize_size,
            exported l_instInhabitedUSize,
            exported l_ByteArray_empty,
            exported l_instInhabitedRaw,
            exported l_Lean_Name_anonymous___override,
            exported l_Lean_instInhabitedName,
            exported l_Lean_defaultMaxRecDepth,
            exported l_Lean_instInhabitedSourceInfo,
            exported l_Lean_instInhabitedSyntax,
            exported l_Lean_reservedMacroScope,
            exported l_Lean_firstFrontendMacroScope,
            exported l_Lean_Macro_MethodsRefPointed,
        ];
        extern_boxed [
            l_Array_emptyWithCapacity___boxed = lean_mk_empty_array_with_capacity(void, O borrowed) -> O;
            l_Array_mkEmpty___boxed = lean_mk_empty_array_with_capacity(void, O borrowed) -> O;
            l_Array_mk___boxed = lean_array_mk(void, O) -> O;
            l_Array_push___boxed = lean_array_push(void, O, O) -> O;
            l_Array_toList___boxed = lean_array_to_list(void, O) -> O;
            l_ByteArray_data___boxed = lean_byte_array_data(O) -> O;
            l_ByteArray_emptyWithCapacity___boxed = lean_mk_empty_byte_array(O borrowed) -> O;
            l_ByteArray_getAsNat_x21___boxed = lean_byte_array_get_as_nat(O borrowed, O borrowed) -> O;
            l_ByteArray_mk___boxed = lean_byte_array_mk(O) -> O;
            l_ByteArray_push___boxed = lean_byte_array_push(O, u8) -> O;
            l_ByteArray_size___boxed = lean_byte_array_size(O borrowed) -> O;
            l_Char_ofNatAux___boxed = lean_uint32_of_nat(O borrowed, void) -> u32;
            l_Lean_Name_beq___boxed = lean_name_eq(O borrowed, O borrowed) -> u8;
            l_Nat_add___boxed = lean_nat_add(O borrowed, O borrowed) -> O;
            l_Nat_beq___boxed = lean_nat_dec_eq(O borrowed, O borrowed) -> u8;
            l_Nat_ble___boxed = lean_nat_dec_le(O borrowed, O borrowed) -> u8;
            l_Nat_decEq___boxed = lean_nat_dec_eq(O borrowed, O borrowed) -> u8;
            l_Nat_decLe___boxed = lean_nat_dec_le(O borrowed, O borrowed) -> u8;
            l_Nat_decLt___boxed = lean_nat_dec_lt(O borrowed, O borrowed) -> u8;
            l_Nat_div___boxed = lean_nat_div(O borrowed, O borrowed) -> O;
            l_Nat_mod___boxed = lean_nat_mod(O borrowed, O borrowed) -> O;
            l_Nat_mul___boxed = lean_nat_mul(O borrowed, O borrowed) -> O;
            l_Nat_pow___boxed = lean_nat_pow(O borrowed, O borrowed) -> O;
            l_Nat_pred___boxed = lean_nat_pred(O borrowed) -> O;
            l_Nat_sub___boxed = lean_nat_sub(O borrowed, O borrowed) -> O;
            l_String_decEq___boxed = lean_string_dec_eq(O borrowed, O borrowed) -> u8;
            l_String_hash___boxed = lean_string_hash(O borrowed) -> u64;
            l_String_ofByteArray___boxed = lean_string_from_utf8_unchecked(O, void) -> O;
            l_String_ofList___boxed = lean_string_mk(O) -> O;
            l_String_toByteArray___boxed = lean_string_to_utf8(O) -> O;
            l_String_utf8ByteSize___boxed = lean_string_utf8_byte_size(O borrowed) -> O;
            l_System_Platform_getNumBits___boxed = lean_system_platform_nbits(O) -> O;
            l_UInt16_decEq___boxed = lean_uint16_dec_eq(u16, u16) -> u8;
            l_UInt16_ofBitVec___boxed = lean_uint16_of_nat_mk(O) -> u16;
            l_UInt16_ofNatLT___boxed = lean_uint16_of_nat(O borrowed, void) -> u16;
            l_UInt16_toBitVec___boxed = lean_uint16_to_nat(u16) -> O;
            l_UInt32_decEq___boxed = lean_uint32_dec_eq(u32, u32) -> u8;
            l_UInt32_decLe___boxed = lean_uint32_dec_le(u32, u32) -> u8;
            l_UInt32_decLt___boxed = lean_uint32_dec_lt(u32, u32) -> u8;
            l_UInt32_ofBitVec___boxed = lean_uint32_of_nat_mk(O) -> u32;
            l_UInt32_ofNatLT___boxed = lean_uint32_of_nat(O borrowed, void) -> u32;
            l_UInt32_toBitVec___boxed = lean_uint32_to_nat(u32) -> O;
            l_UInt32_toNat___boxed = lean_uint32_to_nat(u32) -> O;
            l_UInt64_decEq___boxed = lean_uint64_dec_eq(u64, u64) -> u8;
            l_UInt64_ofBitVec___boxed = lean_uint64_of_nat_mk(O) -> u64;
            l_UInt64_ofNatLT___boxed = lean_uint64_of_nat(O borrowed, void) -> u64;
            l_UInt64_toBitVec___boxed = lean_uint64_to_nat(u64) -> O;
            l_UInt8_decEq___boxed = lean_uint8_dec_eq(u8, u8) -> u8;
            l_UInt8_decLe___boxed = lean_uint8_dec_le(u8, u8) -> u8;
            l_UInt8_decLt___boxed = lean_uint8_dec_lt(u8, u8) -> u8;
            l_UInt8_ofBitVec___boxed = lean_uint8_of_nat_mk(O) -> u8;
            l_UInt8_ofNatLT___boxed = lean_uint8_of_nat(O borrowed, void) -> u8;
            l_UInt8_ofNat___boxed = lean_uint8_of_nat(O borrowed) -> u8;
            l_UInt8_toBitVec___boxed = lean_uint8_to_nat(u8) -> O;
            l_USize_decEq___boxed = lean_usize_dec_eq(usize, usize) -> u8;
            l_USize_ofBitVec___boxed = lean_usize_of_nat_mk(O) -> usize;
            l_USize_ofNatLT___boxed = lean_usize_of_nat(O borrowed, void) -> usize;
            l_USize_toBitVec___boxed = lean_usize_to_nat(usize) -> O;
            l_getObjTagNat___boxed = lean_obj_tag_nat(void, O borrowed) -> O;
            l_isScalarObj___boxed = lean_is_scalar(void, O borrowed) -> u8;
            l_mixHash32___boxed = lean_uint32_mix_hash(u32, u32) -> u32;
            l_mixHash___boxed = lean_uint64_mix_hash(u64, u64) -> u64;
            l_panicCore___boxed = lean_panic_fn_borrowed(void, O borrowed, O) -> O;
            l_sorryAx___boxed = lean_sorry(void, u8) -> O;
        ];
    }
    "Init.ShareCommon" {
        imports ["Init.Data.UInt.Basic"];
        steps [exported l_ShareCommon_Internal_StateFactoryPointed];
        extern_boxed [
            l_ShareCommon_State_shareCommon___boxed = lean_state_sharecommon(void, O borrowed, O, O) -> O;
            l_ShareCommon_shareCommon___boxed = lean_sharecommon_quick(void, O borrowed) -> O;
        ];
    }
    "Init.Simproc" {
        imports ["Init.Data.ToString.Name"];
        runtime ["Init.Tactics", "Init.Meta.Defs"];
        meta ["Init.Data.ToString.Name"];
        meta_steps [
            exported l_Lean_Parser_command____Simproc_____x5b___x5d___x28___x29_x3a_x3d__,
            exported l_Lean_Parser_command____Dsimproc_____x5b___x5d___x28___x29_x3a_x3d__,
            exported l_Lean_Parser_command____Builtin__simproc_____x5b___x5d___x28___x29_x3a_x3d__,
            exported l_Lean_Parser_command____Builtin__dsimproc_____x5b___x5d___x28___x29_x3a_x3d__,
            exported l_Lean_Parser_Attr_simprocAttr,
            exported l_Lean_Parser_Attr_sevalprocAttr,
            exported l_Lean_Parser_Attr_simprocBuiltinAttr,
            exported l_Lean_Parser_Attr_sevalprocBuiltinAttr,
        ];
    }
    "Init.Syntax" {
        imports ["Init.Prelude", "Init.Data.Array.Set"];
    }
    "Init.System.CancelToken" {
        imports ["Init.System.Promise"];
    }
    "Init.System.FilePath" {
        imports ["Init.Data.String.Modify", "Init.Data.String.Search", "Init.Data.String.Length"];
        steps [
            exported l_System_FilePath_pathSeparator,
            exported l_System_FilePath_pathSeparators___closed__0___boxed__const__1,
            exported l_System_FilePath_pathSeparators___closed__1___boxed__const__1,
            exported l_System_FilePath_pathSeparators,
            exported l_System_FilePath_extSeparator,
            exported l_System_FilePath_exeExtension,
            exported l_System_FilePath_isAbsolute___closed__0___boxed__const__1,
            exported l_System_SearchPath_separator,
        ];
    }
    "Init.System.IO" {
        imports [
            "Init.Control.Except",
            "Init.Control.Option",
            "Init.System.IOError",
            "Init.System.FilePath",
            "Init.Data.String.TakeDrop",
        ];
        steps [
            exported l_IO_RealWorld_nonemptyType,
            exported l_IO_instInhabitedTaskState_default,
            exported l_IO_instInhabitedTaskState,
            exported l_IO_instLTTaskState,
            exported l_IO_instLETaskState,
            exported l_IO_FS_instInhabitedSystemTime_default,
            exported l_IO_FS_instInhabitedSystemTime,
            exported l_IO_FS_instLTSystemTime,
            exported l_IO_FS_instLESystemTime,
        ];
        meta_steps [exported l_IO_waitAny___auto__1, exported l_IO_waitAny_x27___auto__1];
        extern_boxed [
            l_BaseIO_asTask___boxed = lean_io_as_task(void, O, O, void) -> O;
            l_BaseIO_bindTask___boxed = lean_io_bind_task(void, void, O, O, O, u8, void) -> O;
            l_BaseIO_mapTask___boxed = lean_io_map_task(void, void, O, O, O, u8, void) -> O;
            l_IO_FS_Handle_flush___boxed = lean_io_prim_handle_flush(O borrowed, void) -> O;
            l_IO_FS_Handle_getLine___boxed = lean_io_prim_handle_get_line(O borrowed, void) -> O;
            l_IO_FS_Handle_isTty___boxed = lean_io_prim_handle_is_tty(O borrowed, void) -> u8;
            l_IO_FS_Handle_lock___boxed = lean_io_prim_handle_lock(O borrowed, u8, void) -> O;
            l_IO_FS_Handle_mk___boxed = lean_io_prim_handle_mk(O borrowed, u8, void) -> O;
            l_IO_FS_Handle_putStr___boxed = lean_io_prim_handle_put_str(O borrowed, O borrowed, void) -> O;
            l_IO_FS_Handle_read___boxed = lean_io_prim_handle_read(O borrowed, usize, void) -> O;
            l_IO_FS_Handle_rewind___boxed = lean_io_prim_handle_rewind(O borrowed, void) -> O;
            l_IO_FS_Handle_truncate___boxed = lean_io_prim_handle_truncate(O borrowed, void) -> O;
            l_IO_FS_Handle_tryLock___boxed = lean_io_prim_handle_try_lock(O borrowed, u8, void) -> O;
            l_IO_FS_Handle_unlock___boxed = lean_io_prim_handle_unlock(O borrowed, void) -> O;
            l_IO_FS_Handle_write___boxed = lean_io_prim_handle_write(O borrowed, O borrowed, void) -> O;
            l_IO_FS_createDir___boxed = lean_io_create_dir(O borrowed, void) -> O;
            l_IO_FS_createTempDir___boxed = lean_io_create_tempdir(void) -> O;
            l_IO_FS_createTempFile___boxed = lean_io_create_tempfile(void) -> O;
            l_IO_FS_hardLink___boxed = lean_io_hard_link(O borrowed, O borrowed, void) -> O;
            l_IO_FS_realPath___boxed = lean_io_realpath(O, void) -> O;
            l_IO_FS_removeDir___boxed = lean_io_remove_dir(O borrowed, void) -> O;
            l_IO_FS_removeFile___boxed = lean_io_remove_file(O borrowed, void) -> O;
            l_IO_FS_renameIfNew___boxed = lean_io_rename_if_new(O borrowed, O borrowed, void) -> O;
            l_IO_FS_rename___boxed = lean_io_rename(O borrowed, O borrowed, void) -> O;
            l_IO_Prim_setAccessRights___boxed = lean_chmod(O borrowed, u32, void) -> O;
            l_IO_Process_Child_kill___boxed = lean_io_process_child_kill(O borrowed, O borrowed, u8, void) -> O;
            l_IO_Process_Child_pid___boxed = lean_io_process_child_pid(O borrowed, O borrowed) -> u32;
            l_IO_Process_Child_takeStdin___boxed = lean_io_process_child_take_stdin(O borrowed, O, void) -> O;
            l_IO_Process_Child_tryWait___boxed = lean_io_process_child_try_wait(O borrowed, O borrowed, void) -> O;
            l_IO_Process_Child_wait___boxed = lean_io_process_child_wait(O borrowed, O borrowed, void) -> O;
            l_IO_Process_exit___boxed = lean_io_exit(void, u8, u32, void) -> O;
            l_IO_Process_forceExit___boxed = lean_io_force_exit(void, u8, void) -> O;
            l_IO_Process_getCurrentDir___boxed = lean_io_process_get_current_dir(void) -> O;
            l_IO_Process_getPID___boxed = lean_io_process_get_pid(void) -> u32;
            l_IO_Process_setCurrentDir___boxed = lean_io_process_set_current_dir(O borrowed, void) -> O;
            l_IO_Process_spawn___boxed = lean_io_process_spawn(O, void) -> O;
            l_IO_appPath___boxed = lean_io_app_path(void) -> O;
            l_IO_cancel___boxed = lean_io_cancel(void, O borrowed, void) -> O;
            l_IO_checkCanceled___boxed = lean_io_check_canceled(void) -> u8;
            l_IO_currentDir___boxed = lean_io_current_dir(void) -> O;
            l_IO_getEnv___boxed = lean_io_getenv(O borrowed, void) -> O;
            l_IO_getNumHeartbeats___boxed = lean_io_get_num_heartbeats(void) -> O;
            l_IO_getRandomBytes___boxed = lean_io_get_random_bytes(usize, void) -> O;
            l_IO_getStderr___boxed = lean_get_stderr(void) -> O;
            l_IO_getStdin___boxed = lean_get_stdin(void) -> O;
            l_IO_getStdout___boxed = lean_get_stdout(void) -> O;
            l_IO_getTID___boxed = lean_io_get_tid(void) -> u64;
            l_IO_getTaskState___boxed = lean_io_get_task_state(void, O borrowed, void) -> u8;
            l_IO_initializing___boxed = lean_io_initializing(void) -> u8;
            l_IO_monoMsNow___boxed = lean_io_mono_ms_now(void) -> O;
            l_IO_monoNanosNow___boxed = lean_io_mono_nanos_now(void) -> O;
            l_IO_setNumHeartbeats___boxed = lean_io_set_heartbeats(O, void) -> O;
            l_IO_setStderr___boxed = lean_get_set_stderr(O, void) -> O;
            l_IO_setStdin___boxed = lean_get_set_stdin(O, void) -> O;
            l_IO_setStdout___boxed = lean_get_set_stdout(O, void) -> O;
            l_IO_waitAny___boxed = lean_io_wait_any(void, O borrowed, void, void) -> O;
            l_IO_wait___boxed = lean_io_wait(void, O, void) -> O;
            l_Runtime_deepCopy___boxed = lean_runtime_deep_copy(void, O borrowed, void) -> O;
            l_Runtime_forget___boxed = lean_runtime_forget(void, O, void) -> O;
            l_Runtime_hold___boxed = lean_runtime_hold(void, O borrowed, void) -> O;
            l_Runtime_markMultiThreaded___boxed = lean_runtime_mark_multi_threaded(void, O, void) -> O;
            l_Runtime_markPersistent___boxed = lean_runtime_mark_persistent(void, O, void) -> O;
            l_Runtime_releaseFreeMemory___boxed = lean_runtime_release_free_memory(void) -> O;
            l_System_FilePath_metadata___boxed = lean_io_metadata(O borrowed, void) -> O;
            l_System_FilePath_readDir___boxed = lean_io_read_dir(O borrowed, void) -> O;
            l_System_FilePath_symlinkMetadata___boxed = lean_io_symlink_metadata(O borrowed, void) -> O;
            l_allocprof___boxed = lean_io_allocprof(void, O borrowed, O, void) -> O;
            l_timeit___boxed = lean_io_timeit(void, O borrowed, O, void) -> O;
        ];
    }
    "Init.System.IOError" {
        imports ["Init.Data.ToString.Basic", "Init.Data.String.Modify"];
    }
    "Init.System.Platform" {
        imports ["Init.Data.Nat.Div.Basic", "Init.Data.String.Bootstrap"];
        steps [
            exported l_System_Platform_isWindows,
            exported l_System_Platform_isOSX,
            exported l_System_Platform_isLinux,
            exported l_System_Platform_isEmscripten,
            exported l_System_Platform_target,
        ];
        extern_boxed [
            l_System_Platform_Internal_getHardwareConcurrency___boxed = lean_internal_get_hardware_concurrency(O) -> u32;
            l_System_Platform_getIsEmscripten___boxed = lean_system_platform_emscripten(O) -> u8;
            l_System_Platform_getIsLinux___boxed = lean_system_platform_linux(O) -> u8;
            l_System_Platform_getIsOSX___boxed = lean_system_platform_osx(O) -> u8;
            l_System_Platform_getIsWindows___boxed = lean_system_platform_windows(O) -> u8;
            l_System_Platform_getTarget___boxed = lean_system_platform_target(O) -> O;
        ];
    }
    "Init.System.Promise" {
        imports ["Init.System.IO"];
        steps [exported l___private_Init_System_Promise_0__IO_PromisePointed];
        extern_boxed [
            l_IO_Promise_new___boxed = lean_io_promise_new(void, void, void) -> O;
            l_IO_Promise_resolve___boxed = lean_io_promise_resolve(void, O, O borrowed, void) -> O;
            l_IO_Promise_result_x3f___boxed = lean_io_promise_result_opt(void, O borrowed) -> O;
        ];
    }
    "Init.System.ST" {
        imports ["Init.Control.Except", "Init.NotationExtra"];
        steps [exported l_ST_RefPointed];
        extern_boxed [
            l_ST_Prim_Ref_get___boxed = lean_st_ref_get(void, void, O borrowed, void) -> O;
            l_ST_Prim_Ref_ptrEq___boxed = lean_st_ref_ptr_eq(void, void, O borrowed, O borrowed, void) -> u8;
            l_ST_Prim_Ref_put___boxed = lean_st_ref_put(void, void, O borrowed, O, void) -> O;
            l_ST_Prim_Ref_swap___boxed = lean_st_ref_swap(void, void, O borrowed, O, void) -> O;
            l_ST_Prim_Ref_take___boxed = lean_st_ref_take(void, void, O borrowed, void) -> O;
            l_ST_Prim_mkRef___boxed = lean_st_mk_ref(void, void, O, void) -> O;
        ];
    }
    "Init.System.Uri" {
        imports ["Init.System.FilePath", "Init.Data.String.TakeDrop"];
        steps [
            exported l_System_Uri_UriEscape_zero,
            exported l_System_Uri_UriEscape_nine,
            exported l_System_Uri_UriEscape_lettera,
            exported l_System_Uri_UriEscape_letterf,
            exported l_System_Uri_UriEscape_letterA,
            exported l_System_Uri_UriEscape_letterF,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__0___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__1___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__2___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__3___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__4___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__5___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__6___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__7___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__8___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__9___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__10___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__11___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__12___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__13___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__14___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__15___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__16___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__17___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars___closed__18___boxed__const__1,
            exported l_System_Uri_UriEscape_rfc3986ReservedChars,
        ];
    }
    "Init.Tactics" {
        imports ["Init.Notation"];
        meta_steps [
            exported l_Lean_Parser_Tactic_clearValueHyp,
            exported l_Lean_Parser_Tactic_clearValueArg,
            exported l_Lean_Parser_Tactic_clearValue,
            exported l_Lean_Parser_Tactic_case,
            exported l_Lean_Parser_Tactic_case_x27,
            exported l_Lean_Parser_Tactic_tacticNext___x3d_x3e__,
            exported l_Lean_Parser_Tactic_elimTarget,
            exported l_Lean_Parser_Tactic_induction,
            exported l_Lean_Parser_Tactic_cases,
            exported l_Lean_Parser_Tactic_renameI,
            exported l_Lean_Parser_Tactic_tacDepIfThenElse,
        ];
    }
    "Init.TacticsExtra" {
        imports ["Init.Meta"];
        runtime ["Init.Tactics", "Init.Data.Array.Basic"];
        meta ["Init.Meta"];
        meta_steps [exported l_Lean_Parser_Tactic_tacticRw__mod__cast______];
    }
    "Init.Task" {
        imports ["Init.Core", "Init.Data.List.Basic", "Init.Data.Nat.Bitwise.Basic"];
    }
    "Init.Try" {
        imports ["Init.Tactics"];
        meta_steps [
            exported l_Lean_Parser_Tactic_tryTrace,
            exported l_Lean_Parser_Tactic_tryTraceWith,
        ];
    }
    "Init.Util" {
        imports ["Init.Data.ToString.Basic"];
        extern_boxed [
            l_dbgSleep___boxed = lean_dbg_sleep(void, u32, O) -> O;
            l_dbgStackTrace___boxed = lean_dbg_stack_trace(void, O) -> O;
            l_dbgTraceIfShared___boxed = lean_dbg_trace_if_shared(void, O borrowed, O) -> O;
            l_dbgTrace___boxed = lean_dbg_trace(void, O, O) -> O;
            l_isExclusiveUnsafe___boxed = lean_is_exclusive_obj(void, O borrowed) -> u8;
            l_ptrAddrUnsafe___boxed = lean_ptr_addr(void, O borrowed) -> usize;
        ];
    }
    "Init.WFExtrinsicFix" {
        imports ["Init.WF", "Init.NotationExtra", "Init.RCases"];
    }
    "Std" {
        imports [
            "Std.Data.DHashMap.Basic",
            "Init.Data.Ord.Basic",
            "Init.Data.Ord.Array",
            "Init.WFExtrinsicFix",
            "Init.Data.Range.Basic",
            "Init.Data.Array.Subarray",
            "Std.Data.DHashMap.Internal.RawLemmas",
            "Init.Data.Vector.Basic",
            "Init.Internal.Order.Basic",
            "Std.Data.Iterators.Consumers.Monadic.Set",
            "Std.Data.Iterators.Consumers.Set",
            "Std.Data.HashMap.Raw",
            "Std.Data.TreeMap.Raw.Basic",
            "Std.Data.TreeSet.Raw.Basic",
            "Std.Data.DHashMap.RawLemmas",
            "Std.Data.HashSet.Raw",
            "Init.Data.Array.Subarray.Split",
            "Std.Data.DTreeMap.Slice",
            "Std.Data.TreeMap.Slice",
            "Std.Data.TreeSet.Slice",
            "Std.Tactic.Do",
            "Std.Sync.Basic",
            "Std.Sync.Channel",
            "Std.Sync.RecursiveMutex",
            "Std.Sync.SharedMutex",
            "Std.Sync.Broadcast",
            "Std.Sync.CancellationToken",
            "Std.Sync.CancellationContext",
            "Std.Time",
            "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic",
            "Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Substructure",
            "Init.Simproc",
            "Std.Tactic.BVDecide.LRAT.Internal.Checker",
            "Std.Tactic.BVDecide.LRAT.Parser",
            "Std.Tactic.BVDecide.Reflect",
            "Std.Tactic.BVDecide.EPR.BitVec",
            "Std.Async.ContextAsync",
            "Std.Async.TCP",
            "Std.Async.Process",
            "Std.Async.System",
            "Init.Data.Array.QSort.Basic",
            "Init.Data.Array.InsertionSort",
            "Init.Data.Array.BasicAux",
            "Init.Data.Array.Sort.Basic",
            "Init.Data.List.Sort.Basic",
            "Std.Http.Data.Method",
            "Std.Http.Data.Request",
            "Std.Http.Data.Response",
            "Std.Http.Data.Chunk",
            "Std.Http.Data.Body.Any",
            "Std.Http.Data.Body.Empty",
            "Std.Http.Protocol.H1.Parser",
            "Std.Http.Protocol.H1.Reader",
            "Std.Http.Protocol.H1.Writer",
            "Std.Http.Protocol.H1.Redirect",
            "Std.Http.Protocol.H1.Rules",
            "Std.Http.Protocol.H1.Encode",
            "Std.Http.Server.Handler",
            "Std.Http.Test.Helpers",
            "Std.Internal.Order.Heyting",
            "Std.Internal.Order.FrameClosure",
            "Std.WP.Triple.Basic",
            "Std.WP.Monad.Instances",
        ];
        runtime [
            "Std.Data.DHashMap.Basic",
            "Init.Data.Ord.Basic",
            "Init.Data.Ord.Array",
            "Init.WFExtrinsicFix",
            "Init.Data.Range.Basic",
            "Init.Data.Array.Subarray",
            "Std.Data.DHashMap.Internal.RawLemmas",
            "Init.Data.Vector.Basic",
            "Init.Internal.Order.Basic",
            "Std.Data.Iterators.Consumers.Monadic.Set",
            "Std.Data.Iterators.Consumers.Set",
            "Std.Data.HashMap.Raw",
            "Std.Data.TreeMap.Raw.Basic",
            "Std.Data.TreeSet.Raw.Basic",
            "Std.Data.DHashMap.RawLemmas",
            "Std.Data.HashSet.Raw",
            "Init.Data.Array.Subarray.Split",
            "Std.Data.DTreeMap.Slice",
            "Std.Data.TreeMap.Slice",
            "Std.Data.TreeSet.Slice",
            "Std.Tactic.Do",
            "Std.Sync.Basic",
            "Std.Sync.Channel",
            "Std.Sync.RecursiveMutex",
            "Std.Sync.SharedMutex",
            "Std.Sync.Broadcast",
            "Std.Sync.CancellationToken",
            "Std.Sync.CancellationContext",
            "Std.Time",
            "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic",
            "Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Substructure",
            "Init.Simproc",
            "Init.Data.ToString.Name",
            "Std.Tactic.BVDecide.LRAT.Internal.Checker",
            "Std.Tactic.BVDecide.LRAT.Parser",
            "Std.Tactic.BVDecide.Reflect",
            "Std.Tactic.BVDecide.EPR.BitVec",
            "Std.Async.ContextAsync",
            "Std.Async.TCP",
            "Std.Async.Process",
            "Std.Async.System",
            "Init.Data.Array.QSort.Basic",
            "Init.Data.Array.InsertionSort",
            "Init.Data.Array.BasicAux",
            "Init.Data.Array.Sort.Basic",
            "Init.Data.List.Sort.Basic",
            "Std.Http.Data.Method",
            "Std.Http.Data.Request",
            "Std.Http.Data.Response",
            "Std.Http.Data.Chunk",
            "Std.Http.Data.Body.Any",
            "Std.Http.Data.Body.Empty",
            "Std.Http.Protocol.H1.Parser",
            "Std.Http.Protocol.H1.Reader",
            "Std.Http.Protocol.H1.Writer",
            "Std.Http.Protocol.H1.Redirect",
            "Std.Http.Protocol.H1.Rules",
            "Std.Http.Protocol.H1.Encode",
            "Std.Http.Server.Handler",
            "Std.Http.Test.Helpers",
            "Std.Internal.Order.Heyting",
            "Std.Internal.Order.FrameClosure",
            "Std.WP.Triple.Basic",
            "Std.WP.Monad.Instances",
        ];
    }
    "Std.Data.DHashMap.Basic" {
        imports ["Std.Data.DHashMap.Raw"];
    }
    "Std.Data.DHashMap.Internal.AssocList.Basic" {
        imports ["Init.NotationExtra"];
    }
    "Std.Data.DHashMap.Internal.Defs" {
        imports [
            "Init.Data.Array.Lemmas",
            "Std.Data.DHashMap.Internal.AssocList.Basic",
            "Init.Data.UInt.Bitwise",
            "Init.Data.Nat.Power2.Basic",
            "Init.Data.Nat.Power2.Lemmas",
        ];
    }
    "Std.Data.DHashMap.Raw" {
        imports ["Init.Core", "Std.Data.DHashMap.Internal.Defs"];
    }
    "Std.Data.DHashMap.RawLemmas" {
        imports ["Std.Data.DHashMap.Basic", "Std.Data.DHashMap.Internal.RawLemmas"];
    }
    "Std.Data.DTreeMap.Basic" {
        imports ["Std.Data.DTreeMap.Internal.Operations"];
        meta_steps [
            exported l_Std_DTreeMap___auto__1,
            exported l_Std_DTreeMap_ofList___auto__1,
            exported l_Std_DTreeMap_ofArray___auto__1,
            exported l_Std_DTreeMap_Const_ofList___auto__1,
            exported l_Std_DTreeMap_Const_ofArray___auto__1,
            exported l_Std_DTreeMap_Const_unitOfList___auto__1,
            exported l_Std_DTreeMap_Const_unitOfArray___auto__1,
        ];
    }
    "Std.Data.DTreeMap.Internal.Balancing" {
        imports ["Init.Data.Ord.Basic", "Init.Data.AC", "Std.Data.DTreeMap.Internal.Def"];
    }
    "Std.Data.DTreeMap.Internal.Def" {
        imports ["Init.Data.SInt.Basic"];
        steps [exported l_Std_DTreeMap_Internal_delta, exported l_Std_DTreeMap_Internal_ratio];
    }
    "Std.Data.DTreeMap.Internal.Operations" {
        imports ["Std.Data.DTreeMap.Internal.Balancing", "Std.Data.DTreeMap.Internal.Queries"];
    }
    "Std.Data.DTreeMap.Internal.Queries" {
        imports [
            "Init.Data.Nat.Compare",
            "Init.Data.AC",
            "Std.Data.DTreeMap.Internal.Def",
            "Init.Data.Ord.Array",
        ];
    }
    "Std.Data.DTreeMap.Lemmas" {
        imports ["Std.Data.DTreeMap.Internal.Lemmas", "Std.Data.DTreeMap.Raw.Basic"];
        meta_steps [exported l_Std_DTreeMap_isSetoid___auto__1];
    }
    "Std.Data.DTreeMap.Raw.Basic" {
        imports ["Std.Data.DTreeMap.Basic"];
        meta_steps [
            exported l_Std_DTreeMap_Raw___auto__1,
            exported l_Std_DTreeMap_Raw_ofList___auto__1,
            exported l_Std_DTreeMap_Raw_ofArray___auto__1,
            exported l_Std_DTreeMap_Raw_Const_ofList___auto__1,
            exported l_Std_DTreeMap_Raw_Const_unitOfList___auto__1,
            exported l_Std_DTreeMap_Raw_Const_ofArray___auto__1,
            exported l_Std_DTreeMap_Raw_Const_unitOfArray___auto__1,
        ];
    }
    "Std.Data.DTreeMap.Raw.Slice" {
        imports [
            "Init.Data.Slice.Basic",
            "Init.NotationExtra",
            "Init.RCases",
            "Init.Control.Lawful.Basic",
            "Init.Control.StateRef",
            "Init.WFExtrinsicFix",
            "Init.Data.List.Control",
            "Init.Data.List.BasicAux",
            "Init.BinderPredicates",
            "Init.Grind.Annotated",
            "Init.TacticsExtra",
            "Init.Data.Array.Lemmas",
            "Init.Data.Array.Subarray",
            "Init.Data.ToString.Extra",
            "Init.Data.Range.Basic",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.Array.Subarray.Split",
            "Std.Data.DTreeMap.Internal.Lemmas",
            "Std.Data.DTreeMap.Raw.Basic",
        ];
        meta_steps [
            exported l_Std_DTreeMap_Raw_instSliceableRiiSlice___auto__1,
            exported l_Std_DTreeMap_Raw_toList__rii___auto__1,
            exported l_Std_DTreeMap_Raw_instSliceableRicSlice___auto__1,
            exported l_Std_DTreeMap_Raw_toList__ric___auto__1,
            exported l_Std_DTreeMap_Raw_instSliceableRioSlice___auto__1,
            exported l_Std_DTreeMap_Raw_toList__rio___auto__1,
            exported l_Std_DTreeMap_Raw_instSliceableRciSlice___auto__1,
            exported l_Std_DTreeMap_Raw_toList__rci___auto__1,
            exported l_Std_DTreeMap_Raw_instSliceableRcoSlice___auto__1,
            exported l_Std_DTreeMap_Raw_toList__rco___auto__1,
            exported l_Std_DTreeMap_Raw_instSliceableRccSlice___auto__1,
            exported l_Std_DTreeMap_Raw_toList__rcc___auto__1,
            exported l_Std_DTreeMap_Raw_instSliceableRoiSlice___auto__1,
            exported l_Std_DTreeMap_Raw_toList__roi___auto__1,
            exported l_Std_DTreeMap_Raw_instSliceableRocSlice___auto__1,
            exported l_Std_DTreeMap_Raw_toList__roc___auto__1,
            exported l_Std_DTreeMap_Raw_instSliceableRooSlice___auto__1,
            exported l_Std_DTreeMap_Raw_toList__roo___auto__1,
        ];
    }
    "Std.Data.DTreeMap.Slice" {
        imports ["Std.Data.DTreeMap.Raw.Slice"];
        meta_steps [
            exported l_Std_DTreeMap_instSliceableRiiSlice___auto__1,
            exported l_Std_DTreeMap_toList__rii___auto__1,
            exported l_Std_DTreeMap_instSliceableRicSlice___auto__1,
            exported l_Std_DTreeMap_toList__ric___auto__1,
            exported l_Std_DTreeMap_instSliceableRioSlice___auto__1,
            exported l_Std_DTreeMap_toList__rio___auto__1,
            exported l_Std_DTreeMap_instSliceableRciSlice___auto__1,
            exported l_Std_DTreeMap_toList__rci___auto__1,
            exported l_Std_DTreeMap_instSliceableRcoSlice___auto__1,
            exported l_Std_DTreeMap_toList__rco___auto__1,
            exported l_Std_DTreeMap_instSliceableRccSlice___auto__1,
            exported l_Std_DTreeMap_toList__rcc___auto__1,
            exported l_Std_DTreeMap_instSliceableRoiSlice___auto__1,
            exported l_Std_DTreeMap_toList__roi___auto__1,
            exported l_Std_DTreeMap_instSliceableRocSlice___auto__1,
            exported l_Std_DTreeMap_toList__roc___auto__1,
            exported l_Std_DTreeMap_instSliceableRooSlice___auto__1,
            exported l_Std_DTreeMap_toList__roo___auto__1,
        ];
    }
    "Std.Data.ExtDTreeMap.Basic" {
        imports ["Std.Data.DTreeMap.Lemmas"];
        meta_steps [
            exported l_Std_ExtDTreeMap___auto__1,
            exported l_Std_ExtDTreeMap_ofList___auto__1,
            exported l_Std_ExtDTreeMap_ofArray___auto__1,
            exported l_Std_ExtDTreeMap_Const_ofList___auto__1,
            exported l_Std_ExtDTreeMap_Const_ofArray___auto__1,
            exported l_Std_ExtDTreeMap_Const_unitOfList___auto__1,
            exported l_Std_ExtDTreeMap_Const_unitOfArray___auto__1,
        ];
    }
    "Std.Data.ExtTreeMap.Basic" {
        imports ["Std.Data.ExtDTreeMap.Basic"];
        meta_steps [
            exported l_Std_ExtTreeMap___auto__1,
            exported l_Std_ExtTreeMap_ofList___auto__1,
            exported l_Std_ExtTreeMap_unitOfList___auto__1,
            exported l_Std_ExtTreeMap_ofArray___auto__1,
            exported l_Std_ExtTreeMap_unitOfArray___auto__1,
        ];
    }
    "Std.Data.ExtTreeSet.Basic" {
        imports ["Std.Data.ExtTreeMap.Basic"];
        meta_steps [
            exported l_Std_ExtTreeSet___auto__1,
            exported l_Std_ExtTreeSet_ofList___auto__1,
            exported l_Std_ExtTreeSet_ofArray___auto__1,
        ];
    }
    "Std.Data.HashMap.Basic" {
        imports ["Std.Data.DHashMap.Basic"];
    }
    "Std.Data.HashMap.Raw" {
        imports ["Std.Data.DHashMap.Raw"];
    }
    "Std.Data.HashSet.Basic" {
        imports ["Std.Data.HashMap.Basic"];
    }
    "Std.Data.HashSet.Raw" {
        imports ["Std.Data.HashMap.Raw"];
    }
    "Std.Data.Iterators.Consumers.Monadic.Set" {
        imports [
            "Init.NotationExtra",
            "Init.RCases",
            "Init.Control.Lawful.Basic",
            "Init.Control.StateRef",
            "Init.WFExtrinsicFix",
            "Std.Data.HashSet.Basic",
            "Std.Data.DHashMap.Internal.RawLemmas",
            "Std.Data.TreeSet.Basic",
            "Std.Data.ExtTreeSet.Basic",
        ];
        meta_steps [
            exported l_Std_IterM_toExtTreeSet___auto__1,
            exported l_Std_IterM_Total_toExtTreeSet___auto__1,
        ];
    }
    "Std.Data.Iterators.Consumers.Set" {
        imports ["Std.Data.Iterators.Consumers.Monadic.Set"];
        meta_steps [
            exported l_Std_Iter_toTreeSet___auto__1,
            exported l_Std_Iter_Total_toTreeSet___auto__1,
            exported l_Std_Iter_toExtTreeSet___auto__1,
            exported l_Std_Iter_Total_toExtTreeSet___auto__1,
        ];
    }
    "Std.Data.TreeMap.Basic" {
        imports ["Std.Data.DTreeMap.Basic"];
        meta_steps [
            exported l_Std_TreeMap___auto__1,
            exported l_Std_TreeMap_ofList___auto__1,
            exported l_Std_TreeMap_unitOfList___auto__1,
            exported l_Std_TreeMap_ofArray___auto__1,
            exported l_Std_TreeMap_unitOfArray___auto__1,
        ];
    }
    "Std.Data.TreeMap.Raw.Basic" {
        imports ["Std.Data.DTreeMap.Raw.Basic"];
        meta_steps [
            exported l_Std_TreeMap_Raw___auto__1,
            exported l_Std_TreeMap_Raw_ofList___auto__1,
            exported l_Std_TreeMap_Raw_unitOfList___auto__1,
            exported l_Std_TreeMap_Raw_ofArray___auto__1,
            exported l_Std_TreeMap_Raw_unitOfArray___auto__1,
        ];
    }
    "Std.Data.TreeMap.Raw.Slice" {
        imports ["Std.Data.DTreeMap.Raw.Slice", "Std.Data.TreeMap.Raw.Basic"];
        meta_steps [
            exported l_Std_TreeMap_Raw_instSliceableRiiSlice___auto__1,
            exported l_Std_TreeMap_Raw_toList__rii___auto__1,
            exported l_Std_TreeMap_Raw_instSliceableRicSlice___auto__1,
            exported l_Std_TreeMap_Raw_toList__ric___auto__1,
            exported l_Std_TreeMap_Raw_instSliceableRioSlice___auto__1,
            exported l_Std_TreeMap_Raw_toList__rio___auto__1,
            exported l_Std_TreeMap_Raw_instSliceableRciSlice___auto__1,
            exported l_Std_TreeMap_Raw_toList__rci___auto__1,
            exported l_Std_TreeMap_Raw_instSliceableRcoSlice___auto__1,
            exported l_Std_TreeMap_Raw_toList__rco___auto__1,
            exported l_Std_TreeMap_Raw_instSliceableRccSlice___auto__1,
            exported l_Std_TreeMap_Raw_toList__rcc___auto__1,
            exported l_Std_TreeMap_Raw_instSliceableRoiSlice___auto__1,
            exported l_Std_TreeMap_Raw_toList__roi___auto__1,
            exported l_Std_TreeMap_Raw_instSliceableRocSlice___auto__1,
            exported l_Std_TreeMap_Raw_toList__roc___auto__1,
            exported l_Std_TreeMap_Raw_instSliceableRooSlice___auto__1,
            exported l_Std_TreeMap_Raw_toList__roo___auto__1,
        ];
    }
    "Std.Data.TreeMap.Slice" {
        imports ["Std.Data.TreeMap.Raw.Slice", "Std.Data.TreeMap.Basic"];
        meta_steps [
            exported l_Std_TreeMap_instSliceableRiiSlice___auto__1,
            exported l_Std_TreeMap_toList__rii___auto__1,
            exported l_Std_TreeMap_instSliceableRicSlice___auto__1,
            exported l_Std_TreeMap_toList__ric___auto__1,
            exported l_Std_TreeMap_instSliceableRioSlice___auto__1,
            exported l_Std_TreeMap_toList__rio___auto__1,
            exported l_Std_TreeMap_instSliceableRciSlice___auto__1,
            exported l_Std_TreeMap_toList__rci___auto__1,
            exported l_Std_TreeMap_instSliceableRcoSlice___auto__1,
            exported l_Std_TreeMap_toList__rco___auto__1,
            exported l_Std_TreeMap_instSliceableRccSlice___auto__1,
            exported l_Std_TreeMap_toList__rcc___auto__1,
            exported l_Std_TreeMap_instSliceableRoiSlice___auto__1,
            exported l_Std_TreeMap_toList__roi___auto__1,
            exported l_Std_TreeMap_instSliceableRocSlice___auto__1,
            exported l_Std_TreeMap_toList__roc___auto__1,
            exported l_Std_TreeMap_instSliceableRooSlice___auto__1,
            exported l_Std_TreeMap_toList__roo___auto__1,
        ];
    }
    "Std.Data.TreeSet.Basic" {
        imports ["Std.Data.TreeMap.Basic"];
        meta_steps [
            exported l_Std_TreeSet___auto__1,
            exported l_Std_TreeSet_ofList___auto__1,
            exported l_Std_TreeSet_ofArray___auto__1,
        ];
    }
    "Std.Data.TreeSet.Raw.Basic" {
        imports ["Std.Data.TreeMap.Raw.Basic", "Std.Data.TreeSet.Basic"];
        meta_steps [
            exported l_Std_TreeSet_Raw___auto__1,
            exported l_Std_TreeSet_Raw_ofList___auto__1,
            exported l_Std_TreeSet_Raw_ofArray___auto__1,
        ];
    }
    "Std.Data.TreeSet.Raw.Slice" {
        imports ["Std.Data.TreeMap.Raw.Slice", "Std.Data.TreeSet.Raw.Basic"];
        meta_steps [
            exported l_Std_TreeSet_Raw_instSliceableRiiSlice___auto__1,
            exported l_Std_TreeSet_Raw_toList__rii___auto__1,
            exported l_Std_TreeSet_Raw_instSliceableRicSlice___auto__1,
            exported l_Std_TreeSet_Raw_toList__ric___auto__1,
            exported l_Std_TreeSet_Raw_instSliceableRioSlice___auto__1,
            exported l_Std_TreeSet_Raw_toList__rio___auto__1,
            exported l_Std_TreeSet_Raw_instSliceableRciSlice___auto__1,
            exported l_Std_TreeSet_Raw_toList__rci___auto__1,
            exported l_Std_TreeSet_Raw_instSliceableRcoSlice___auto__1,
            exported l_Std_TreeSet_Raw_toList__rco___auto__1,
            exported l_Std_TreeSet_Raw_instSliceableRccSlice___auto__1,
            exported l_Std_TreeSet_Raw_toList__rcc___auto__1,
            exported l_Std_TreeSet_Raw_instSliceableRoiSlice___auto__1,
            exported l_Std_TreeSet_Raw_toList__roi___auto__1,
            exported l_Std_TreeSet_Raw_instSliceableRocSlice___auto__1,
            exported l_Std_TreeSet_Raw_toList__roc___auto__1,
            exported l_Std_TreeSet_Raw_instSliceableRooSlice___auto__1,
            exported l_Std_TreeSet_Raw_toList__roo___auto__1,
        ];
    }
    "Std.Data.TreeSet.Slice" {
        imports ["Std.Data.TreeSet.Raw.Slice"];
        meta_steps [
            exported l_Std_TreeSet_instSliceableRiiSlice___auto__1,
            exported l_Std_TreeSet_toList__rii___auto__1,
            exported l_Std_TreeSet_instSliceableRicSlice___auto__1,
            exported l_Std_TreeSet_toList__ric___auto__1,
            exported l_Std_TreeSet_instSliceableRioSlice___auto__1,
            exported l_Std_TreeSet_toList__rio___auto__1,
            exported l_Std_TreeSet_instSliceableRciSlice___auto__1,
            exported l_Std_TreeSet_toList__rci___auto__1,
            exported l_Std_TreeSet_instSliceableRcoSlice___auto__1,
            exported l_Std_TreeSet_toList__rco___auto__1,
            exported l_Std_TreeSet_instSliceableRccSlice___auto__1,
            exported l_Std_TreeSet_toList__rcc___auto__1,
            exported l_Std_TreeSet_instSliceableRoiSlice___auto__1,
            exported l_Std_TreeSet_toList__roi___auto__1,
            exported l_Std_TreeSet_instSliceableRocSlice___auto__1,
            exported l_Std_TreeSet_toList__roc___auto__1,
            exported l_Std_TreeSet_instSliceableRooSlice___auto__1,
            exported l_Std_TreeSet_toList__roo___auto__1,
        ];
    }
    "Std.Do.PostCond" {
        imports [
            "Std.Do.SPred.SVal",
            "Init.RCases",
            "Init.NotationExtra",
            "Std.Do.SPred.Notation",
            "Init.TacticsExtra",
        ];
    }
    "Std.Do.SPred.Notation" {
        imports ["Std.Do.SPred.Notation.Basic"];
        meta ["Std.Do.SPred.Notation.Basic"];
    }
    "Std.Do.SPred.Notation.Basic" {
        imports ["Init.RCases", "Std.Do.SPred.SVal", "Init.NotationExtra"];
    }
    "Std.Do.SPred.SVal" {
        imports ["Init.Grind.Tactics"];
        runtime ["Init.Notation", "Init.Core", "Init.Grind.Attr"];
        steps [exported l_Std_Do_SVal_instInhabitedStateTupleNil];
    }
    "Std.Do.Triple.Basic" {
        imports ["Init.Control.Lawful.Basic", "Init.Control.StateRef", "Std.Do.PostCond"];
    }
    "Std.Do.Triple.SpecLemmas" {
        imports [
            "Std.Do.Triple.Basic",
            "Init.WFExtrinsicFix",
            "Init.Data.List.Control",
            "Init.Data.Array.Lemmas",
            "Init.Data.Range.Basic",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.Array.Subarray",
            "Init.Data.Range.Polymorphic.Fin",
            "Init.Data.Range.Polymorphic.Char",
            "Init.Data.Range.Polymorphic.UInt",
            "Init.Data.Range.Polymorphic.SInt",
            "Init.Data.Vector.Basic",
            "Init.Data.Array.Subarray.Split",
            "Init.Internal.Order.Basic",
        ];
        meta_steps [
            exported l_List_Cursor_current___auto__1,
            exported l_List_Cursor_tail___auto__1,
        ];
    }
    "Std.Http.Data.Body.Any" {
        imports [
            "Init.System.Promise",
            "Init.Data.Range.Basic",
            "Std.Async.ContextAsync",
            "Std.Async.TCP",
            "Std.Async.Process",
            "Std.Async.System",
            "Std.Http.Data.Chunk",
        ];
    }
    "Std.Http.Data.Headers.Name" {
        imports [
            "Init.Data.ToString.Basic",
            "Init.Meta",
            "Init.Data.ToString.Name",
            "Init.Data.Char.Ordinal",
            "Init.Data.Char.Package",
            "Init.Data.String.Modify",
            "Std.Http.Data.Version",
        ];
        runtime [
            "Init.Data.ToString.Basic",
            "Init.Data.ToString.Name",
            "Init.Data.Char.Ordinal",
            "Init.Data.Char.Package",
            "Init.Data.String.Modify",
            "Std.Http.Data.Version",
        ];
        meta_steps [
            exported l_Std_Http_Header_Name_isValidHeaderValue___autoParam,
            exported l_Std_Http_Header_Name_isLowerCase___autoParam,
        ];
    }
    "Std.Http.Data.Method" {
        imports [
            "Init.Data.ToString.Basic",
            "Init.Meta",
            "Init.Data.ToString.Name",
            "Init.Data.Char.Ordinal",
            "Init.Data.Char.Package",
            "Init.Data.String.Modify",
            "Std.Http.Data.Version",
        ];
        runtime [
            "Init.Data.ToString.Basic",
            "Init.Data.ToString.Name",
            "Init.Data.Char.Ordinal",
            "Init.Data.Char.Package",
            "Init.Data.String.Modify",
            "Std.Http.Data.Version",
        ];
        steps [
            exported l_Std_Http_instInhabitedMethod_default,
            exported l_Std_Http_instInhabitedMethod,
        ];
    }
    "Std.Http.Protocol.H1.Encode" {
        imports [
            "Init.Data.Array.Basic",
            "Init.Data.Array.QSort.Basic",
            "Init.Data.Array.InsertionSort",
            "Init.Data.Array.BasicAux",
            "Init.Data.Array.Lex.Basic",
            "Init.Data.Ord.Array",
            "Init.Data.Nat.Compare",
            "Init.Data.Array.Range",
            "Init.Data.Int.Pow",
            "Init.Data.Array.Sort.Basic",
            "Init.Data.List.Sort.Basic",
            "Init.Data.Order.PackageFactories",
            "Std.Http.Data.Method",
            "Std.Http.Data.Request",
            "Std.Http.Data.Response",
            "Std.Http.Data.Chunk",
            "Init.System.Promise",
            "Std.Async.ContextAsync",
            "Std.Async.TCP",
            "Std.Async.Process",
            "Std.Async.System",
            "Std.Http.Data.Body.Any",
            "Std.Sync.Channel",
            "Std.Sync.RecursiveMutex",
            "Std.Sync.SharedMutex",
            "Std.Sync.Broadcast",
            "Std.Http.Data.Body.Empty",
            "Std.Http.Protocol.H1.Rules",
        ];
        steps [
            exported l_Std_Http_Protocol_H1_Encode_okStatusLine,
            exported l_Std_Http_Protocol_H1_Encode_contentLengthPrefix,
        ];
    }
    "Std.Http.Protocol.H1.Input" {
        imports [
            "Std.Internal.Parsec.ByteArray",
            "Std.Http.Data.Method",
            "Std.Http.Data.Request",
            "Std.Http.Data.Response",
            "Std.Http.Data.Chunk",
            "Init.System.Promise",
            "Std.Async.ContextAsync",
            "Std.Async.TCP",
            "Std.Async.Process",
            "Std.Async.System",
            "Std.Http.Data.Body.Any",
            "Std.Sync.Channel",
            "Std.Sync.RecursiveMutex",
            "Std.Sync.SharedMutex",
            "Std.Sync.Broadcast",
            "Std.Http.Data.Body.Empty",
            "Std.Http.Protocol.H1.Parser",
        ];
        steps [
            exported l_Std_Http_Protocol_H1_instInhabitedLineKind_default,
            exported l_Std_Http_Protocol_H1_instInhabitedLineKind,
            exported l_Std_Http_Protocol_H1_LineScan_instInhabitedPhase_default,
            exported l_Std_Http_Protocol_H1_LineScan_instInhabitedPhase,
        ];
    }
    "Std.Http.Protocol.H1.Parser" {
        imports [
            "Std.Internal.Parsec",
            "Std.Http.Data.Method",
            "Std.Http.Data.Request",
            "Std.Http.Data.Response",
            "Std.Http.Data.Chunk",
            "Init.System.Promise",
            "Std.Async.ContextAsync",
            "Std.Async.TCP",
            "Std.Async.Process",
            "Std.Async.System",
            "Std.Http.Data.Body.Any",
            "Std.Sync.Channel",
            "Std.Sync.RecursiveMutex",
            "Std.Sync.SharedMutex",
            "Std.Sync.Broadcast",
            "Std.Http.Data.Body.Empty",
        ];
        steps [
            exported l_Std_Http_Protocol_H1_maxChunkSizeDigits,
            exported l_Std_Http_Protocol_H1_maxMethodLength,
            exported l___private_Std_Http_Protocol_H1_Parser_0__Std_Http_Protocol_H1_methodsByLength,
        ];
    }
    "Std.Http.Protocol.H1.Rules" {
        imports [
            "Init.Data.Array.Basic",
            "Init.Data.Array.QSort.Basic",
            "Init.Data.Array.InsertionSort",
            "Init.Data.Array.BasicAux",
            "Init.Data.Array.Lex.Basic",
            "Init.Data.Ord.Array",
            "Init.Data.Nat.Compare",
            "Init.Data.Array.Range",
            "Init.Data.Int.Pow",
            "Init.Data.Array.Sort.Basic",
            "Init.Data.List.Sort.Basic",
            "Init.Data.Order.PackageFactories",
            "Std.Internal.Parsec",
            "Std.Http.Data.Method",
            "Std.Http.Data.Request",
            "Std.Http.Data.Response",
            "Std.Http.Data.Chunk",
            "Init.System.Promise",
            "Std.Async.ContextAsync",
            "Std.Async.TCP",
            "Std.Async.Process",
            "Std.Async.System",
            "Std.Http.Data.Body.Any",
            "Std.Sync.Channel",
            "Std.Sync.RecursiveMutex",
            "Std.Sync.SharedMutex",
            "Std.Sync.Broadcast",
            "Std.Http.Data.Body.Empty",
            "Std.Http.Protocol.H1.Parser",
        ];
    }
    "Std.Http.Protocol.H1.Writer" {
        imports [
            "Std.Http.Data.Method",
            "Std.Http.Data.Request",
            "Std.Http.Data.Response",
            "Std.Http.Data.Chunk",
            "Init.System.Promise",
            "Std.Async.ContextAsync",
            "Std.Async.TCP",
            "Std.Async.Process",
            "Std.Async.System",
            "Std.Http.Data.Body.Any",
            "Std.Sync.Channel",
            "Std.Sync.RecursiveMutex",
            "Std.Sync.SharedMutex",
            "Std.Sync.Broadcast",
            "Std.Http.Data.Body.Empty",
        ];
        steps [
            exported l_Std_Http_Protocol_H1_Writer_instInhabitedState_default,
            exported l_Std_Http_Protocol_H1_Writer_instInhabitedState,
            exported l_Std_Http_Protocol_H1_Writer_instInhabitedFraming_default,
            exported l_Std_Http_Protocol_H1_Writer_instInhabitedFraming,
        ];
    }
    "Std.Internal.Order.Basic" {
        imports ["Init.Internal.Order.Basic"];
        steps [
            exported l_Std_Internal_Order_instPartialOrderProp,
            exported l_Std_Internal_Order_instCompleteLatticeProp,
        ];
        meta_steps [
            exported l_Lean_Order_term_u2a05___x2c__,
            exported l_Lean_Order_term_u2a06___x2c__,
        ];
    }
    "Std.Internal.Order.FrameClosure" {
        imports [
            "Std.Internal.Order.OfProp",
            "Std.Internal.Order.PreservesSup",
            "Std.Internal.Order.PredTrans",
        ];
    }
    "Std.Internal.Order.Heyting" {
        imports ["Std.Internal.Order.OfProp", "Std.Internal.Order.PreservesSup"];
    }
    "Std.Internal.Order.Lemmas" {
        imports ["Std.Internal.Order.Basic"];
    }
    "Std.Internal.Order.OfProp" {
        imports ["Std.Internal.Order.Lemmas"];
    }
    "Std.Internal.Order.PredTrans" {
        imports ["Std.Internal.Order.Basic", "Std.Internal.Order.Product"];
    }
    "Std.Internal.Order.PreservesSup" {
        imports ["Std.Internal.Order.Product"];
    }
    "Std.Internal.Order.Product" {
        imports ["Std.Internal.Order.Prop"];
    }
    "Std.Internal.Order.Prop" {
        imports ["Std.Internal.Order.Lemmas"];
    }
    "Std.Internal.Parsec" {
        imports [
            "Std.Internal.Parsec.Basic",
            "Std.Internal.Parsec.String",
            "Std.Internal.Parsec.ByteArray",
        ];
    }
    "Std.Internal.Parsec.Basic" {
        imports ["Init.NotationExtra"];
    }
    "Std.Internal.Parsec.ByteArray" {
        imports ["Std.Internal.Parsec.Basic", "Init.Data.String.Basic", "Init.Data.Slice.Basic"];
    }
    "Std.Internal.Parsec.String" {
        imports [
            "Std.Internal.Parsec.Basic",
            "Init.Data.String.Slice.Pattern",
            "Init.Data.String.Length",
        ];
    }
    "Std.Internal.Sat.AIG.Basic" {
        imports [
            "Std.Data.HashSet.Basic",
            "Init.WFExtrinsicFix",
            "Init.Data.Range.Basic",
            "Init.Data.Array.Subarray",
            "Std.Data.HashMap.Raw",
            "Std.Data.HashSet.Raw",
            "Std.Data.DHashMap.Internal.RawLemmas",
            "Init.Data.Vector.Basic",
            "Init.Internal.Order.Basic",
            "Std.Data.Iterators.Consumers.Monadic.Set",
            "Std.Data.Iterators.Consumers.Set",
            "Std.Data.TreeMap.Raw.Basic",
            "Std.Data.TreeSet.Raw.Basic",
            "Std.Data.DHashMap.RawLemmas",
        ];
        steps [
            exported l_Std_Internal_Sat_AIG_instInhabitedFanin_default,
            exported l_Std_Internal_Sat_AIG_instInhabitedFanin,
        ];
        meta_steps [exported l_Std_Internal_Sat_AIG_Cache_empty___auto__1];
    }
    "Std.Internal.Sat.AIG.CNF" {
        imports ["Init.Data.Hashable", "Init.Data.ToString.Name", "Std.Internal.Sat.AIG.Basic"];
    }
    "Std.Internal.Sat.AIG.Cached" {
        imports ["Std.Internal.Sat.AIG.Basic"];
    }
    "Std.Internal.Sat.AIG.CachedGates" {
        imports ["Std.Internal.Sat.AIG.Cached"];
    }
    "Std.Internal.Sat.AIG.If" {
        imports ["Std.Internal.Sat.AIG.CachedGates"];
    }
    "Std.Internal.UV.System" {
        imports ["Init.System.Promise", "Init.Data.SInt.Basic", "Std.Net.Addr"];
        extern_boxed [
            l_Std_Internal_UV_System_availableMemory___boxed = lean_uv_get_available_memory(void) -> O;
            l_Std_Internal_UV_System_chdir___boxed = lean_uv_chdir(O borrowed, void) -> O;
            l_Std_Internal_UV_System_constrainedMemory___boxed = lean_uv_get_constrained_memory(void) -> O;
            l_Std_Internal_UV_System_cpuInfo___boxed = lean_uv_cpu_info(void) -> O;
            l_Std_Internal_UV_System_cwd___boxed = lean_uv_cwd(void) -> O;
            l_Std_Internal_UV_System_exePath___boxed = lean_uv_exepath(void) -> O;
            l_Std_Internal_UV_System_freeMemory___boxed = lean_uv_get_free_memory(void) -> O;
            l_Std_Internal_UV_System_getProcessTitle___boxed = lean_uv_get_process_title(void) -> O;
            l_Std_Internal_UV_System_getrusage___boxed = lean_uv_getrusage(void) -> O;
            l_Std_Internal_UV_System_hrtime___boxed = lean_uv_hrtime(void) -> O;
            l_Std_Internal_UV_System_osEnviron___boxed = lean_uv_os_environ(void) -> O;
            l_Std_Internal_UV_System_osGetGroup___boxed = lean_uv_os_get_group(O borrowed, void) -> O;
            l_Std_Internal_UV_System_osGetHostname___boxed = lean_uv_os_gethostname(void) -> O;
            l_Std_Internal_UV_System_osGetPasswd___boxed = lean_uv_os_get_passwd(void) -> O;
            l_Std_Internal_UV_System_osGetPid___boxed = lean_uv_os_getpid(void) -> O;
            l_Std_Internal_UV_System_osGetPpid___boxed = lean_uv_os_getppid(void) -> O;
            l_Std_Internal_UV_System_osGetPriority___boxed = lean_uv_os_getpriority(u64, void) -> O;
            l_Std_Internal_UV_System_osGetenv___boxed = lean_uv_os_getenv(O borrowed, void) -> O;
            l_Std_Internal_UV_System_osHomedir___boxed = lean_uv_os_homedir(void) -> O;
            l_Std_Internal_UV_System_osSetPriority___boxed = lean_uv_os_setpriority(u64, u64, void) -> O;
            l_Std_Internal_UV_System_osSetenv___boxed = lean_uv_os_setenv(O borrowed, O borrowed, void) -> O;
            l_Std_Internal_UV_System_osTmpdir___boxed = lean_uv_os_tmpdir(void) -> O;
            l_Std_Internal_UV_System_osUname___boxed = lean_uv_os_uname(void) -> O;
            l_Std_Internal_UV_System_osUnsetenv___boxed = lean_uv_os_unsetenv(O borrowed, void) -> O;
            l_Std_Internal_UV_System_random___boxed = lean_uv_random(u64, void) -> O;
            l_Std_Internal_UV_System_setProcessTitle___boxed = lean_uv_set_process_title(O borrowed, void) -> O;
            l_Std_Internal_UV_System_totalMemory___boxed = lean_uv_get_total_memory(void) -> O;
            l_Std_Internal_UV_System_uptime___boxed = lean_uv_uptime(void) -> O;
        ];
    }
    "Std.Sync.Basic" {
        imports ["Init.System.IO"];
    }
    "Std.Sync.Broadcast" {
        imports [
            "Std.Data.DHashMap.Basic",
            "Init.Data.Ord.Basic",
            "Init.Data.Ord.Array",
            "Init.WFExtrinsicFix",
            "Init.Data.Range.Basic",
            "Init.Data.Array.Subarray",
            "Std.Data.DHashMap.Internal.RawLemmas",
            "Init.Data.Vector.Basic",
            "Init.Internal.Order.Basic",
            "Std.Data.Iterators.Consumers.Monadic.Set",
            "Std.Data.Iterators.Consumers.Set",
            "Std.Data.HashMap.Raw",
            "Std.Data.TreeMap.Raw.Basic",
            "Std.Data.TreeSet.Raw.Basic",
            "Std.Data.DHashMap.RawLemmas",
            "Std.Data.HashSet.Raw",
            "Init.Data.Array.Subarray.Split",
            "Std.Data.DTreeMap.Slice",
            "Std.Data.TreeMap.Slice",
            "Std.Data.TreeSet.Slice",
            "Std.Tactic.Do",
            "Init.Data.Vector.OfFn",
            "Init.Data.Vector.Range",
            "Std.Sync.Mutex",
            "Init.Data.Random",
            "Init.System.Promise",
        ];
        meta_steps [
            exported l___private_Std_Sync_Broadcast_0__Std_Bounded_new___auto__1,
            exported l_Std_Broadcast_new___auto__1,
            exported l_Std_Broadcast_Sync_new___auto__3,
        ];
    }
    "Std.Sync.CancellationContext" {
        imports ["Std.Sync.CancellationToken"];
    }
    "Std.Sync.CancellationToken" {
        imports [
            "Std.Data.DHashMap.Basic",
            "Init.Data.Ord.Basic",
            "Init.Data.Ord.Array",
            "Init.WFExtrinsicFix",
            "Init.Data.Range.Basic",
            "Init.Data.Array.Subarray",
            "Std.Data.DHashMap.Internal.RawLemmas",
            "Init.Data.Vector.Basic",
            "Init.Internal.Order.Basic",
            "Std.Data.Iterators.Consumers.Monadic.Set",
            "Std.Data.Iterators.Consumers.Set",
            "Std.Data.HashMap.Raw",
            "Std.Data.TreeMap.Raw.Basic",
            "Std.Data.TreeSet.Raw.Basic",
            "Std.Data.DHashMap.RawLemmas",
            "Std.Data.HashSet.Raw",
            "Init.Data.Array.Subarray.Split",
            "Std.Data.DTreeMap.Slice",
            "Std.Data.TreeMap.Slice",
            "Std.Data.TreeSet.Slice",
            "Std.Tactic.Do",
            "Std.Sync.Mutex",
            "Init.Data.Random",
            "Init.System.Promise",
        ];
    }
    "Std.Sync.Channel" {
        imports [
            "Init.Data.List.Control",
            "Std.Sync.Mutex",
            "Init.Data.Random",
            "Init.System.Promise",
            "Init.Data.Range.Basic",
        ];
    }
    "Std.Sync.Mutex" {
        imports ["Std.Sync.Basic"];
        steps [
            exported l___private_Std_Sync_Mutex_0__Std_BaseMutexImpl,
            exported l___private_Std_Sync_Mutex_0__Std_CondvarImpl,
        ];
        extern_boxed [
            l_Std_BaseMutex_lock___boxed = lean_io_basemutex_lock(O borrowed, void) -> O;
            l_Std_BaseMutex_new___boxed = lean_io_basemutex_new(void) -> O;
            l_Std_BaseMutex_tryLock___boxed = lean_io_basemutex_try_lock(O borrowed, void) -> u8;
            l_Std_BaseMutex_unlock___boxed = lean_io_basemutex_unlock(O borrowed, void) -> O;
            l_Std_Condvar_new___boxed = lean_io_condvar_new(void) -> O;
            l_Std_Condvar_notifyAll___boxed = lean_io_condvar_notify_all(O borrowed, void) -> O;
            l_Std_Condvar_notifyOne___boxed = lean_io_condvar_notify_one(O borrowed, void) -> O;
            l_Std_Condvar_wait___boxed = lean_io_condvar_wait(O borrowed, O borrowed, void) -> O;
        ];
    }
    "Std.Sync.RecursiveMutex" {
        imports ["Std.Sync.Basic"];
        steps [exported l___private_Std_Sync_RecursiveMutex_0__Std_RecursiveMutexImpl];
        extern_boxed [
            l_Std_BaseRecursiveMutex_lock___boxed = lean_io_baserecmutex_lock(O borrowed, void) -> O;
            l_Std_BaseRecursiveMutex_new___boxed = lean_io_baserecmutex_new(void) -> O;
            l_Std_BaseRecursiveMutex_tryLock___boxed = lean_io_baserecmutex_try_lock(O borrowed, void) -> u8;
            l_Std_BaseRecursiveMutex_unlock___boxed = lean_io_baserecmutex_unlock(O borrowed, void) -> O;
        ];
    }
    "Std.Sync.SharedMutex" {
        imports ["Std.Sync.Basic"];
        steps [exported l___private_Std_Sync_SharedMutex_0__Std_SharedMutexImpl];
        extern_boxed [
            l_Std_BaseSharedMutex_new___boxed = lean_io_basesharedmutex_new(void) -> O;
            l_Std_BaseSharedMutex_read___boxed = lean_io_basesharedmutex_read(O borrowed, void) -> O;
            l_Std_BaseSharedMutex_tryRead___boxed = lean_io_basesharedmutex_try_read(O borrowed, void) -> u8;
            l_Std_BaseSharedMutex_tryWrite___boxed = lean_io_basesharedmutex_try_write(O borrowed, void) -> u8;
            l_Std_BaseSharedMutex_unlockRead___boxed = lean_io_basesharedmutex_unlock_read(O borrowed, void) -> O;
            l_Std_BaseSharedMutex_unlockWrite___boxed = lean_io_basesharedmutex_unlock_write(O borrowed, void) -> O;
            l_Std_BaseSharedMutex_write___boxed = lean_io_basesharedmutex_write(O borrowed, void) -> O;
        ];
    }
    "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic" {
        imports ["Init.Data.String.Basic"];
        steps [
            exported l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr_default,
            exported l_Std_Tactic_BVDecide_instInhabitedBVLogicalExpr,
            exported l_Std_Tactic_BVDecide_BVLogicalExpr_false,
            exported l_Std_Tactic_BVDecide_BVLogicalExpr_true,
        ];
    }
    "Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Pred" {
        imports [
            "Std.Internal.Sat.AIG.CachedGates",
            "Std.Tactic.BVDecide.Bitblast.BVExpr.Basic",
            "Std.Internal.Sat.AIG.If",
        ];
    }
    "Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Substructure" {
        imports ["Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Impl.Pred"];
        steps [
            exported l_Std_Internal_Sat_AIG_empty___at___00Std_Tactic_BVDecide_BVLogicalExpr_bitblast_spec__0,
        ];
    }
    "Std.Tactic.BVDecide.EPR.BitVec" {
        imports [
            "Init.GetElem",
            "Init.NotationExtra",
            "Std.Data.HashMap.Basic",
            "Init.Data.Int.DivMod",
            "Init.Data.Order.PackageFactories",
            "Init.Data.Nat.Compare",
            "Init.WFExtrinsicFix",
            "Init.Data.Range.Basic",
        ];
        runtime [
            "Init.GetElem",
            "Init.NotationExtra",
            "Std.Data.HashMap.Basic",
            "Init.Data.Int.DivMod",
            "Init.Data.Order.PackageFactories",
            "Init.Data.Nat.Compare",
        ];
        meta [
            "Init.Data.List.Control",
            "Init.Data.String.Defs",
            "Init.WFExtrinsicFix",
            "Init.Data.Range.Basic",
            "Init.Data.Nat.Div.Lemmas",
        ];
        steps [
            exported l_Std_Tactic_BVDecide_EPR_BitVec_maxToBvPredArity,
            exported l_Std_Tactic_BVDecide_EPR_BitVec_toBvPredBoolArity,
            exported l_Std_Tactic_BVDecide_EPR_BitVec_toBvPredPropArity,
            exported l_Std_Tactic_BVDecide_EPR_BitVec_maxToBvFunArity,
            exported l_Std_Tactic_BVDecide_EPR_BitVec_toBvFunArity,
        ];
    }
    "Std.Tactic.BVDecide.LRAT.Internal.Assignment" {
        imports [
            "Std.Data.HashMap.Basic",
            "Init.Data.Ord.Basic",
            "Init.Data.Ord.Array",
            "Std.Data.HashMap.Raw",
            "Init.WFExtrinsicFix",
            "Init.Data.Range.Basic",
            "Init.Data.Array.Subarray",
            "Std.Data.DHashMap.Internal.RawLemmas",
            "Init.Data.Vector.Basic",
            "Init.Internal.Order.Basic",
            "Std.Data.Iterators.Consumers.Monadic.Set",
            "Std.Data.Iterators.Consumers.Set",
            "Std.Data.TreeMap.Raw.Basic",
            "Std.Data.TreeSet.Raw.Basic",
            "Std.Data.DHashMap.RawLemmas",
            "Init.Data.ToString.Name",
            "Std.Do.Triple.SpecLemmas",
            "Std.Tactic.Do",
        ];
        steps [exported l_Std_Tactic_BVDecide_LRAT_Internal_Assignment_empty];
    }
    "Std.Tactic.BVDecide.LRAT.Parser" {
        imports ["Init.System.IO", "Init.Data.ToString.Name", "Std.Internal.Parsec"];
    }
    "Std.Tactic.Do" {
        imports ["Std.Tactic.Do.ProofMode", "Std.Tactic.Do.Syntax"];
    }
    "Std.Tactic.Do.ProofMode" {
        imports ["Init.RCases", "Std.Do.SPred.SVal", "Init.NotationExtra"];
    }
    "Std.Tactic.Do.Syntax" {
        imports [
            "Std.Do.SPred.SVal",
            "Init.RCases",
            "Init.NotationExtra",
            "Std.Do.SPred.Notation",
            "Init.TacticsExtra",
            "Init.Control.Lawful.Basic",
            "Init.Control.StateRef",
            "Std.Do.PostCond",
            "Std.Do.Triple.Basic",
            "Std.Do.Triple.SpecLemmas",
            "Std.WP.Tactic",
            "Std.Tactic.Do.ProofMode",
        ];
        meta_steps [
            exported l_Lean_Parser_Tactic_mrenameI,
            exported l_Lean_Parser_Category_mcasesPat,
            exported l_Lean_Parser_Tactic_mcasesPat__,
            exported l_Lean_Parser_Tactic_mcasesPat_u231c___u231d,
            exported l_Lean_Parser_Tactic_mcasesPat_u25a1__,
            exported l_Lean_Parser_Tactic_mcasesPat_x25__,
            exported l_Lean_Parser_Tactic_mcasesPat_x23__,
            exported l_Lean_Parser_Category_mrefinePat,
            exported l_Lean_Parser_Tactic_mrefinePat__,
            exported l_Lean_Parser_Tactic_mrefinePat_u25a1__,
            exported l_Lean_Parser_Tactic_mrefinePat_x3f__,
            exported l_Lean_Parser_Tactic_mrefinePat_x23__,
            exported l_Lean_Parser_Category_mintroPat,
            exported l_Lean_Parser_Tactic_mintroPat_u2200__,
            exported l_Lean_Parser_Category_mrevertPat,
            exported l_Lean_Parser_Tactic_vcAlt,
            exported l_Lean_Parser_Tactic_vcAlts,
            exported l_Lean_Parser_Tactic_mvcgen,
            exported l_Lean_Parser_Tactic_mvcgenHint,
        ];
    }
    "Std.Time" {
        imports [
            "Std.Time.Time",
            "Std.Time.Date",
            "Std.Time.Zoned",
            "Std.Time.Format",
            "Std.Time.Notation",
        ];
    }
    "Std.Time.Date" {
        imports ["Std.Time.Date.Basic", "Std.Time.Date.PlainDate"];
    }
    "Std.Time.Date.Basic" {
        imports ["Std.Time.Date.Unit.Basic", "Std.Time.Date.ValidDate"];
    }
    "Std.Time.Date.PlainDate" {
        imports ["Std.Time.Date.Basic"];
        steps [
            exported l_Std_Time_instInhabitedPlainDate,
            exported l_Std_Time_PlainDate_instInhabited,
        ];
    }
    "Std.Time.Date.Unit.Basic" {
        imports [
            "Std.Time.Date.Unit.Year",
            "Std.Time.Date.Unit.Weekday",
            "Std.Time.Date.Unit.Week",
        ];
    }
    "Std.Time.Date.Unit.Day" {
        imports ["Std.Time.Time"];
        steps [
            exported l_Std_Time_Day_instLEOrdinal,
            exported l_Std_Time_Day_instLTOrdinal,
            exported l_Std_Time_Day_instInhabitedOrdinal,
            exported l_Std_Time_Day_instInhabitedOffset___aux__1,
            exported l_Std_Time_Day_instInhabitedOffset,
            exported l_Std_Time_Day_instLEOffset,
            exported l_Std_Time_Day_instLTOffset,
        ];
        meta_steps [
            exported l_Std_Time_Day_Ordinal_OfYear_ofNat___auto__3,
            exported l_Std_Time_Day_Ordinal_ofNat___auto__1,
        ];
    }
    "Std.Time.Date.Unit.Month" {
        imports ["Std.Time.Date.Unit.Day"];
        steps [
            exported l_Std_Time_Month_instLEOrdinal,
            exported l_Std_Time_Month_instLTOrdinal,
            exported l_Std_Time_Month_instInhabitedOrdinal,
            exported l_Std_Time_Month_instInhabitedOffset___aux__1,
            exported l_Std_Time_Month_instInhabitedOffset,
            exported l_Std_Time_Month_instLTOffset,
            exported l_Std_Time_Month_instLEOffset,
            exported l_Std_Time_Month_instLTQuarter,
            exported l_Std_Time_Month_instLEQuarter,
            exported l_Std_Time_Month_instInhabitedQuarter,
            exported l_Std_Time_Month_Ordinal_january,
            exported l_Std_Time_Month_Ordinal_february,
            exported l_Std_Time_Month_Ordinal_march,
            exported l_Std_Time_Month_Ordinal_april,
            exported l_Std_Time_Month_Ordinal_may,
            exported l_Std_Time_Month_Ordinal_june,
            exported l_Std_Time_Month_Ordinal_july,
            exported l_Std_Time_Month_Ordinal_august,
            exported l_Std_Time_Month_Ordinal_september,
            exported l_Std_Time_Month_Ordinal_october,
            exported l_Std_Time_Month_Ordinal_november,
            exported l_Std_Time_Month_Ordinal_december,
            exported l___private_Std_Time_Date_Unit_Month_0__Std_Time_Month_Ordinal_monthSizesNonLeap,
            exported l___private_Std_Time_Date_Unit_Month_0__Std_Time_Month_Ordinal_cumulativeSizes,
        ];
        meta_steps [exported l_Std_Time_Month_Ordinal_ofNat___auto__1];
    }
    "Std.Time.Date.Unit.Week" {
        imports ["Std.Time.Date.Unit.Day"];
        steps [
            exported l_Std_Time_Week_instInhabitedOffset___aux__1,
            exported l_Std_Time_Week_instInhabitedOffset,
            exported l_Std_Time_Week_instLEOffset,
            exported l_Std_Time_Week_instLTOffset,
            exported l_Std_Time_Week_OfYear_instLEOrdinal,
            exported l_Std_Time_Week_OfYear_instLTOrdinal,
            exported l_Std_Time_Week_OfYear_instInhabitedOrdinal,
            exported l_Std_Time_Week_Aligned_instInhabitedOrdinal,
            exported l_Std_Time_Week_instInhabitedOrdinal,
        ];
        meta_steps [exported l_Std_Time_Week_OfYear_Ordinal_ofNat___auto__1];
    }
    "Std.Time.Date.Unit.Weekday" {
        imports ["Std.Time.Date.Unit.Day"];
        steps [
            exported l_Std_Time_instInhabitedWeekday_default,
            exported l_Std_Time_instInhabitedWeekday,
            exported l_Std_Time_Weekday_instLTOrdinal,
            exported l_Std_Time_Weekday_instLEOrdinal,
            exported l_Std_Time_Weekday_instInhabitedOrdinal,
        ];
    }
    "Std.Time.Date.Unit.Year" {
        imports ["Std.Time.Date.Unit.Month"];
        steps [
            exported l_Std_Time_Year_instInhabitedEra_default,
            exported l_Std_Time_Year_instInhabitedEra,
            exported l_Std_Time_Year_instInhabitedOffset___aux__1,
            exported l_Std_Time_Year_instInhabitedOffset,
            exported l_Std_Time_Year_instLEOffset,
            exported l_Std_Time_Year_instLTOffset,
        ];
    }
    "Std.Time.Date.ValidDate" {
        imports ["Std.Time.Date.Unit.Month"];
    }
    "Std.Time.DateTime" {
        imports ["Std.Time.Zoned.ZoneRules", "Std.Time.DateTime.PlainDateTime"];
        steps [
            exported l_Std_Time_instInhabitedDateTime___private__1,
            exported l_Std_Time_instInhabitedDateTime,
        ];
    }
    "Std.Time.DateTime.PlainDateTime" {
        imports ["Std.Time.DateTime.WallTime"];
        steps [
            exported l_Std_Time_instInhabitedPlainDateTime_default,
            exported l_Std_Time_instInhabitedPlainDateTime,
            exported l_Std_Time_instOrdPlainDateTime,
        ];
    }
    "Std.Time.DateTime.Timestamp" {
        imports ["Init.System.IO", "Std.Time.Duration", "Std.Time.DateTime.WallTime"];
        steps [
            exported l_Std_Time_instInhabitedTimestamp_default,
            exported l_Std_Time_instInhabitedTimestamp,
            exported l_Std_Time_instLETimestamp,
            exported l_Std_Time_instLTTimestamp,
            exported l_Std_Time_instOrdTimestamp,
        ];
        extern_boxed [l_Std_Time_Timestamp_now___boxed = lean_get_current_time(void) -> O];
    }
    "Std.Time.DateTime.WallTime" {
        imports ["Init.System.IO", "Std.Time.Duration"];
        steps [
            exported l_Std_Time_instInhabitedWallTime_default,
            exported l_Std_Time_instInhabitedWallTime,
            exported l_Std_Time_instLEWallTime,
            exported l_Std_Time_instLTWallTime,
            exported l_Std_Time_instOrdWallTime,
        ];
    }
    "Std.Time.Duration" {
        imports ["Std.Time.Date", "Init.Data.String.Basic", "Init.Data.String.Length"];
        steps [
            exported l_Std_Time_instInhabitedDuration,
            exported l_Std_Time_Duration_instLE,
            exported l_Std_Time_Duration_instLT,
        ];
    }
    "Std.Time.Format" {
        imports ["Std.Time.Notation.Spec"];
        steps [
            exported l_Std_Time_Formats_iso8601,
            exported l_Std_Time_Formats_americanDate,
            exported l_Std_Time_Formats_europeanDate,
            exported l_Std_Time_Formats_time12Hour,
            exported l_Std_Time_Formats_time24Hour,
            exported l_Std_Time_Formats_dateTime24Hour,
            exported l_Std_Time_Formats_dateTimeWithZone,
            exported l_Std_Time_Formats_leanTime24Hour,
            exported l_Std_Time_Formats_leanTime24HourNoNanos,
            exported l_Std_Time_Formats_leanDateTime24Hour,
            exported l_Std_Time_Formats_leanDateTime24HourNoNanos,
            exported l_Std_Time_Formats_leanDateTimeWithZone,
            exported l_Std_Time_Formats_leanDateTimeWithZoneNoNanos,
            exported l_Std_Time_Formats_leanDateTimeWithIdentifier,
            exported l_Std_Time_Formats_leanDateTimeWithIdentifierAndNanos,
            exported l_Std_Time_Formats_leanDate,
            exported l_Std_Time_Formats_sqlDate,
            exported l_Std_Time_Formats_longDateFormat,
            exported l_Std_Time_Formats_ascTime,
            exported l_Std_Time_Formats_rfc822,
            exported l_Std_Time_Formats_rfc850,
            exported l_Std_Time_Formats_httpDate,
            exported l___private_Std_Time_Format_0__Std_Time_Formats_httpDateRFC850,
            exported l___private_Std_Time_Format_0__Std_Time_Formats_httpDateAscTime,
            exported l___private_Std_Time_Format_0__Std_Time_Formats_httpDateAscTimePadded,
        ];
    }
    "Std.Time.Format.Basic" {
        imports ["Std.Time.Zoned", "Std.Time.Format.Modifier", "Std.Time.Format.DateFormat"];
        steps [
            exported l_Std_Time_instInhabitedFormatConfig_default,
            exported l_Std_Time_instInhabitedFormatConfig,
            exported l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__0___boxed__const__1,
            exported l___private_Std_Time_Format_Basic_0__Std_Time_parseFormatPart___closed__1___boxed__const__1,
            exported l___private_Std_Time_Format_Basic_0__Std_Time_parseOffset___lam__0___boxed__const__1,
        ];
    }
    "Std.Time.Format.DateFormat" {
        imports ["Init.Data.Vector.Basic", "Std.Time.Date.Unit.Weekday"];
        steps [exported l_Std_Time_DateFormat_enUS];
    }
    "Std.Time.Format.Modifier" {
        imports ["Std.Time.Zoned"];
        steps [
            exported l_Std_Time_instInhabitedText_default,
            exported l_Std_Time_instInhabitedText,
            exported l_Std_Time_instInhabitedNumber_default,
            exported l_Std_Time_instInhabitedNumber,
            exported l_Std_Time_instInhabitedFraction_default,
            exported l_Std_Time_instInhabitedFraction,
            exported l_Std_Time_instInhabitedYear_default,
            exported l_Std_Time_instInhabitedYear,
            exported l_Std_Time_instInhabitedZoneId_default,
            exported l_Std_Time_instInhabitedZoneId,
            exported l_Std_Time_instInhabitedZoneName_default,
            exported l_Std_Time_instInhabitedZoneName,
            exported l_Std_Time_instInhabitedOffsetX_default,
            exported l_Std_Time_instInhabitedOffsetX,
            exported l_Std_Time_instInhabitedOffsetO_default,
            exported l_Std_Time_instInhabitedOffsetO,
            exported l_Std_Time_instInhabitedOffsetZ_default,
            exported l_Std_Time_instInhabitedOffsetZ,
            exported l_Std_Time_instInhabitedDayPeriod_default,
            exported l_Std_Time_instInhabitedDayPeriod,
            exported l_Std_Time_instInhabitedExtendedDayPeriod_default,
            exported l_Std_Time_instInhabitedExtendedDayPeriod,
        ];
    }
    "Std.Time.Internal" {
        imports ["Std.Time.Internal.Bounded", "Std.Time.Internal.UnitVal"];
    }
    "Std.Time.Internal.Bounded" {
        imports [
            "Init.TacticsExtra",
            "Init.Data.Int.DivMod.Basic",
            "Init.NotationExtra",
            "Init.Data.Bool",
            "Init.Data.Nat.Div.Lemmas",
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.BinderPredicates",
            "Init.Grind.Annotated",
            "Init.Data.Array.Lemmas",
            "Init.Data.Ord.Array",
            "Init.Data.Int.Repr",
        ];
    }
    "Std.Time.Internal.UnitVal" {
        imports [
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.BinderPredicates",
            "Init.Grind.Annotated",
            "Init.TacticsExtra",
            "Init.Data.Nat.Log2",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
            "Init.Data.Array.Lemmas",
            "Init.Data.Ord.Array",
            "Init.Data.Rat.Basic",
        ];
    }
    "Std.Time.Notation" {
        imports ["Std.Time.Format"];
        meta ["Std.Time.Format"];
    }
    "Std.Time.Notation.Spec" {
        imports ["Std.Time.Format.Basic"];
        meta ["Std.Time.Format.Basic"];
    }
    "Std.Time.Time" {
        imports ["Std.Time.Time.Basic", "Std.Time.Time.HourMarker", "Std.Time.Time.PlainTime"];
    }
    "Std.Time.Time.Basic" {
        imports ["Std.Time.Time.Unit.Basic"];
    }
    "Std.Time.Time.HourMarker" {
        imports ["Std.Time.Time.Basic"];
    }
    "Std.Time.Time.PlainTime" {
        imports ["Std.Time.Time.Basic"];
        steps [exported l_Std_Time_instInhabitedPlainTime, exported l_Std_Time_PlainTime_midnight];
    }
    "Std.Time.Time.Unit.Basic" {
        imports ["Std.Time.Time.Unit.Hour", "Std.Time.Time.Unit.Millisecond"];
    }
    "Std.Time.Time.Unit.Hour" {
        imports ["Std.Time.Time.Unit.Minute"];
        steps [
            exported l_Std_Time_Hour_instLEOrdinal,
            exported l_Std_Time_Hour_instLTOrdinal,
            exported l_Std_Time_Hour_instInhabitedOrdinal,
            exported l_Std_Time_Hour_instInhabitedOffset___aux__1,
            exported l_Std_Time_Hour_instInhabitedOffset,
            exported l_Std_Time_Hour_instLTOffset,
            exported l_Std_Time_Hour_instLEOffset,
        ];
    }
    "Std.Time.Time.Unit.Millisecond" {
        imports ["Std.Time.Time.Unit.Nanosecond"];
        steps [
            exported l_Std_Time_Millisecond_instLEOrdinal,
            exported l_Std_Time_Millisecond_instLTOrdinal,
            exported l_Std_Time_Millisecond_instInhabitedOrdinal,
            exported l_Std_Time_Millisecond_instInhabitedOffset___aux__1,
            exported l_Std_Time_Millisecond_instInhabitedOffset,
            exported l_Std_Time_Millisecond_instLEOffset,
            exported l_Std_Time_Millisecond_instLTOffset,
        ];
    }
    "Std.Time.Time.Unit.Minute" {
        imports ["Std.Time.Time.Unit.Second"];
        steps [
            exported l_Std_Time_Minute_instLEOrdinal,
            exported l_Std_Time_Minute_instLTOrdinal,
            exported l_Std_Time_Minute_instInhabitedOrdinal,
            exported l_Std_Time_Minute_instInhabitedOffset___aux__1,
            exported l_Std_Time_Minute_instInhabitedOffset,
            exported l_Std_Time_Minute_instLTOffset,
            exported l_Std_Time_Minute_instLEOffset,
        ];
    }
    "Std.Time.Time.Unit.Nanosecond" {
        imports ["Std.Time.Internal"];
        steps [
            exported l_Std_Time_Nanosecond_instLEOrdinal,
            exported l_Std_Time_Nanosecond_instLTOrdinal,
            exported l_Std_Time_Nanosecond_instInhabitedOrdinal,
            exported l_Std_Time_Nanosecond_instInhabitedOffset___aux__1,
            exported l_Std_Time_Nanosecond_instInhabitedOffset,
            exported l_Std_Time_Nanosecond_instLEOffset,
            exported l_Std_Time_Nanosecond_instLTOffset,
            exported l_Std_Time_Nanosecond_instLESpan,
            exported l_Std_Time_Nanosecond_instLTSpan,
            exported l_Std_Time_Nanosecond_instInhabitedSpan,
            exported l_Std_Time_Nanosecond_Ordinal_instLEOfDay,
            exported l_Std_Time_Nanosecond_Ordinal_instLTOfDay,
            exported l_Std_Time_Nanosecond_Ordinal_instInhabitedOfDay,
        ];
    }
    "Std.Time.Time.Unit.Second" {
        imports ["Std.Time.Time.Unit.Nanosecond"];
        steps [
            exported l_Std_Time_Second_instInhabitedOffset___aux__1,
            exported l_Std_Time_Second_instInhabitedOffset,
            exported l_Std_Time_Second_instLEOffset,
            exported l_Std_Time_Second_instLTOffset,
        ];
    }
    "Std.Time.Zoned" {
        imports ["Std.Time.Zoned.ZoneRules", "Std.Time.Zoned.Database"];
    }
    "Std.Time.Zoned.Database" {
        imports [
            "Std.Time.Zoned.Database.Basic",
            "Std.Time.Zoned.Database.TZdb",
            "Std.Time.Zoned.Database.Windows",
            "Std.Time.DateTime",
        ];
    }
    "Std.Time.Zoned.Database.Basic" {
        imports [
            "Std.Time.Zoned.ZoneRules",
            "Std.Time.Zoned.Database.TzIf",
            "Std.Time.Zoned.Database.PosixTz",
        ];
    }
    "Std.Time.Zoned.Database.PosixTz" {
        imports ["Std.Internal.Parsec", "Std.Time.Zoned.ZoneRules"];
        steps [
            exported l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_posixParseName___closed__0___boxed__const__1,
            exported l___private_Std_Time_Zoned_Database_PosixTz_0__Std_Time_TimeZone_parsePosixTzP___closed__0___boxed__const__1,
        ];
    }
    "Std.Time.Zoned.Database.TZdb" {
        imports ["Std.Time.Zoned.Database.Basic"];
    }
    "Std.Time.Zoned.Database.TzIf" {
        imports [
            "Init.NotationExtra",
            "Init.RCases",
            "Init.Control.Lawful.Basic",
            "Init.Control.StateRef",
            "Init.WFExtrinsicFix",
            "Init.Data.List.Control",
            "Init.Data.Array.Lemmas",
            "Std.Internal.Parsec",
            "Init.Data.ByteArray.Extra",
        ];
        steps [
            exported l_Std_Time_TimeZone_TZif_instInhabitedLocalTimeType_default,
            exported l_Std_Time_TimeZone_TZif_instInhabitedLocalTimeType,
            exported l_Std_Time_TimeZone_TZif_instInhabitedLeapSecond_default,
            exported l_Std_Time_TimeZone_TZif_instInhabitedLeapSecond,
            exported l_panic___at___00__private_Std_Time_Zoned_Database_TzIf_0__Std_Time_TimeZone_TZif_toUInt32_spec__0___boxed__const__1,
        ];
    }
    "Std.Time.Zoned.Database.Windows" {
        imports ["Init.Data.SInt.Basic", "Std.Time.Zoned.Database.Basic"];
        steps [
            exported l_Std_Time_Database_Windows_getZoneRules___closed__5___boxed__const__1,
            exported l_Std_Time_Database_WindowsDb_default,
        ];
        extern_boxed [
            l_Std_Time_Database_Windows_getLocalTimeZoneIdentifierAt___boxed = lean_get_windows_local_timezone_id_at(u64, void) -> O;
            l_Std_Time_Database_Windows_getNextTransition___boxed = lean_windows_get_next_transition(O borrowed, u64, u8, void) -> O;
        ];
    }
    "Std.Time.Zoned.RecurringRule" {
        imports [
            "Std.Time.Date.Unit.Month",
            "Std.Time.Date.Unit.Week",
            "Std.Time.Date.Unit.Weekday",
            "Std.Time.Zoned.TimeZone",
        ];
    }
    "Std.Time.Zoned.TimeZone" {
        imports ["Std.Time.Time", "Std.Time.DateTime.Timestamp"];
        steps [
            exported l_Std_Time_TimeZone_instInhabitedOffset,
            exported l_Std_Time_TimeZone_Offset_zero,
            exported l_Std_Time_instInhabitedTimeZone_default,
            exported l_Std_Time_instInhabitedTimeZone,
            exported l_Std_Time_TimeZone_UTC,
            exported l_Std_Time_TimeZone_GMT,
        ];
    }
    "Std.Time.Zoned.ZoneRules" {
        imports ["Std.Time.Zoned.TimeZone", "Std.Time.Zoned.RecurringRule"];
        steps [
            exported l_Std_Time_TimeZone_instInhabitedUTLocal_default,
            exported l_Std_Time_TimeZone_instInhabitedUTLocal,
            exported l_Std_Time_TimeZone_instInhabitedStdWall_default,
            exported l_Std_Time_TimeZone_instInhabitedStdWall,
            exported l_Std_Time_TimeZone_instInhabitedLocalTimeType_default,
            exported l_Std_Time_TimeZone_instInhabitedLocalTimeType,
            exported l_Std_Time_TimeZone_instInhabitedTransition_default,
            exported l_Std_Time_TimeZone_instInhabitedTransition,
            exported l_Std_Time_TimeZone_instInhabitedZoneRules_default,
            exported l_Std_Time_TimeZone_instInhabitedZoneRules,
            exported l_Std_Time_TimeZone_ZoneRules_UTC,
        ];
    }
    "Std.WP.EStack" {
        imports [
            "Init.Internal.Order.Basic",
            "Std.Internal.Order.OfProp",
            "Std.Internal.Order.PreservesSup",
            "Std.Internal.Order.Heyting",
            "Std.Internal.Order.FrameClosure",
        ];
        steps [exported l_Std_WP_EStackEnd_mk];
    }
    "Std.WP.Monad.Instances" {
        imports ["Std.WP.EStack"];
    }
    "Std.WP.Tactic" {
        imports ["Init.Grind.Interactive", "Init.NotationExtra"];
        meta_steps [
            exported l_Lean_Parser_Tactic_invariantDotAlt,
            exported l_Lean_Parser_Tactic_invariantCaseAlt,
            exported l_Lean_Parser_Tactic_invariantAlts,
            exported l_Lean_Parser_Tactic_frameAlt,
            exported l_Lean_Parser_Category_vcgenDischarge,
            exported l_Lean_Parser_Tactic_vcgen,
            exported l_Lean_Parser_Tactic_Grind_vcgen,
        ];
    }
    "Std.WP.Triple.Basic" {
        imports [
            "Init.Internal.Order.Basic",
            "Std.Internal.Order.OfProp",
            "Std.Internal.Order.PreservesSup",
            "Std.Internal.Order.Heyting",
            "Std.Internal.Order.FrameClosure",
            "Std.WP.EStack",
        ];
    }
}
