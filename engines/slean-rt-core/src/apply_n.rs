// `lean_apply_1` .. `lean_apply_16`, one per argument count, included by `apply.rs` (its helpers and
// `O` in scope). Ordinary checked-in Rust: each function has the same structure, so a change to one
// is made to all sixteen. Ported from the C++ that Lean's `script/apply.lean` generates
// (`src/runtime/apply.cpp`, Lean 4, Apache 2.0): an exact application calls the code pointer
// directly with the closure's fixed arguments.

#[inline(always)]
unsafe fn apply_1_raw(f: O, a1: O) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_1`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 1 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    1 => {
                        let func: F1 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1);
                    }
                    2 => {
                        let func: F2 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1);
                    }
                    3 => {
                        let func: F3 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1);
                    }
                    4 => {
                        let func: F4 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, a1);
                    }
                    5 => {
                        let func: F5 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, a1);
                    }
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, a1);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, a1);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        let x11 = *fx.add(11);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        let x11 = *fx.add(11);
                        let x12 = *fx.add(12);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        let x11 = *fx.add(11);
                        let x12 = *fx.add(12);
                        let x13 = *fx.add(13);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, a1,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        let x11 = *fx.add(11);
                        let x12 = *fx.add(12);
                        let x13 = *fx.add(13);
                        let x14 = *fx.add(14);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, a1,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    1 => {
                        let func: F1 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1);
                    }
                    2 => {
                        let func: F2 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1);
                    }
                    3 => {
                        let func: F3 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1);
                    }
                    4 => {
                        let func: F4 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, a1);
                    }
                    5 => {
                        let func: F5 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, a1);
                    }
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, a1);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, a1);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        let x11 = *fx.add(11);
                        lean_inc(x11);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        let x11 = *fx.add(11);
                        lean_inc(x11);
                        let x12 = *fx.add(12);
                        lean_inc(x12);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        let x11 = *fx.add(11);
                        lean_inc(x11);
                        let x12 = *fx.add(12);
                        lean_inc(x12);
                        let x13 = *fx.add(13);
                        lean_inc(x13);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, a1,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        let x11 = *fx.add(11);
                        lean_inc(x11);
                        let x12 = *fx.add(12);
                        lean_inc(x12);
                        let x13 = *fx.add(13);
                        lean_inc(x13);
                        let x14 = *fx.add(14);
                        lean_inc(x14);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, a1,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1])
        } else if arity < fixed + 1 {
            lean_internal_panic_unreachable()
        } else {
            fix_args(f, &[a1])
        }
    }
}

#[inline(always)]
unsafe fn apply_2_raw(f: O, a1: O, a2: O) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_2`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 2 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    2 => {
                        let func: F2 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2);
                    }
                    3 => {
                        let func: F3 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2);
                    }
                    4 => {
                        let func: F4 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1, a2);
                    }
                    5 => {
                        let func: F5 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, a1, a2);
                    }
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, a1, a2);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, a1, a2);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        let x11 = *fx.add(11);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        let x11 = *fx.add(11);
                        let x12 = *fx.add(12);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, a2,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        let x11 = *fx.add(11);
                        let x12 = *fx.add(12);
                        let x13 = *fx.add(13);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, a1, a2,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    2 => {
                        let func: F2 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2);
                    }
                    3 => {
                        let func: F3 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2);
                    }
                    4 => {
                        let func: F4 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1, a2);
                    }
                    5 => {
                        let func: F5 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, a1, a2);
                    }
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, a1, a2);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, a1, a2);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        let x11 = *fx.add(11);
                        lean_inc(x11);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        let x11 = *fx.add(11);
                        lean_inc(x11);
                        let x12 = *fx.add(12);
                        lean_inc(x12);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, a2,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        let x11 = *fx.add(11);
                        lean_inc(x11);
                        let x12 = *fx.add(12);
                        lean_inc(x12);
                        let x13 = *fx.add(13);
                        lean_inc(x13);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, a1, a2,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2])
        } else if arity < fixed + 2 {
            apply_oversat(f, &[a1, a2])
        } else {
            fix_args(f, &[a1, a2])
        }
    }
}

#[inline(always)]
unsafe fn apply_3_raw(f: O, a1: O, a2: O, a3: O) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_3`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 3 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    3 => {
                        let func: F3 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3);
                    }
                    4 => {
                        let func: F4 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2, a3);
                    }
                    5 => {
                        let func: F5 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1, a2, a3);
                    }
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, a1, a2, a3);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, a1, a2, a3);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        let x11 = *fx.add(11);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2, a3);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        let x11 = *fx.add(11);
                        let x12 = *fx.add(12);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, a2, a3,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    3 => {
                        let func: F3 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3);
                    }
                    4 => {
                        let func: F4 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2, a3);
                    }
                    5 => {
                        let func: F5 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1, a2, a3);
                    }
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, a1, a2, a3);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, a1, a2, a3);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        let x11 = *fx.add(11);
                        lean_inc(x11);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2, a3);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        let x11 = *fx.add(11);
                        lean_inc(x11);
                        let x12 = *fx.add(12);
                        lean_inc(x12);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, a2, a3,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2, a3])
        } else if arity < fixed + 3 {
            apply_oversat(f, &[a1, a2, a3])
        } else {
            fix_args(f, &[a1, a2, a3])
        }
    }
}

#[inline(always)]
unsafe fn apply_4_raw(f: O, a1: O, a2: O, a3: O, a4: O) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_4`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 4 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    4 => {
                        let func: F4 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3, a4);
                    }
                    5 => {
                        let func: F5 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2, a3, a4);
                    }
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1, a2, a3, a4);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, a1, a2, a3, a4);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3, a4);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        let x11 = *fx.add(11);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2, a3, a4,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    4 => {
                        let func: F4 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3, a4);
                    }
                    5 => {
                        let func: F5 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2, a3, a4);
                    }
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1, a2, a3, a4);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, a1, a2, a3, a4);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3, a4);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        let x11 = *fx.add(11);
                        lean_inc(x11);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, a1, a2, a3, a4,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2, a3, a4])
        } else if arity < fixed + 4 {
            apply_oversat(f, &[a1, a2, a3, a4])
        } else {
            fix_args(f, &[a1, a2, a3, a4])
        }
    }
}

#[inline(always)]
unsafe fn apply_5_raw(f: O, a1: O, a2: O, a3: O, a4: O, a5: O) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_5`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 5 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    5 => {
                        let func: F5 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3, a4, a5);
                    }
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2, a3, a4, a5);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1, a2, a3, a4, a5);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4, a5);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        let x10 = *fx.add(10);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3, a4, a5,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    5 => {
                        let func: F5 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3, a4, a5);
                    }
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2, a3, a4, a5);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1, a2, a3, a4, a5);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4, a5);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        let x10 = *fx.add(10);
                        lean_inc(x10);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, a1, a2, a3, a4, a5,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2, a3, a4, a5])
        } else if arity < fixed + 5 {
            apply_oversat(f, &[a1, a2, a3, a4, a5])
        } else {
            fix_args(f, &[a1, a2, a3, a4, a5])
        }
    }
}

#[inline(always)]
unsafe fn apply_6_raw(f: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_6`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            lean_dec(a6);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 6 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3, a4, a5, a6);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2, a3, a4, a5, a6);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5, a6);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        let x9 = *fx.add(9);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4, a5, a6,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    6 => {
                        let func: F6 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3, a4, a5, a6);
                    }
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2, a3, a4, a5, a6);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5, a6);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        let x9 = *fx.add(9);
                        lean_inc(x9);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, a1, a2, a3, a4, a5, a6,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2, a3, a4, a5, a6])
        } else if arity < fixed + 6 {
            apply_oversat(f, &[a1, a2, a3, a4, a5, a6])
        } else {
            fix_args(f, &[a1, a2, a3, a4, a5, a6])
        }
    }
}

#[inline(always)]
unsafe fn apply_7_raw(f: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_7`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            lean_dec(a6);
            lean_dec(a7);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 7 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3, a4, a5, a6, a7);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6, a7);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        let x8 = *fx.add(8);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5, a6, a7,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    7 => {
                        let func: F7 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3, a4, a5, a6, a7);
                    }
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6, a7);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        let x8 = *fx.add(8);
                        lean_inc(x8);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, a2, a3, a4, a5, a6, a7,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2, a3, a4, a5, a6, a7])
        } else if arity < fixed + 7 {
            apply_oversat(f, &[a1, a2, a3, a4, a5, a6, a7])
        } else {
            fix_args(f, &[a1, a2, a3, a4, a5, a6, a7])
        }
    }
}

#[inline(always)]
unsafe fn apply_8_raw(f: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O, a8: O) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_8`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            lean_dec(a6);
            lean_dec(a7);
            lean_dec(a8);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 8 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        let x7 = *fx.add(7);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6, a7, a8,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    8 => {
                        let func: F8 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7, a8);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        let x7 = *fx.add(7);
                        lean_inc(x7);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, x7, a1, a2, a3, a4, a5, a6, a7, a8,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2, a3, a4, a5, a6, a7, a8])
        } else if arity < fixed + 8 {
            apply_oversat(f, &[a1, a2, a3, a4, a5, a6, a7, a8])
        } else {
            fix_args(f, &[a1, a2, a3, a4, a5, a6, a7, a8])
        }
    }
}

#[inline(always)]
unsafe fn apply_9_raw(f: O, a1: O, a2: O, a3: O, a4: O, a5: O, a6: O, a7: O, a8: O, a9: O) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_9`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            lean_dec(a6);
            lean_dec(a7);
            lean_dec(a8);
            lean_dec(a9);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 9 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        let x6 = *fx.add(6);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7, a8, a9,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    9 => {
                        let func: F9 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8, a9);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        let x6 = *fx.add(6);
                        lean_inc(x6);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, x6, a1, a2, a3, a4, a5, a6, a7, a8, a9,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9])
        } else if arity < fixed + 9 {
            apply_oversat(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9])
        } else {
            fix_args(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9])
        }
    }
}

#[inline(always)]
unsafe fn apply_10_raw(
    f: O,
    a1: O,
    a2: O,
    a3: O,
    a4: O,
    a5: O,
    a6: O,
    a7: O,
    a8: O,
    a9: O,
    a10: O,
) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_10`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            lean_dec(a6);
            lean_dec(a7);
            lean_dec(a8);
            lean_dec(a9);
            lean_dec(a10);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 10 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        let x5 = *fx.add(5);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    10 => {
                        let func: F10 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        let x5 = *fx.add(5);
                        lean_inc(x5);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, x5, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])
        } else if arity < fixed + 10 {
            apply_oversat(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])
        } else {
            fix_args(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10])
        }
    }
}

#[inline(always)]
unsafe fn apply_11_raw(
    f: O,
    a1: O,
    a2: O,
    a3: O,
    a4: O,
    a5: O,
    a6: O,
    a7: O,
    a8: O,
    a9: O,
    a10: O,
    a11: O,
) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_11`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            lean_dec(a6);
            lean_dec(a7);
            lean_dec(a8);
            lean_dec(a9);
            lean_dec(a10);
            lean_dec(a11);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 11 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        let x4 = *fx.add(4);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    11 => {
                        let func: F11 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
                    }
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11);
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        let x4 = *fx.add(4);
                        lean_inc(x4);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, x4, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11])
        } else if arity < fixed + 11 {
            apply_oversat(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11])
        } else {
            fix_args(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11])
        }
    }
}

#[inline(always)]
unsafe fn apply_12_raw(
    f: O,
    a1: O,
    a2: O,
    a3: O,
    a4: O,
    a5: O,
    a6: O,
    a7: O,
    a8: O,
    a9: O,
    a10: O,
    a11: O,
    a12: O,
) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_12`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            lean_dec(a6);
            lean_dec(a7);
            lean_dec(a8);
            lean_dec(a9);
            lean_dec(a10);
            lean_dec(a11);
            lean_dec(a12);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 12 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        let x3 = *fx.add(3);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    12 => {
                        let func: F12 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12);
                    }
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        let x3 = *fx.add(3);
                        lean_inc(x3);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12])
        } else if arity < fixed + 12 {
            apply_oversat(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12])
        } else {
            fix_args(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12])
        }
    }
}

#[inline(always)]
unsafe fn apply_13_raw(
    f: O,
    a1: O,
    a2: O,
    a3: O,
    a4: O,
    a5: O,
    a6: O,
    a7: O,
    a8: O,
    a9: O,
    a10: O,
    a11: O,
    a12: O,
    a13: O,
) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_13`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            lean_dec(a6);
            lean_dec(a7);
            lean_dec(a8);
            lean_dec(a9);
            lean_dec(a10);
            lean_dec(a11);
            lean_dec(a12);
            lean_dec(a13);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 13 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        let x2 = *fx.add(2);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    13 => {
                        let func: F13 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13);
                    }
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        let x2 = *fx.add(2);
                        lean_inc(x2);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, x2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])
        } else if arity < fixed + 13 {
            apply_oversat(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])
        } else {
            fix_args(f, &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13])
        }
    }
}

#[inline(always)]
unsafe fn apply_14_raw(
    f: O,
    a1: O,
    a2: O,
    a3: O,
    a4: O,
    a5: O,
    a6: O,
    a7: O,
    a8: O,
    a9: O,
    a10: O,
    a11: O,
    a12: O,
    a13: O,
    a14: O,
) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_14`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            lean_dec(a6);
            lean_dec(a7);
            lean_dec(a8);
            lean_dec(a9);
            lean_dec(a10);
            lean_dec(a11);
            lean_dec(a12);
            lean_dec(a13);
            lean_dec(a14);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 14 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(
                            x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        let x1 = *fx.add(1);
                        lean_free_small_object(f);
                        return func(
                            x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    14 => {
                        let func: F14 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14);
                    }
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(
                            x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        let x1 = *fx.add(1);
                        lean_inc(x1);
                        lean_dec_ref(f);
                        return func(
                            x0, x1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(
                f,
                &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14],
            )
        } else if arity < fixed + 14 {
            apply_oversat(
                f,
                &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14],
            )
        } else {
            fix_args(
                f,
                &[a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14],
            )
        }
    }
}

#[inline(always)]
unsafe fn apply_15_raw(
    f: O,
    a1: O,
    a2: O,
    a3: O,
    a4: O,
    a5: O,
    a6: O,
    a7: O,
    a8: O,
    a9: O,
    a10: O,
    a11: O,
    a12: O,
    a13: O,
    a14: O,
    a15: O,
) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_15`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            lean_dec(a6);
            lean_dec(a7);
            lean_dec(a8);
            lean_dec(a9);
            lean_dec(a10);
            lean_dec(a11);
            lean_dec(a12);
            lean_dec(a13);
            lean_dec(a14);
            lean_dec(a15);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 15 {
            let fx = lean_closure_arg_cptr(f);
            if lean_is_exclusive(f) {
                match arity {
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(
                            a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_free_small_object(f);
                        return func(
                            x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    15 => {
                        let func: F15 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(
                            a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                        );
                    }
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        let x0 = *fx.add(0);
                        lean_inc(x0);
                        lean_dec_ref(f);
                        return func(
                            x0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(
                f,
                &[
                    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                ],
            )
        } else if arity < fixed + 15 {
            apply_oversat(
                f,
                &[
                    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                ],
            )
        } else {
            fix_args(
                f,
                &[
                    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                ],
            )
        }
    }
}

#[inline(always)]
unsafe fn apply_16_raw(
    f: O,
    a1: O,
    a2: O,
    a3: O,
    a4: O,
    a5: O,
    a6: O,
    a7: O,
    a8: O,
    a9: O,
    a10: O,
    a11: O,
    a12: O,
    a13: O,
    a14: O,
    a15: O,
    a16: O,
) -> O {
    // SAFETY: `f` is an owned closure (or an erased-proof scalar) and the arguments are owned
    // (`lean_apply_16`'s contract). An exact application calls `f`'s code (arity up to 16: one
    // parameter per argument) with its fixed arguments, moved out of an exclusive `f` (freed) or
    // retained from a shared one (released); `apply_oversat` and `fix_args` consume the rest.
    unsafe {
        if lean_is_scalar(f) {
            // `f` is an erased proof
            lean_dec(a1);
            lean_dec(a2);
            lean_dec(a3);
            lean_dec(a4);
            lean_dec(a5);
            lean_dec(a6);
            lean_dec(a7);
            lean_dec(a8);
            lean_dec(a9);
            lean_dec(a10);
            lean_dec(a11);
            lean_dec(a12);
            lean_dec(a13);
            lean_dec(a14);
            lean_dec(a15);
            lean_dec(a16);
            return f;
        }
        let arity = lean_closure_arity(f) as usize;
        let fixed = lean_closure_num_fixed(f) as usize;
        if arity == fixed + 16 {
            if lean_is_exclusive(f) {
                match arity {
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        lean_free_small_object(f);
                        return func(
                            a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                        );
                    }
                    _ => {}
                }
            } else {
                match arity {
                    16 => {
                        let func: F16 = core::mem::transmute(lean_closure_fun(f));
                        lean_dec_ref(f);
                        return func(
                            a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                        );
                    }
                    _ => {}
                }
            }
            apply_exact_big(
                f,
                &[
                    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                ],
            )
        } else if arity < fixed + 16 {
            apply_oversat(
                f,
                &[
                    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                ],
            )
        } else {
            fix_args(
                f,
                &[
                    a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
                ],
            )
        }
    }
}

impl Owned {
    /// [`lean_apply_1`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_1(self, a1: Owned) -> Owned {
        // SAFETY: the objects as `lean_apply_1` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe { Owned::from_raw(apply_1_raw(self.into_raw(), a1.into_raw())) }
    }

    /// [`lean_apply_2`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_2(self, a1: Owned, a2: Owned) -> Owned {
        // SAFETY: the objects as `lean_apply_2` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe { Owned::from_raw(apply_2_raw(self.into_raw(), a1.into_raw(), a2.into_raw())) }
    }

    /// [`lean_apply_3`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_3(self, a1: Owned, a2: Owned, a3: Owned) -> Owned {
        // SAFETY: the objects as `lean_apply_3` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_3_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
            ))
        }
    }

    /// [`lean_apply_4`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_4(self, a1: Owned, a2: Owned, a3: Owned, a4: Owned) -> Owned {
        // SAFETY: the objects as `lean_apply_4` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_4_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
            ))
        }
    }

    /// [`lean_apply_5`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_5(self, a1: Owned, a2: Owned, a3: Owned, a4: Owned, a5: Owned) -> Owned {
        // SAFETY: the objects as `lean_apply_5` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_5_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
            ))
        }
    }

    /// [`lean_apply_6`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_6(
        self,
        a1: Owned,
        a2: Owned,
        a3: Owned,
        a4: Owned,
        a5: Owned,
        a6: Owned,
    ) -> Owned {
        // SAFETY: the objects as `lean_apply_6` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_6_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
                a6.into_raw(),
            ))
        }
    }

    /// [`lean_apply_7`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_7(
        self,
        a1: Owned,
        a2: Owned,
        a3: Owned,
        a4: Owned,
        a5: Owned,
        a6: Owned,
        a7: Owned,
    ) -> Owned {
        // SAFETY: the objects as `lean_apply_7` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_7_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
                a6.into_raw(),
                a7.into_raw(),
            ))
        }
    }

    /// [`lean_apply_8`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_8(
        self,
        a1: Owned,
        a2: Owned,
        a3: Owned,
        a4: Owned,
        a5: Owned,
        a6: Owned,
        a7: Owned,
        a8: Owned,
    ) -> Owned {
        // SAFETY: the objects as `lean_apply_8` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_8_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
                a6.into_raw(),
                a7.into_raw(),
                a8.into_raw(),
            ))
        }
    }

    /// [`lean_apply_9`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_9(
        self,
        a1: Owned,
        a2: Owned,
        a3: Owned,
        a4: Owned,
        a5: Owned,
        a6: Owned,
        a7: Owned,
        a8: Owned,
        a9: Owned,
    ) -> Owned {
        // SAFETY: the objects as `lean_apply_9` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_9_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
                a6.into_raw(),
                a7.into_raw(),
                a8.into_raw(),
                a9.into_raw(),
            ))
        }
    }

    /// [`lean_apply_10`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_10(
        self,
        a1: Owned,
        a2: Owned,
        a3: Owned,
        a4: Owned,
        a5: Owned,
        a6: Owned,
        a7: Owned,
        a8: Owned,
        a9: Owned,
        a10: Owned,
    ) -> Owned {
        // SAFETY: the objects as `lean_apply_10` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_10_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
                a6.into_raw(),
                a7.into_raw(),
                a8.into_raw(),
                a9.into_raw(),
                a10.into_raw(),
            ))
        }
    }

    /// [`lean_apply_11`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_11(
        self,
        a1: Owned,
        a2: Owned,
        a3: Owned,
        a4: Owned,
        a5: Owned,
        a6: Owned,
        a7: Owned,
        a8: Owned,
        a9: Owned,
        a10: Owned,
        a11: Owned,
    ) -> Owned {
        // SAFETY: the objects as `lean_apply_11` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_11_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
                a6.into_raw(),
                a7.into_raw(),
                a8.into_raw(),
                a9.into_raw(),
                a10.into_raw(),
                a11.into_raw(),
            ))
        }
    }

    /// [`lean_apply_12`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_12(
        self,
        a1: Owned,
        a2: Owned,
        a3: Owned,
        a4: Owned,
        a5: Owned,
        a6: Owned,
        a7: Owned,
        a8: Owned,
        a9: Owned,
        a10: Owned,
        a11: Owned,
        a12: Owned,
    ) -> Owned {
        // SAFETY: the objects as `lean_apply_12` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_12_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
                a6.into_raw(),
                a7.into_raw(),
                a8.into_raw(),
                a9.into_raw(),
                a10.into_raw(),
                a11.into_raw(),
                a12.into_raw(),
            ))
        }
    }

    /// [`lean_apply_13`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_13(
        self,
        a1: Owned,
        a2: Owned,
        a3: Owned,
        a4: Owned,
        a5: Owned,
        a6: Owned,
        a7: Owned,
        a8: Owned,
        a9: Owned,
        a10: Owned,
        a11: Owned,
        a12: Owned,
        a13: Owned,
    ) -> Owned {
        // SAFETY: the objects as `lean_apply_13` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_13_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
                a6.into_raw(),
                a7.into_raw(),
                a8.into_raw(),
                a9.into_raw(),
                a10.into_raw(),
                a11.into_raw(),
                a12.into_raw(),
                a13.into_raw(),
            ))
        }
    }

    /// [`lean_apply_14`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_14(
        self,
        a1: Owned,
        a2: Owned,
        a3: Owned,
        a4: Owned,
        a5: Owned,
        a6: Owned,
        a7: Owned,
        a8: Owned,
        a9: Owned,
        a10: Owned,
        a11: Owned,
        a12: Owned,
        a13: Owned,
        a14: Owned,
    ) -> Owned {
        // SAFETY: the objects as `lean_apply_14` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_14_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
                a6.into_raw(),
                a7.into_raw(),
                a8.into_raw(),
                a9.into_raw(),
                a10.into_raw(),
                a11.into_raw(),
                a12.into_raw(),
                a13.into_raw(),
                a14.into_raw(),
            ))
        }
    }

    /// [`lean_apply_15`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_15(
        self,
        a1: Owned,
        a2: Owned,
        a3: Owned,
        a4: Owned,
        a5: Owned,
        a6: Owned,
        a7: Owned,
        a8: Owned,
        a9: Owned,
        a10: Owned,
        a11: Owned,
        a12: Owned,
        a13: Owned,
        a14: Owned,
        a15: Owned,
    ) -> Owned {
        // SAFETY: the objects as `lean_apply_15` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_15_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
                a6.into_raw(),
                a7.into_raw(),
                a8.into_raw(),
                a9.into_raw(),
                a10.into_raw(),
                a11.into_raw(),
                a12.into_raw(),
                a13.into_raw(),
                a14.into_raw(),
                a15.into_raw(),
            ))
        }
    }

    /// [`lean_apply_16`] (spec 003 FR19).
    #[inline(always)]
    pub(crate) fn apply_16(
        self,
        a1: Owned,
        a2: Owned,
        a3: Owned,
        a4: Owned,
        a5: Owned,
        a6: Owned,
        a7: Owned,
        a8: Owned,
        a9: Owned,
        a10: Owned,
        a11: Owned,
        a12: Owned,
        a13: Owned,
        a14: Owned,
        a15: Owned,
        a16: Owned,
    ) -> Owned {
        // SAFETY: the objects as `lean_apply_16` declares them (the frame's contract);
        // owned ones passed on, the result owned.
        unsafe {
            Owned::from_raw(apply_16_raw(
                self.into_raw(),
                a1.into_raw(),
                a2.into_raw(),
                a3.into_raw(),
                a4.into_raw(),
                a5.into_raw(),
                a6.into_raw(),
                a7.into_raw(),
                a8.into_raw(),
                a9.into_raw(),
                a10.into_raw(),
                a11.into_raw(),
                a12.into_raw(),
                a13.into_raw(),
                a14.into_raw(),
                a15.into_raw(),
                a16.into_raw(),
            ))
        }
    }
}

#[abi(frame)]
pub fn lean_apply_1(f: Owned, a1: Owned) -> Owned {
    f.apply_1(a1)
}

#[abi(frame)]
pub fn lean_apply_2(f: Owned, a1: Owned, a2: Owned) -> Owned {
    f.apply_2(a1, a2)
}

#[abi(frame)]
pub fn lean_apply_3(f: Owned, a1: Owned, a2: Owned, a3: Owned) -> Owned {
    f.apply_3(a1, a2, a3)
}

#[abi(frame)]
pub fn lean_apply_4(f: Owned, a1: Owned, a2: Owned, a3: Owned, a4: Owned) -> Owned {
    f.apply_4(a1, a2, a3, a4)
}

#[abi(frame)]
pub fn lean_apply_5(f: Owned, a1: Owned, a2: Owned, a3: Owned, a4: Owned, a5: Owned) -> Owned {
    f.apply_5(a1, a2, a3, a4, a5)
}

#[abi(frame)]
pub fn lean_apply_6(
    f: Owned,
    a1: Owned,
    a2: Owned,
    a3: Owned,
    a4: Owned,
    a5: Owned,
    a6: Owned,
) -> Owned {
    f.apply_6(a1, a2, a3, a4, a5, a6)
}

#[abi(frame)]
pub fn lean_apply_7(
    f: Owned,
    a1: Owned,
    a2: Owned,
    a3: Owned,
    a4: Owned,
    a5: Owned,
    a6: Owned,
    a7: Owned,
) -> Owned {
    f.apply_7(a1, a2, a3, a4, a5, a6, a7)
}

#[abi(frame)]
pub fn lean_apply_8(
    f: Owned,
    a1: Owned,
    a2: Owned,
    a3: Owned,
    a4: Owned,
    a5: Owned,
    a6: Owned,
    a7: Owned,
    a8: Owned,
) -> Owned {
    f.apply_8(a1, a2, a3, a4, a5, a6, a7, a8)
}

#[abi(frame)]
pub fn lean_apply_9(
    f: Owned,
    a1: Owned,
    a2: Owned,
    a3: Owned,
    a4: Owned,
    a5: Owned,
    a6: Owned,
    a7: Owned,
    a8: Owned,
    a9: Owned,
) -> Owned {
    f.apply_9(a1, a2, a3, a4, a5, a6, a7, a8, a9)
}

#[abi(frame)]
pub fn lean_apply_10(
    f: Owned,
    a1: Owned,
    a2: Owned,
    a3: Owned,
    a4: Owned,
    a5: Owned,
    a6: Owned,
    a7: Owned,
    a8: Owned,
    a9: Owned,
    a10: Owned,
) -> Owned {
    f.apply_10(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10)
}

#[abi(frame)]
pub fn lean_apply_11(
    f: Owned,
    a1: Owned,
    a2: Owned,
    a3: Owned,
    a4: Owned,
    a5: Owned,
    a6: Owned,
    a7: Owned,
    a8: Owned,
    a9: Owned,
    a10: Owned,
    a11: Owned,
) -> Owned {
    f.apply_11(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11)
}

#[abi(frame)]
pub fn lean_apply_12(
    f: Owned,
    a1: Owned,
    a2: Owned,
    a3: Owned,
    a4: Owned,
    a5: Owned,
    a6: Owned,
    a7: Owned,
    a8: Owned,
    a9: Owned,
    a10: Owned,
    a11: Owned,
    a12: Owned,
) -> Owned {
    f.apply_12(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)
}

#[abi(frame)]
pub fn lean_apply_13(
    f: Owned,
    a1: Owned,
    a2: Owned,
    a3: Owned,
    a4: Owned,
    a5: Owned,
    a6: Owned,
    a7: Owned,
    a8: Owned,
    a9: Owned,
    a10: Owned,
    a11: Owned,
    a12: Owned,
    a13: Owned,
) -> Owned {
    f.apply_13(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13)
}

#[abi(frame)]
pub fn lean_apply_14(
    f: Owned,
    a1: Owned,
    a2: Owned,
    a3: Owned,
    a4: Owned,
    a5: Owned,
    a6: Owned,
    a7: Owned,
    a8: Owned,
    a9: Owned,
    a10: Owned,
    a11: Owned,
    a12: Owned,
    a13: Owned,
    a14: Owned,
) -> Owned {
    f.apply_14(a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14)
}

#[abi(frame)]
pub fn lean_apply_15(
    f: Owned,
    a1: Owned,
    a2: Owned,
    a3: Owned,
    a4: Owned,
    a5: Owned,
    a6: Owned,
    a7: Owned,
    a8: Owned,
    a9: Owned,
    a10: Owned,
    a11: Owned,
    a12: Owned,
    a13: Owned,
    a14: Owned,
    a15: Owned,
) -> Owned {
    f.apply_15(
        a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
    )
}

#[abi(frame)]
pub fn lean_apply_16(
    f: Owned,
    a1: Owned,
    a2: Owned,
    a3: Owned,
    a4: Owned,
    a5: Owned,
    a6: Owned,
    a7: Owned,
    a8: Owned,
    a9: Owned,
    a10: Owned,
    a11: Owned,
    a12: Owned,
    a13: Owned,
    a14: Owned,
    a15: Owned,
    a16: Owned,
) -> Owned {
    f.apply_16(
        a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    )
}
