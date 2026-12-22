//! Names and expressions the kernel refers to by name.

use slean_term::*;

macro_rules! names {
    ($($field:ident = $s:literal),* $(,)?) => {
        /// The well-known names of one store view.
        #[derive(Clone, Debug)]
        pub struct Names {
            $(
                #[doc = $s]
                pub $field: NameId,
            )*
        }

        impl Names {
            /// Interns the names into `st`.
            pub fn new(st: &mut impl TermsMut) -> Names {
                Names { $($field: st.mk_name_from_dotted($s),)* }
            }

            /// The names of the overlay `st`: those its base holds as the base's
            /// ([`Names::of_base`]), the others interned into `st`.
            pub fn of_local(st: &mut Local<'_>) -> Names {
                let known = Names::of_base(st.base());
                Names {
                    $($field: if known.$field.0 & LOCAL_BIT == 0 {
                        known.$field
                    } else {
                        st.mk_name_from_dotted($s)
                    },)*
                }
            }
        }
    };
}

impl Names {
    /// A new store holding the names (spec 014 FR58): kernels over it, and over its later
    /// versions (thawed, grown and frozen again, which keeps every id), find them all in their
    /// base.
    pub fn new_store() -> Store {
        let store = Store::new();
        Names::new(&mut store.builder());
        store
    }

    /// spec 014 FR58: the names as the frozen store `base` holds them (an overlay's id for one it
    /// does not), looked up once per store ([`Frozen::memo`]): a kernel made for each
    /// declaration (Lean's `addDecl`) or session copies them instead of interning its dotted
    /// names again, 47 K instructions each time.
    pub fn of_base(base: &Frozen) -> &Names {
        let slot = base.memo().get_or_init(|| {
            let mut l = base.local();
            Box::new(Names::new(&mut l))
        });
        slot.downcast_ref::<Names>()
            .expect("a frozen store's memo holds the kernel's names")
    }
}

names! {
    nat = "Nat",
    nat_zero = "Nat.zero",
    nat_succ = "Nat.succ",
    nat_add = "Nat.add",
    nat_sub = "Nat.sub",
    nat_mul = "Nat.mul",
    nat_pow = "Nat.pow",
    nat_gcd = "Nat.gcd",
    nat_mod = "Nat.mod",
    nat_div = "Nat.div",
    nat_beq = "Nat.beq",
    nat_ble = "Nat.ble",
    nat_land = "Nat.land",
    nat_lor = "Nat.lor",
    nat_xor = "Nat.xor",
    nat_shift_left = "Nat.shiftLeft",
    nat_shift_right = "Nat.shiftRight",
    bool_ = "Bool",
    bool_true = "Bool.true",
    bool_false = "Bool.false",
    string = "String",
    string_of_list = "String.ofList",
    string_of_byte_array = "String.ofByteArray",
    byte_array = "ByteArray",
    byte_array_mk = "ByteArray.mk",
    byte_array_is_valid_utf8 = "ByteArray.IsValidUTF8",
    byte_array_is_valid_utf8_intro = "ByteArray.IsValidUTF8.intro",
    list_utf8_encode = "List.utf8Encode",
    array = "Array",
    uint8 = "UInt8",
    nat_pred = "Nat.pred",
    char_ = "Char",
    char_of_nat = "Char.ofNat",
    list = "List",
    list_nil = "List.nil",
    list_cons = "List.cons",
    eq = "Eq",
    quot = "Quot",
    quot_mk = "Quot.mk",
    quot_lift = "Quot.lift",
    quot_ind = "Quot.ind",
    opt_param = "optParam",
    auto_param = "autoParam",
    out_param = "outParam",
    semi_out_param = "semiOutParam",
    eager_reduce = "eagerReduce",
    lean_reduce_bool = "Lean.reduceBool",
    lean_reduce_nat = "Lean.reduceNat",
    nested = "_nested",
    rec_ = "rec",
    motive = "motive",
    t_ = "t",
    u_ = "u",
    v_ = "v",
    alpha = "α",
    beta = "β",
    r_ = "r",
    a_ = "a",
    b_ = "b",
    f_ = "f",
    q_ = "q",
    mk_ = "mk",
    ih_suffix = "_ih",
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 014 FR58: an overlay's names are the base's where the base holds them, looked up
    /// once per frozen store, and interned into the overlay where it does not: the ids
    /// interning every dotted name finds.
    #[test]
    fn an_overlay_s_names_are_the_ones_interning_finds() {
        let store = Store::new();
        {
            let mut b = store.builder();
            b.mk_name_from_dotted("Nat.add");
            b.mk_name_from_dotted("Eq");
        }
        let frozen = store.freeze();
        let (mut a, mut b) = (frozen.local(), frozen.local());
        let copied = Names::of_local(&mut a);
        let interned = Names::new(&mut b);
        assert_eq!(copied.nat_add, interned.nat_add);
        assert_eq!(copied.nat, interned.nat);
        assert_eq!(copied.eq, interned.eq);
        assert_eq!(copied.nat_add.0 & LOCAL_BIT, 0, "the base holds `Nat.add`");
        assert_ne!(
            copied.quot.0 & LOCAL_BIT,
            0,
            "the base does not hold `Quot`"
        );
        assert_eq!(a.name_to_string(copied.quot), "Quot");
        assert_eq!(a.name_to_string(copied.quot_mk), "Quot.mk");
        assert!(
            std::ptr::eq(Names::of_base(&frozen), Names::of_base(&frozen)),
            "looked up once per store"
        );
        // Thawed, grown with `Quot` and frozen again: the names looked up before stay, and the
        // overlay's `Quot` is the store's now.
        let nat_add = copied.nat_add;
        drop((a, b));
        let store = frozen.thaw().ok().expect("a heap store thaws");
        let quot = store.builder().mk_name_from_dotted("Quot");
        let frozen = store.freeze();
        let mut c = frozen.local();
        let again = Names::of_local(&mut c);
        assert_eq!(again.quot, quot);
        assert_eq!(again.nat_add, nat_add);
        // A store made with the names holds them all.
        let full = Names::new_store().freeze();
        let names = Names::of_local(&mut full.local());
        assert_eq!(names.quot.0 & LOCAL_BIT, 0);
        assert_eq!(names.ih_suffix.0 & LOCAL_BIT, 0);
    }
}
