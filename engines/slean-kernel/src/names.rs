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
    /// A new store holding the names (spec 014 FR58).
    pub fn new_store() -> Store {
        let store = Store::new();
        Names::new(&mut store.builder());
        store
    }

    /// spec 014 FR58: the names as the frozen store `base` holds them, looked up once per store.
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
    hadd_hadd = "HAdd.hAdd",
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
    byte_array_mk = "ByteArray.mk",
    byte_array_is_valid_utf8 = "ByteArray.IsValidUTF8",
    byte_array_is_valid_utf8_intro = "ByteArray.IsValidUTF8.intro",
    list_utf8_encode = "List.utf8Encode",
    nat_pred = "Nat.pred",
    byte_array = "ByteArray",
    byte_array_size = "ByteArray.size",
    byte_array_get_as_nat = "ByteArray.getAsNat!",
    array = "Array",
    array_mk = "Array.mk",
    uint8 = "UInt8",
    uint8_of_nat = "UInt8.ofNat",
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
