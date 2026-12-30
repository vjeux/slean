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
            /// Interns the names into `st` (an overlay's: those its base holds are the base's).
            pub fn new(st: &mut impl TermsMut) -> Names {
                Names { $($field: st.mk_name_lit(slean_base::name!($s)),)* }
            }

            /// All of them.
            pub fn all(&self) -> Vec<NameId> {
                vec![$(self.$field),*]
            }
        }
    };
}

impl Names {
    /// A new store holding the names: kernels over it, and over its later versions (thawed, grown
    /// and frozen again, which keeps every id), find them all in their base.
    pub fn new_store() -> Store {
        let store = Store::new();
        Names::new(&mut store.builder());
        store
    }

    /// Whether each is of the base, whose ids stay what they are: then they're the same in every overlay over it.
    pub fn is_of_base(&self) -> bool {
        self.all().iter().all(|n| !n.is_local())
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
    alpha = "«α»",
    beta = "«β»",
    r_ = "r",
    a_ = "a",
    b_ = "b",
    f_ = "f",
    q_ = "q",
    mk_ = "mk",
    ih_suffix = "_ih",
}
