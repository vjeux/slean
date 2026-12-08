//! `Lean.MessageData` (`src/Lean/Message.lean`) and the `m!` macro, which builds messages the
//! way Lean's `m!` does: the chunks of the string left to right, empty literal chunks
//! skipped, each through `toMessageData`, joined by `++` (`MessageData.compose`) from the
//! left, and `toMessageData ""` when nothing is left.

use crate::views::{Expr, Handle, Level, List, Name, O, Syntax, own, string};
pub use lean_abi::lean::message::MessageData;

unsafe extern "C" {
    fn l_Lean_stringToMessageData(s: O) -> O;
    fn l_Lean_MessageData_ofFormat(f: O) -> O;
    fn l_Lean_MessageData_ofExpr(e: O) -> O;
    fn l_Lean_MessageData_ofName(n: O) -> O;
    fn l_Lean_MessageData_ofLevel(l: O) -> O;
    fn l_Lean_MessageData_ofSyntax(s: O) -> O;
    fn l_Lean_MessageData_ofList(l: O) -> O;
    fn l_Lean_indentExpr(e: O) -> O;
    fn l_Lean_indentD(m: O) -> O;
}

/// `Std.Format.text s` (tag 3).
pub fn format_text(s: &str) -> lean_abi::Obj {
    lean_abi::Obj::ctor(3, [lean_abi::obj::into_obj(string(s))], 0)
}

/// `toMessageData (s : String)`: `stringToMessageData` (lines joined by `Format.line`).
pub fn of_str(s: &str) -> MessageData {
    unsafe { own(l_Lean_stringToMessageData(string(s).into_raw())) }
}
/// `MessageData.ofFormat f`.
pub fn of_format(f: lean_abi::Obj) -> MessageData {
    unsafe { own(l_Lean_MessageData_ofFormat(f.into_raw())) }
}
/// `MessageData.ofFormat (Format.text s)`.
pub fn of_text(s: &str) -> MessageData {
    of_format(format_text(s))
}
pub fn of_expr(e: &Expr) -> MessageData {
    unsafe { own(l_Lean_MessageData_ofExpr(e.clone().into_raw())) }
}
pub fn of_name(n: &Name) -> MessageData {
    unsafe { own(l_Lean_MessageData_ofName(n.clone().into_raw())) }
}
pub fn of_level(l: &Level) -> MessageData {
    unsafe { own(l_Lean_MessageData_ofLevel(l.clone().into_raw())) }
}
pub fn of_syntax(s: &Syntax) -> MessageData {
    unsafe { own(l_Lean_MessageData_ofSyntax(s.clone().into_raw())) }
}
/// `MessageData.ofList msgs`.
pub fn of_list(msgs: List<MessageData>) -> MessageData {
    unsafe { own(l_Lean_MessageData_ofList(msgs.into_raw())) }
}
/// `indentExpr e`.
pub fn indent_expr(e: &Expr) -> MessageData {
    unsafe { own(l_Lean_indentExpr(e.clone().into_raw())) }
}
/// `indentD msg`.
pub fn indent_d(m: MessageData) -> MessageData {
    unsafe { own(l_Lean_indentD(m.into_raw())) }
}

/// `ToMessageData`: how an interpolated value becomes a message.
pub trait ToMessageData {
    fn to_message_data(&self) -> MessageData;
}

impl ToMessageData for MessageData {
    fn to_message_data(&self) -> MessageData {
        self.clone()
    }
}
impl ToMessageData for str {
    fn to_message_data(&self) -> MessageData {
        of_str(self)
    }
}
impl ToMessageData for String {
    fn to_message_data(&self) -> MessageData {
        of_str(self)
    }
}
impl ToMessageData for Expr {
    fn to_message_data(&self) -> MessageData {
        of_expr(self)
    }
}
impl ToMessageData for Name {
    fn to_message_data(&self) -> MessageData {
        of_name(self)
    }
}
impl ToMessageData for Level {
    fn to_message_data(&self) -> MessageData {
        of_level(self)
    }
}
impl ToMessageData for Syntax {
    fn to_message_data(&self) -> MessageData {
        of_syntax(self)
    }
}
impl ToMessageData for usize {
    /// Through `ToFormat Nat`: `Format.text (toString n)`.
    fn to_message_data(&self) -> MessageData {
        of_text(&self.to_string())
    }
}
impl ToMessageData for bool {
    /// Through `ToFormat Bool`: `Format.text (toString b)`.
    fn to_message_data(&self) -> MessageData {
        of_text(if *self { "true" } else { "false" })
    }
}
impl<T: ToMessageData> ToMessageData for [T] {
    /// `ToMessageData (Array α)`: `MessageData.ofList` of the elements' messages.
    fn to_message_data(&self) -> MessageData {
        let mut l = List::nil();
        for x in self.iter().rev() {
            l = List::cons(x.to_message_data(), l);
        }
        of_list(l)
    }
}
impl<T: ToMessageData + ?Sized> ToMessageData for &T {
    fn to_message_data(&self) -> MessageData {
        (**self).to_message_data()
    }
}

/// One step of `m!`: appends `chunk` to the message built so far.
pub fn push_chunk(acc: &mut Option<MessageData>, chunk: MessageData) {
    *acc = Some(match acc.take() {
        None => chunk,
        Some(a) => MessageData::compose(a, chunk),
    });
}

/// `m!`, Lean's message interpolation: `m!("type expected", indent_expr(&e))` is
/// `m!"type expected{indentExpr e}"`. String literals are the literal chunks (an empty one is
/// skipped, as Lean skips empty chunks); every other argument is interpolated through
/// [`ToMessageData`].
#[macro_export]
macro_rules! m_old {
    () => { $crate::message::of_str("") };
    (@chunks $acc:ident;) => {};
    (@chunks $acc:ident; $l:literal $(, $($rest:tt)*)?) => {
        if !str::is_empty($l) {
            $crate::message::push_chunk(&mut $acc, $crate::message::of_str($l));
        }
        $crate::m_old!(@chunks $acc; $($($rest)*)?);
    };
    (@chunks $acc:ident; $e:expr $(, $($rest:tt)*)?) => {
        $crate::message::push_chunk(&mut $acc, $crate::message::ToMessageData::to_message_data(&$e));
        $crate::m_old!(@chunks $acc; $($($rest)*)?);
    };
    ($($rest:tt)+) => {{
        let mut acc: Option<$crate::message::MessageData> = None;
        $crate::m_old!(@chunks acc; $($rest)+);
        acc.unwrap_or_else(|| $crate::message::of_str(""))
    }};
}

unsafe extern "C" {
    fn l_Lean_MessageData_arrayExpr_toMessageData(es: O, i: O, acc: O) -> O;
}

/// `(es : MessageData)` for `es : Array Expr` (the `Coe (Array Expr) MessageData` instance):
/// `#[e₁, e₂, ...]`.
pub fn of_array_expr(es: &lean_abi::Array<Expr>) -> MessageData {
    unsafe {
        own(l_Lean_MessageData_arrayExpr_toMessageData(
            es.as_raw(),
            slean_rt::lean::lean_box(0),
            of_text("#[").into_raw(),
        ))
    }
}
