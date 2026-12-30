//! `Lean.MessageData` (`src/Lean/Message.lean`) and the `m!` macro, which builds messages as
//! Lean's `m!` does: the chunks of the string left to right, empty literal chunks skipped, each
//! through `toMessageData`, joined by `++` (`MessageData.compose`) from the left, and
//! `toMessageData ""` when nothing is left.

use super::imports as lean;
use super::views::*;
pub use lean_types::lean::message::MessageData;

/// `Std.Format.text s`.
pub fn format_text(s: LString) -> Format {
    Format::text(s)
}

/// `toMessageData (s : String)`: `stringToMessageData` (lines joined by `Format.line`).
pub fn of_str(s: &str) -> MessageData {
    lean::string_to_message_data(LString::new(s))
}

/// `MessageData.ofFormat (Format.text s)`.
pub fn of_text(s: &str) -> MessageData {
    of_text_string(LString::new(s))
}

/// `MessageData.ofFormat (Format.text s)`.
pub fn of_text_string(s: LString) -> MessageData {
    lean::message_data_of_format(format_text(s))
}

/// `MessageData.ofFormat f`.
pub fn of_format(f: Format) -> MessageData {
    lean::message_data_of_format(f)
}

pub fn of_expr(e: &Expr) -> MessageData {
    lean::message_data_of_expr(e.clone())
}

pub fn of_name(n: &Name) -> MessageData {
    lean::message_data_of_name(n.clone())
}

pub fn of_level(l: &Level) -> MessageData {
    lean::message_data_of_level(l.clone())
}

pub fn of_syntax(s: &Syntax) -> MessageData {
    lean::message_data_of_syntax(s.clone())
}

/// `MessageData.ofList msgs`.
pub fn of_list(msgs: List<MessageData>) -> MessageData {
    lean::message_data_of_list(msgs)
}

/// `indentExpr e`.
pub fn indent_expr(e: &Expr) -> MessageData {
    lean::indent_expr(e.clone())
}

/// `indentD msg`.
pub fn indent_d(m: MessageData) -> MessageData {
    lean::indent_d(m)
}

/// `(es : MessageData)` for `es : Array Expr` (the `Coe (Array Expr) MessageData` instance):
/// `#[e₁, e₂, ...]`.
pub fn of_array_expr(es: &LArray<Expr>) -> MessageData {
    lean::message_data_array_expr_to_message_data(es, Nat::small(0), of_text("#["))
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

impl ToMessageData for lean_obj::Nat {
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

impl<T: ToMessageData + ?Sized> ToMessageData for &T {
    fn to_message_data(&self) -> MessageData {
        (**self).to_message_data()
    }
}

/// The messages `parts`, one behind the other (`++`), as Lean's `m!` puts its chunks together: `""` for none.
pub fn cat(parts: impl IntoIterator<Item = MessageData>) -> MessageData {
    let all = parts.into_iter().reduce(MessageData::compose);
    all.unwrap_or_else(|| of_str(""))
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
macro_rules! m {
    () => { $crate::core::rt::message::of_str("") };
    (@chunks $acc:ident;) => {};
    (@chunks $acc:ident; $l:literal $(, $($rest:tt)*)?) => {
        if !str::is_empty($l) {
            $crate::core::rt::message::push_chunk(&mut $acc, $crate::core::rt::message::of_str($l));
        }
        $crate::m!(@chunks $acc; $($($rest)*)?);
    };
    (@chunks $acc:ident; $e:expr $(, $($rest:tt)*)?) => {
        $crate::core::rt::message::push_chunk(
            &mut $acc,
            $crate::core::rt::message::ToMessageData::to_message_data(&$e),
        );
        $crate::m!(@chunks $acc; $($($rest)*)?);
    };
    ($($rest:tt)+) => {{
        let mut acc: Option<$crate::core::rt::message::MessageData> = None;
        $crate::m!(@chunks acc; $($rest)+);
        acc.unwrap_or_else(|| $crate::core::rt::message::of_str(""))
    }};
}
