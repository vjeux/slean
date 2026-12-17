//! Port of `Lean.Compiler.IR.ToIRType` (`src/Lean/Compiler/IR/ToIRType.lean`): IR types of LCNF's
//! impure types and of type names.

use lean_obj::Obj;
use lean_types::ListApi;
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::compiler::ir::basic::{IRType, IRTypeApi};
use lean_types::lean::expr::{Expr, ExprView};

/// The impure types of LCNF (`Lean.Compiler.LCNF.ImpureType`'s match patterns).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImpureType {
    Float,
    Float32,
    Uint8,
    Uint16,
    Uint32,
    Uint64,
    Usize,
    Erased,
    Object,
    Tobject,
    Tagged,
    Void,
}

/// The single string component of a name with one component.
pub(crate) fn name1(n: &Name) -> Option<&str> {
    match n.view() {
        NameView::Str { pre, str } if matches!(pre.view(), NameView::Anonymous) => {
            Some(str.as_str())
        }
        _ => None,
    }
}

/// The impure type of a type name (`Float`, ..., `obj`, `tobj`, `tagged`, `lcVoid`).
pub fn impure_type_of_name(n: &Name) -> Option<ImpureType> {
    Some(match name1(n)? {
        "Float" => ImpureType::Float,
        "Float32" => ImpureType::Float32,
        "UInt8" => ImpureType::Uint8,
        "UInt16" => ImpureType::Uint16,
        "UInt32" => ImpureType::Uint32,
        "UInt64" => ImpureType::Uint64,
        "USize" => ImpureType::Usize,
        "lcErased" => ImpureType::Erased,
        "obj" => ImpureType::Object,
        "tobj" => ImpureType::Tobject,
        "tagged" => ImpureType::Tagged,
        "lcVoid" => ImpureType::Void,
        _ => return None,
    })
}

/// The impure type an expression is (`.const n []` for one of `ImpureType`'s patterns).
pub fn impure_type(e: &Expr) -> Option<ImpureType> {
    match e.view() {
        ExprView::Const { decl_name, us } if us.is_nil() => impure_type_of_name(decl_name),
        _ => None,
    }
}

/// The IR type of an impure type.
pub fn ir_type_of(t: ImpureType) -> IRType {
    match t {
        ImpureType::Float => IRType::float(),
        ImpureType::Float32 => IRType::float32(),
        ImpureType::Uint8 => IRType::uint8(),
        ImpureType::Uint16 => IRType::uint16(),
        ImpureType::Uint32 => IRType::uint32(),
        ImpureType::Uint64 => IRType::uint64(),
        ImpureType::Usize => IRType::usize(),
        ImpureType::Erased => IRType::erased(),
        ImpureType::Object => IRType::object(),
        ImpureType::Tobject => IRType::tobject(),
        ImpureType::Tagged => IRType::tagged(),
        ImpureType::Void => IRType::void(),
    }
}

/// `unreachable!` at `IRType` (its default, `float`).
fn unreachable_ir_type(decl: &str, line: u32) -> IRType {
    crate::compiler_ir::panic_at(
        IRType::float(),
        decl,
        "Lean.Compiler.IR.ToIRType",
        line,
        9,
        "unreachable code has been reached",
    )
}

/// `Lean.IR.nameToIRType` (`USize` is not one of its names).
#[lean_obj::lean_export("Lean.IR.nameToIRType", boxed)]
pub fn name_to_ir_type(n: &Name) -> IRType {
    match impure_type_of_name(n) {
        Some(ImpureType::Usize) | None => unreachable_ir_type("Lean.IR.nameToIRType", 32),
        Some(t) => ir_type_of(t),
    }
}

/// `Lean.IR.toIRType`: the IR type of an impure LCNF type.
#[lean_obj::lean_export("Lean.IR.toIRType", boxed)]
pub fn to_ir_type(ty: &Expr) -> IRType {
    match impure_type(ty) {
        Some(t) => ir_type_of(t),
        None => unreachable_ir_type("Lean.IR.toIRType", 49),
    }
}

#[allow(dead_code)]
fn _obj(_: Obj) {}
