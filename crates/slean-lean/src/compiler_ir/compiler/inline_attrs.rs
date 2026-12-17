//! Port of `Lean.Compiler.InlineAttrs` (`src/Lean/Compiler/InlineAttrs.lean`): the inlining
//! attributes' queries. The attributes' registration and its validation (`isValidMacroInline`,
//! in `CoreM` with `Meta.isRecursiveDefinition`) stay Lean's.

use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::{Except, Name};
use lean_types::lean::attributes::EnumAttributes;
use lean_types::lean::compiler::inline_attrs::InlineAttributeKind;
use lean_types::lean::environment::LeanEnvironment;
use lean_types::{Boxed, BoxedApi, Option as LOption, OptionApi};

/// `Lean.Compiler.InlineAttributeKind.toAttrString` (private).
pub fn inline_attribute_kind_to_attr_string(k: InlineAttributeKind) -> &'static str {
    match k {
        InlineAttributeKind::Inline => "inline",
        InlineAttributeKind::Noinline => "noinline",
        InlineAttributeKind::MacroInline => "macro_inline",
        InlineAttributeKind::InlineIfReduce => "inline_if_reduce",
        InlineAttributeKind::AlwaysInline => "always_inline",
    }
}

/// `Lean.Compiler.setInlineAttribute`: `inlineAttrs.setValue env declName kind`.
#[lean_obj::lean_export("Lean.Compiler.setInlineAttribute", boxed, repr(x2 = u8))]
pub fn set_inline_attribute(
    env: LeanEnvironment,
    decl_name: Name,
    kind: InlineAttributeKind,
) -> Except<LString, LeanEnvironment> {
    crate::env::attributes::enum_set_value(
        crate::compiler_ir::recast(
            crate::lean_globals::lean::compiler::inline_attrs::INLINE_ATTRS
                .get()
                .clone(),
        ),
        env,
        decl_name,
        Boxed::new(kind).into_obj(),
    )
}

/// The attribute's value, unboxed.
fn inline_value(env: LeanEnvironment, decl_name: Name) -> Option<InlineAttributeKind> {
    let attr = EnumAttributes::<Obj>::from_obj(
        crate::lean_globals::lean::compiler::inline_attrs::INLINE_ATTRS
            .get()
            .as_obj()
            .clone(),
    );
    let r = crate::env::attributes::get_value(
        crate::compiler_ir::unused_inhabited(),
        attr,
        env,
        decl_name,
    );
    r.get()
        .and_then(|v| v.unbox())
        .map(|v| InlineAttributeKind::from_repr(v as u8))
}

/// `Lean.Compiler.getInlineAttribute?`: `inlineAttrs.getValue env declName`.
#[lean_obj::lean_export("Lean.Compiler.getInlineAttribute?")]
pub fn get_inline_attribute_q(
    env: LeanEnvironment,
    decl_name: Name,
) -> LOption<Boxed<InlineAttributeKind>> {
    LOption::from_option(inline_value(env, decl_name).map(Boxed::new))
}

/// `Lean.Compiler.hasInlineAttrCore` (private).
#[lean_obj::lean_export("_private.Lean.Compiler.InlineAttrs.0.Lean.Compiler.hasInlineAttrCore", boxed, repr(x1 = u8))]
pub fn has_inline_attr_core(
    env: LeanEnvironment,
    kind: InlineAttributeKind,
    decl_name: Name,
) -> bool {
    inline_value(env, decl_name) == Some(kind)
}

/// `Lean.Compiler.hasInlineAttribute`.
#[lean_obj::lean_export("Lean.Compiler.hasInlineAttribute", boxed)]
pub fn has_inline_attribute(env: LeanEnvironment, decl_name: Name) -> bool {
    has_inline_attr_core(env, InlineAttributeKind::Inline, decl_name)
}

/// `Lean.Compiler.hasInlineIfReduceAttribute`.
#[lean_obj::lean_export("Lean.Compiler.hasInlineIfReduceAttribute", boxed)]
pub fn has_inline_if_reduce_attribute(env: LeanEnvironment, decl_name: Name) -> bool {
    has_inline_attr_core(env, InlineAttributeKind::InlineIfReduce, decl_name)
}

/// `Lean.Compiler.hasNoInlineAttribute`.
#[lean_obj::lean_export("Lean.Compiler.hasNoInlineAttribute", boxed)]
pub fn has_no_inline_attribute(env: LeanEnvironment, decl_name: Name) -> bool {
    has_inline_attr_core(env, InlineAttributeKind::Noinline, decl_name)
}

/// `Lean.Compiler.hasMacroInlineAttribute`.
#[lean_obj::lean_export("Lean.Compiler.hasMacroInlineAttribute", boxed)]
pub fn has_macro_inline_attribute(env: LeanEnvironment, decl_name: Name) -> bool {
    has_inline_attr_core(env, InlineAttributeKind::MacroInline, decl_name)
}

/// `Lean.Compiler.hasAlwaysInlineAttribute`.
#[lean_obj::lean_export("Lean.Compiler.hasAlwaysInlineAttribute", boxed)]
pub fn has_always_inline_attribute(env: LeanEnvironment, decl_name: Name) -> bool {
    has_inline_attr_core(env, InlineAttributeKind::AlwaysInline, decl_name)
}
