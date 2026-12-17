//! spec 016 FR68: the layout tests of the modules `cargo xtask migrate-types-to-macro` moved to
//! `#[lean_struct]`/`#[lean_enum]`: each type's objects, built through the macros' constructors,
//! hold their fields where abi-gen's generated views put them (written by the migration from the
//! views' places, which lean-layout recomputed from the fields' types).

/// Lean module `Lean.Message`.
mod lean_message {
    use crate::lean::message::*;

    /// spec 016 FR68: `Lean.BaseMessage` (`#[lean_struct]`) lays out its constructor where abi-gen's view did:
    /// tag 0, shape(5, 3) (its scalar area allocated in 8-byte words), each field at the view's
    /// place, read back by its getter.
    #[test]
    fn lean_base_message_layout() {
        let x = <BaseMessage<lean_obj::Obj> as BaseMessageApi<lean_obj::Obj>>::mk(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(102)),
            true,
            <MessageSeverity>::from_repr(1),
            false,
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(106)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(107)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (0, 5, 8));
        assert!(c.has_shape(5, 3));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(lean_obj::Value::as_obj(x.file_name()).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.pos()).unbox(), Some(101));
        assert_eq!(c.field(2).unbox(), Some(102));
        assert_eq!(lean_obj::Value::as_obj(x.end_pos()).unbox(), Some(102));
        assert_eq!(c.u8(0), 1);
        assert!(x.keep_full_range());
        assert_eq!(c.u8(1), 1);
        assert_eq!(x.severity() as u8, 1);
        assert_eq!(c.u8(2), 0);
        assert!(!x.is_silent());
        assert_eq!(c.field(3).unbox(), Some(106));
        assert_eq!(lean_obj::Value::as_obj(x.caption()).unbox(), Some(106));
        assert_eq!(c.field(4).unbox(), Some(107));
        assert_eq!(lean_obj::Value::as_obj(x.data()).unbox(), Some(107));
        let x = x.with_file_name(lean_obj::Value::from_obj(lean_obj::Obj::boxed(200)));
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!(c.field(0).unbox(), Some(200));
        assert_eq!(lean_obj::Value::as_obj(x.file_name()).unbox(), Some(200));
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.pos()).unbox(), Some(101));
        assert_eq!(c.field(2).unbox(), Some(102));
        assert_eq!(lean_obj::Value::as_obj(x.end_pos()).unbox(), Some(102));
        assert_eq!(c.u8(0), 1);
        assert!(x.keep_full_range());
        assert_eq!(c.u8(1), 1);
        assert_eq!(x.severity() as u8, 1);
        assert_eq!(c.u8(2), 0);
        assert!(!x.is_silent());
        assert_eq!(c.field(3).unbox(), Some(106));
        assert_eq!(lean_obj::Value::as_obj(x.caption()).unbox(), Some(106));
        assert_eq!(c.field(4).unbox(), Some(107));
        assert_eq!(lean_obj::Value::as_obj(x.data()).unbox(), Some(107));
    }

    /// spec 016 FR68: `Lean.MessageData` (`#[lean_enum]`) builds each constructor where abi-gen's view did: a
    /// nullary one boxed, the others of the view's tag and shape, each field at the view's place.
    #[test]
    fn lean_message_data_layout() {
        let x = <MessageData as MessageDataApi>::of_format_with_infos(lean_obj::Value::from_obj(
            lean_obj::Obj::boxed(100),
        ));
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (0, 1, 0));
        assert!(c.has_shape(1, 0));
        assert!(matches!(
            x.view(),
            MessageDataView::OfFormatWithInfos { .. }
        ));
        assert_eq!(c.field(0).unbox(), Some(100));
        let x = <MessageData as MessageDataApi>::of_goal(lean_obj::Value::from_obj(
            lean_obj::Obj::boxed(100),
        ));
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (1, 1, 0));
        assert!(c.has_shape(1, 0));
        assert!(matches!(x.view(), MessageDataView::OfGoal { .. }));
        assert_eq!(c.field(0).unbox(), Some(100));
        let x = <MessageData as MessageDataApi>::of_widget(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (2, 2, 0));
        assert!(c.has_shape(2, 0));
        assert!(matches!(x.view(), MessageDataView::OfWidget { .. }));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        let x = <MessageData as MessageDataApi>::with_context(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (3, 2, 0));
        assert!(c.has_shape(2, 0));
        assert!(matches!(x.view(), MessageDataView::WithContext { .. }));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        let x = <MessageData as MessageDataApi>::with_naming_context(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (4, 2, 0));
        assert!(c.has_shape(2, 0));
        assert!(matches!(
            x.view(),
            MessageDataView::WithNamingContext { .. }
        ));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        let x = <MessageData as MessageDataApi>::nest(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (5, 2, 0));
        assert!(c.has_shape(2, 0));
        assert!(matches!(x.view(), MessageDataView::Nest { .. }));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        let x = <MessageData as MessageDataApi>::group(lean_obj::Value::from_obj(
            lean_obj::Obj::boxed(100),
        ));
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (6, 1, 0));
        assert!(c.has_shape(1, 0));
        assert!(matches!(x.view(), MessageDataView::Group { .. }));
        assert_eq!(c.field(0).unbox(), Some(100));
        let x = <MessageData as MessageDataApi>::compose(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (7, 2, 0));
        assert!(c.has_shape(2, 0));
        assert!(matches!(x.view(), MessageDataView::Compose { .. }));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        let x = <MessageData as MessageDataApi>::tagged(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (8, 2, 0));
        assert!(c.has_shape(2, 0));
        assert!(matches!(x.view(), MessageDataView::Tagged { .. }));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        let x = <MessageData as MessageDataApi>::trace(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(102)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (9, 3, 0));
        assert!(c.has_shape(3, 0));
        assert!(matches!(x.view(), MessageDataView::Trace { .. }));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(c.field(2).unbox(), Some(102));
        let x = <MessageData as MessageDataApi>::of_lazy(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (10, 2, 0));
        assert!(c.has_shape(2, 0));
        assert!(matches!(x.view(), MessageDataView::OfLazy { .. }));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        let x = <MessageData as MessageDataApi>::of_originating_syntax(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (11, 2, 0));
        assert!(c.has_shape(2, 0));
        assert!(matches!(
            x.view(),
            MessageDataView::OfOriginatingSyntax { .. }
        ));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
    }

    /// spec 016 FR68: `Lean.MessageDataContext` (`#[lean_struct]`) lays out its constructor where abi-gen's view did:
    /// tag 0, shape(4, 0) (its scalar area allocated in 8-byte words), each field at the view's
    /// place, read back by its getter.
    #[test]
    fn lean_message_data_context_layout() {
        let x = <MessageDataContext as MessageDataContextApi>::mk(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(102)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(103)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (0, 4, 0));
        assert!(c.has_shape(4, 0));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(lean_obj::Value::as_obj(x.env()).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.mctx()).unbox(), Some(101));
        assert_eq!(c.field(2).unbox(), Some(102));
        assert_eq!(lean_obj::Value::as_obj(x.lctx()).unbox(), Some(102));
        assert_eq!(c.field(3).unbox(), Some(103));
        assert_eq!(lean_obj::Value::as_obj(x.opts()).unbox(), Some(103));
        let x = x.with_env(lean_obj::Value::from_obj(lean_obj::Obj::boxed(200)));
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!(c.field(0).unbox(), Some(200));
        assert_eq!(lean_obj::Value::as_obj(x.env()).unbox(), Some(200));
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.mctx()).unbox(), Some(101));
        assert_eq!(c.field(2).unbox(), Some(102));
        assert_eq!(lean_obj::Value::as_obj(x.lctx()).unbox(), Some(102));
        assert_eq!(c.field(3).unbox(), Some(103));
        assert_eq!(lean_obj::Value::as_obj(x.opts()).unbox(), Some(103));
    }

    /// spec 016 FR68: `Lean.MessageLog` (`#[lean_struct]`) lays out its constructor where abi-gen's view did:
    /// tag 0, shape(3, 0) (its scalar area allocated in 8-byte words), each field at the view's
    /// place, read back by its getter.
    #[test]
    fn lean_message_log_layout() {
        let x = <MessageLog as MessageLogApi>::mk(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(102)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (0, 3, 0));
        assert!(c.has_shape(3, 0));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(lean_obj::Value::as_obj(x.reported()).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.unreported()).unbox(), Some(101));
        assert_eq!(c.field(2).unbox(), Some(102));
        assert_eq!(lean_obj::Value::as_obj(x.logged_kinds()).unbox(), Some(102));
        let x = x.with_reported(lean_obj::Value::from_obj(lean_obj::Obj::boxed(200)));
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!(c.field(0).unbox(), Some(200));
        assert_eq!(lean_obj::Value::as_obj(x.reported()).unbox(), Some(200));
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.unreported()).unbox(), Some(101));
        assert_eq!(c.field(2).unbox(), Some(102));
        assert_eq!(lean_obj::Value::as_obj(x.logged_kinds()).unbox(), Some(102));
    }

    /// spec 016 FR68: `Lean.MessageSeverity` (`#[lean_enum]`) is an enumeration of `u8` constructor indices.
    #[test]
    fn lean_message_severity_indices() {
        assert_eq!(
            core::mem::size_of::<MessageSeverity>(),
            core::mem::size_of::<u8>()
        );
        assert_eq!(MessageSeverity::Information as u8, 0);
        assert_eq!(MessageSeverity::from_repr(0), MessageSeverity::Information);
        assert_eq!(
            <MessageSeverity as crate::BoxedScalar>::from_bits(0),
            MessageSeverity::Information
        );
        assert_eq!(MessageSeverity::Warning as u8, 1);
        assert_eq!(MessageSeverity::from_repr(1), MessageSeverity::Warning);
        assert_eq!(
            <MessageSeverity as crate::BoxedScalar>::from_bits(1),
            MessageSeverity::Warning
        );
        assert_eq!(MessageSeverity::Error as u8, 2);
        assert_eq!(MessageSeverity::from_repr(2), MessageSeverity::Error);
        assert_eq!(
            <MessageSeverity as crate::BoxedScalar>::from_bits(2),
            MessageSeverity::Error
        );
    }

    /// spec 016 FR68: `Lean.NamingContext` (`#[lean_struct]`) lays out its constructor where abi-gen's view did:
    /// tag 0, shape(2, 0) (its scalar area allocated in 8-byte words), each field at the view's
    /// place, read back by its getter.
    #[test]
    fn lean_naming_context_layout() {
        let x = <NamingContext as NamingContextApi>::mk(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (0, 2, 0));
        assert!(c.has_shape(2, 0));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(
            lean_obj::Value::as_obj(x.curr_namespace()).unbox(),
            Some(100)
        );
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.open_decls()).unbox(), Some(101));
        let x = x.with_curr_namespace(lean_obj::Value::from_obj(lean_obj::Obj::boxed(200)));
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!(c.field(0).unbox(), Some(200));
        assert_eq!(
            lean_obj::Value::as_obj(x.curr_namespace()).unbox(),
            Some(200)
        );
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.open_decls()).unbox(), Some(101));
    }

    /// spec 016 FR68: `Lean.SerialMessage` (`#[lean_struct]`) lays out its constructor where abi-gen's view did:
    /// tag 0, shape(2, 0) (its scalar area allocated in 8-byte words), each field at the view's
    /// place, read back by its getter.
    #[test]
    fn lean_serial_message_layout() {
        let x = <SerialMessage as SerialMessageApi>::mk(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (0, 2, 0));
        assert!(c.has_shape(2, 0));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(
            lean_obj::Value::as_obj(x.to_base_message()).unbox(),
            Some(100)
        );
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.kind()).unbox(), Some(101));
        let x = x.with_to_base_message(lean_obj::Value::from_obj(lean_obj::Obj::boxed(200)));
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!(c.field(0).unbox(), Some(200));
        assert_eq!(
            lean_obj::Value::as_obj(x.to_base_message()).unbox(),
            Some(200)
        );
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.kind()).unbox(), Some(101));
    }

    /// spec 016 FR68: `Lean.TraceData` (`#[lean_struct]`) lays out its constructor where abi-gen's view did:
    /// tag 0, shape(3, 17) (its scalar area allocated in 8-byte words), each field at the view's
    /// place, read back by its getter.
    #[test]
    fn lean_trace_data_layout() {
        let x = <TraceData as TraceDataApi>::mk(
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(100)),
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(101)),
            2.5f64,
            3.5f64,
            true,
            lean_obj::Value::from_obj(lean_obj::Obj::boxed(105)),
        );
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!((c.tag(), c.num_objs(), c.scalar_size()), (0, 3, 24));
        assert!(c.has_shape(3, 17));
        assert_eq!(c.field(0).unbox(), Some(100));
        assert_eq!(lean_obj::Value::as_obj(x.cls()).unbox(), Some(100));
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.result_q()).unbox(), Some(101));
        assert_eq!(c.f64(0), 2.5f64);
        assert_eq!(x.start_time(), 2.5f64);
        assert_eq!(c.f64(8), 3.5f64);
        assert_eq!(x.stop_time(), 3.5f64);
        assert_eq!(c.u8(16), 1);
        assert!(x.collapsed());
        assert_eq!(c.field(2).unbox(), Some(105));
        assert_eq!(lean_obj::Value::as_obj(x.tag()).unbox(), Some(105));
        let x = x.with_cls(lean_obj::Value::from_obj(lean_obj::Obj::boxed(200)));
        let c = lean_obj::Value::as_obj(&x).ctor().unwrap();
        assert_eq!(c.field(0).unbox(), Some(200));
        assert_eq!(lean_obj::Value::as_obj(x.cls()).unbox(), Some(200));
        assert_eq!(c.field(1).unbox(), Some(101));
        assert_eq!(lean_obj::Value::as_obj(x.result_q()).unbox(), Some(101));
        assert_eq!(c.f64(0), 2.5f64);
        assert_eq!(x.start_time(), 2.5f64);
        assert_eq!(c.f64(8), 3.5f64);
        assert_eq!(x.stop_time(), 3.5f64);
        assert_eq!(c.u8(16), 1);
        assert!(x.collapsed());
        assert_eq!(c.field(2).unbox(), Some(105));
        assert_eq!(lean_obj::Value::as_obj(x.tag()).unbox(), Some(105));
    }

    /// spec 016 FR68: `Lean.TraceResult` (`#[lean_enum]`) is an enumeration of `u8` constructor indices.
    #[test]
    fn lean_trace_result_indices() {
        assert_eq!(
            core::mem::size_of::<TraceResult>(),
            core::mem::size_of::<u8>()
        );
        assert_eq!(TraceResult::Success as u8, 0);
        assert_eq!(TraceResult::from_repr(0), TraceResult::Success);
        assert_eq!(
            <TraceResult as crate::BoxedScalar>::from_bits(0),
            TraceResult::Success
        );
        assert_eq!(TraceResult::Failure as u8, 1);
        assert_eq!(TraceResult::from_repr(1), TraceResult::Failure);
        assert_eq!(
            <TraceResult as crate::BoxedScalar>::from_bits(1),
            TraceResult::Failure
        );
        assert_eq!(TraceResult::Error as u8, 2);
        assert_eq!(TraceResult::from_repr(2), TraceResult::Error);
        assert_eq!(
            <TraceResult as crate::BoxedScalar>::from_bits(2),
            TraceResult::Error
        );
    }
}
