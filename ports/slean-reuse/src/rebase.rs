//! spec 043 FR12: a spliced command's snapshots moved onto the new text, for the language server.
//! A command the cut-off gives back from an earlier version was parsed and elaborated at that
//! version's byte positions: its syntax trees (`SourceInfo` positions, and the leading and
//! trailing whitespace each token keeps as a `Substring` of the old text), its info trees (the
//! syntax of every node, the file map of every context), its parser state and its snapshot tasks'
//! reporting ranges. A batch run reads none of them after the splice (its messages and its
//! `.ilean` are moved by lines on their own), but every request of the language server compares
//! them with positions of the new text and turns them into lines and columns through the context's
//! file map. [`Rebase`] moves each position at or after the old text's cut by the edit's byte
//! shift, points each whitespace `Substring` into the new one ([`Rebase::substring`]), gives every context
//! the new text's file map and its environment as the patched states have it (the edited
//! constants' declaration ranges, and when the edit moved lines the later declarations' ranges),
//! and when lines moved, moves every message down by as many lines and drops the cached interactive
//! diagnostics (their ranges are lines). The edit kept every later line's columns
//! ([`Shift::of`]).
//!
//! An info node whose payload this module cannot see into (a `CustomInfo`'s `Dynamic` value, a
//! widget's properties that are made when they're asked for) may hold positions of its own: [`Rebase::command`] then declines.

use lean_obj::{LArray, LString, Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::meta_types::NameGenerator;
use lean_types::init::prelude::{
    PosRaw, SourceInfo, SourceInfoView, SubstringRaw, Syntax, SyntaxView,
};
use lean_types::lean::data::position::FileMap;
use lean_types::lean::elab::info_tree::types::{
    ChoiceInfo, ChoiceInfoApi, ChoiceResolutionInfoApi, CommandInfo, CompletionInfo,
    CompletionInfoView, DocInfo, ElabInfo, FieldRedeclInfo, FieldRedeclInfoApi, Info, InfoState,
    InfoTree, InfoTreeView, InfoView, PartialContextInfo, PartialContextInfoView,
    PartialTermInfoApi, TermInfo,
};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::language::basic::{
    DynamicSnapshot, DynamicSnapshotApi, Snapshot, SnapshotLeaf, SnapshotTask, SnapshotTree,
};
use lean_types::lean::language::lean::types::{
    CommandElaboratingSnapshot, CommandParsedSnapshot, CommandResultSnapshot,
};
use lean_types::lean::message::{BaseMessage, MessageData, MessageDataView, MessageLog};
use lean_types::prelude::*;
use slean_base::name;
use slean_base::names::NameLit;
use slean_lean::lean_name;
use slean_lean::reuse::lean::{byte_pos, first_token, same_letters};
use slean_lean::reuse::shift::{LOST, Said, Shift};
use slean_lean::server::server::references::moved;
use slean_rt::containers::PersistentArrayExt;
use std::collections::HashMap;
use std::ops::Range;

/// The custom info nodes whose value holds no position (Lean's own: the linters' group, an
/// asynchronously elaborated body's marker and the body itself, a coercion's expanded declarations,
/// `simp`'s unused-argument mask, a failed `#guard_msgs`' text): only their syntax moves. Any other
/// value (an inlay hint's position, a "try this" suggestion's range, a package's own) declines.
const POSITION_FREE_CUSTOM_INFO: &[NameLit] = &[
    name!("Lean.Elab.LinterInfoGroup"),
    name!("Lean.Elab.Term.AsyncBodyInfo"),
    name!("Lean.Elab.Term.BodyInfo"),
    name!("Lean.Elab.Term.CoeExpansionTrace"),
    name!("Lean.Elab.Tactic.UnusedSimpArgsInfo"),
    name!("Lean.Elab.Tactic.GuardMsgs.GuardMsgFailure"),
];

/// A "try this" suggestion's custom info (`Lean.Meta.Tactic.TryThis.TryThisInfo`): its edit's
/// range is a language-server range, whose lines move ([`Rebase::try_this`]); the suggestion it
/// came from is kept (the code action applies the edit).
const TRY_THIS_INFO: NameLit = name!("Lean.Meta.Tactic.TryThis.TryThisInfo");

/// The custom info of a declaration's value (`Lean.Elab.Term.DeclValueInfo`): it holds the declaration's
/// header, whose syntax moves ([`Rebase::decl_value`]).
const DECL_VALUE_INFO: NameLit = name!("Lean.Elab.Term.DeclValueInfo");

type Messages = lean_types::lean::data::persistent_array::PersistentArray<BaseMessage<MessageData>>;

/// The move of an earlier version's commands onto the new text.
pub struct Rebase<'a> {
    /// Byte positions at or after this one (of the old text) move by `delta`.
    from: usize,
    delta: i64,
    /// Where their lines go.
    shift: Shift,
    /// The same for the messages of the command being moved.
    pub said: Said,
    /// An info context's environment as the patched states have it: all of it, or the declaration
    /// ranges alone ([`Rebase::whole_envs`]).
    env_patch: Box<dyn FnMut(&LeanEnvironment, bool) -> Result<LeanEnvironment, String> + 'a>,
    envs: HashMap<(usize, bool), LeanEnvironment>,
    /// The generators that the commands being moved go on from, as it was and is now.
    pub numbers: Option<[NameGenerator; 2]>,
    /// Whether the command being moved gets its info contexts' environments patched whole: its linters
    /// run again (spec 043 FR21), and read the edited constants there. A request reads their ranges.
    pub whole_envs: bool,
    old_text: &'a str,
    /// Where the first token of the command being moved stands in it ([`Rebase::file_map`]).
    first_token: Range<usize>,
    new_file_map: FileMap,
    /// Rebased syntax and info trees by the address of the original (kept alive in `keep`), so
    /// that shared subtrees stay shared and are moved once.
    syntax: HashMap<usize, Syntax>,
    trees: HashMap<usize, InfoTree>,
    keep: Vec<Obj>,
}

impl<'a> Rebase<'a> {
    /// The move of positions at or after `from` (a byte of `old_text`) by `delta` bytes, and of their lines by `shift`, onto
    /// the text whose file map is `new_file_map`, each context's environment patched by `env_patch`.
    pub fn new(
        from: usize,
        delta: i64,
        shift: Shift,
        old_text: &'a str,
        new_file_map: &FileMap,
        env_patch: Box<dyn FnMut(&LeanEnvironment, bool) -> Result<LeanEnvironment, String> + 'a>,
    ) -> Rebase<'a> {
        Rebase {
            from,
            delta,
            shift,
            said: shift.said_by(old_text, (from, from)),
            env_patch,
            envs: HashMap::new(),
            numbers: None,
            whole_envs: false,
            old_text,
            first_token: 0..0,
            new_file_map: new_file_map.clone(),
            syntax: HashMap::new(),
            trees: HashMap::new(),
            keep: Vec::new(),
        }
    }

    fn pos(&self, p: &PosRaw) -> PosRaw {
        let b = p.byte_idx().to_u64().unwrap_or(u64::MAX);
        if (b as usize) < self.from {
            return p.clone();
        }
        let moved = (b as i64 + self.delta).max(0) as u64;
        PosRaw::mk(Nat::from_u64(moved))
    }

    /// Whether `text` is the old version's or an earlier one's, by the letters at `at`: Lean gives what stands before an edit
    /// back as it is, whole commands and the first tactics of a proof, each with the text of the version that parsed it, so
    /// the old version has the same letters there. (Where it has others, a program had a text of its own parsed.)
    fn is_this_file(&self, text: &LString, at: Range<usize>) -> bool {
        same_letters(text.as_str(), self.old_text, at)
    }

    fn substring(&self, s: &SubstringRaw) -> SubstringRaw {
        let at = byte_pos(s.start_pos())..byte_pos(s.stop_pos());
        if !self.is_this_file(s.str(), at) {
            return s.clone();
        }
        SubstringRaw::mk(
            self.new_file_map.source().clone(),
            self.pos(s.start_pos()),
            self.pos(s.stop_pos()),
        )
    }

    fn info(&self, i: &SourceInfo) -> SourceInfo {
        match i.view() {
            SourceInfoView::Original {
                leading,
                pos,
                trailing,
                end_pos,
            } => SourceInfo::original(
                self.substring(leading),
                self.pos(pos),
                self.substring(trailing),
                self.pos(end_pos),
            ),
            SourceInfoView::Synthetic {
                pos,
                end_pos,
                canonical,
            } => SourceInfo::synthetic(self.pos(pos), self.pos(end_pos), canonical),
            _ => i.clone(),
        }
    }

    /// `stx` with its positions moved.
    pub fn syntax(&mut self, stx: &Syntax) -> Syntax {
        let addr = stx.as_obj().addr();
        if let Some(s) = self.syntax.get(&addr) {
            return s.clone();
        }
        let r = match stx.view() {
            SyntaxView::Missing => stx.clone(),
            SyntaxView::Node { info, kind, args } => {
                let args: Vec<Syntax> = args.iter().map(|a| self.syntax(a)).collect();
                Syntax::node(self.info(info), kind.clone(), LArray::from_vec(args))
            }
            SyntaxView::Atom { info, val } => Syntax::atom(self.info(info), val.clone()),
            SyntaxView::Ident {
                info,
                raw_val,
                val,
                preresolved,
            } => Syntax::ident(
                self.info(info),
                self.substring(raw_val),
                val.clone(),
                preresolved.clone(),
            ),
            _ => stx.clone(),
        };
        self.keep.push(stx.as_obj().clone());
        self.syntax.insert(addr, r.clone());
        r
    }

    fn opt_syntax(&mut self, s: &LOption<Syntax>) -> LOption<Syntax> {
        LOption::from_option(s.get().map(|s| self.syntax(s)))
    }

    fn elab_info(&mut self, e: &ElabInfo) -> ElabInfo {
        let stx = self.syntax(e.stx());
        e.clone().with_stx(stx)
    }

    fn term_info(&mut self, t: &TermInfo) -> TermInfo {
        let e = self.elab_info(t.to_elab_info());
        t.clone().with_to_elab_info(e)
    }

    fn completion(&mut self, c: &CompletionInfo) -> CompletionInfo {
        match c.view() {
            CompletionInfoView::Dot {
                term_info,
                expected_type_q,
            } => CompletionInfo::dot(self.term_info(term_info), expected_type_q.clone()),
            CompletionInfoView::Id {
                stx,
                id,
                dangling_dot,
                lctx,
                expected_type_q,
            } => CompletionInfo::id(
                self.syntax(stx),
                id.clone(),
                dangling_dot,
                lctx.clone(),
                expected_type_q.clone(),
            ),
            CompletionInfoView::DotId {
                stx,
                id,
                lctx,
                expected_type_q,
            } => CompletionInfo::dot_id(
                self.syntax(stx),
                id.clone(),
                lctx.clone(),
                expected_type_q.clone(),
            ),
            CompletionInfoView::FieldId {
                stx,
                id,
                lctx,
                struct_name,
            } => CompletionInfo::field_id(
                self.syntax(stx),
                id.clone(),
                lctx.clone(),
                struct_name.clone(),
            ),
            CompletionInfoView::NamespaceId { stx } => {
                CompletionInfo::namespace_id(self.syntax(stx))
            }
            CompletionInfoView::Option { stx } => CompletionInfo::option(self.syntax(stx)),
            CompletionInfoView::ErrorName { stx, partial_id } => {
                CompletionInfo::error_name(self.syntax(stx), self.syntax(partial_id))
            }
            CompletionInfoView::EndSection {
                stx,
                id_q,
                dangling_dot,
                scope_names,
            } => CompletionInfo::end_section(
                self.syntax(stx),
                id_q.clone(),
                dangling_dot,
                scope_names.clone(),
            ),
            CompletionInfoView::Tactic { stx } => CompletionInfo::tactic(self.syntax(stx)),
            _ => c.clone(),
        }
    }

    /// An info node's payload with its syntax moved; `Err` for one this module cannot see into.
    fn info_node(&mut self, i: &Info) -> Result<Info, String> {
        Ok(match i.view() {
            InfoView::OfTacticInfo { i } => {
                let e = self.elab_info(i.to_elab_info());
                Info::of_tactic_info(i.clone().with_to_elab_info(e))
            }
            InfoView::OfTermInfo { i } => Info::of_term_info(self.term_info(i)),
            InfoView::OfPartialTermInfo { i } => {
                let e = self.elab_info(i.to_elab_info());
                Info::of_partial_term_info(i.clone().with_to_elab_info(e))
            }
            InfoView::OfCommandInfo { i } => {
                let e = self.elab_info(i.to_elab_info());
                Info::of_command_info(CommandInfo::mk(e))
            }
            InfoView::OfMacroExpansionInfo { i } => {
                let stx = self.syntax(i.stx());
                let output = self.syntax(i.output());
                Info::of_macro_expansion_info(i.clone().with_stx(stx).with_output(output))
            }
            InfoView::OfOptionInfo { i } => {
                let stx = self.syntax(i.stx());
                Info::of_option_info(i.clone().with_stx(stx))
            }
            InfoView::OfErrorNameInfo { i } => {
                let stx = self.syntax(i.stx());
                Info::of_error_name_info(i.clone().with_stx(stx))
            }
            InfoView::OfFieldInfo { i } => {
                let stx = self.syntax(i.stx());
                Info::of_field_info(i.clone().with_stx(stx))
            }
            InfoView::OfCompletionInfo { i } => Info::of_completion_info(self.completion(i)),
            InfoView::OfFVarAliasInfo { .. } => i.clone(),
            InfoView::OfFieldRedeclInfo { i } => {
                let stx = self.syntax(i.stx());
                Info::of_field_redecl_info(FieldRedeclInfo::mk(stx))
            }
            InfoView::OfDelabTermInfo { i } => {
                use lean_types::lean::elab::info_tree::types::DelabTermInfoApi as _;
                if !self.shift.is_none() && i.location_q().get().is_some() {
                    return Err("a later command's info tree holds a declaration location".into());
                }
                let t = self.term_info(i.to_term_info());
                Info::of_delab_term_info(i.clone().with_to_term_info(t))
            }
            InfoView::OfChoiceInfo { i } => {
                let e = self.elab_info(i.to_elab_info());
                Info::of_choice_info(ChoiceInfo::mk(e))
            }
            InfoView::OfChoiceResolutionInfo { i } => {
                let stx = self.syntax(i.stx());
                Info::of_choice_resolution_info(i.clone().with_stx(stx))
            }
            InfoView::OfDocInfo { i } => {
                let e = self.elab_info(i.to_elab_info());
                Info::of_doc_info(DocInfo::mk(e))
            }
            InfoView::OfDocElabInfo { i } => {
                let e = self.elab_info(i.to_elab_info());
                Info::of_doc_elab_info(i.clone().with_to_elab_info(e))
            }
            InfoView::OfCustomInfo { i } => {
                use lean_types::lean::elab::info_tree::types::CustomInfoApi as _;
                let ty_name =
                    slean_lean::doc::elab::doc_string::dynamic_type_name(i.value().as_obj());
                let is = |lit: &NameLit| lean_types::names::is(ty_name, *lit);
                let stx = self.syntax(i.stx());
                if is(&TRY_THIS_INFO) {
                    let value = self.try_this(i.value(), ty_name)?;
                    Info::of_custom_info(i.clone().with_stx(stx).with_value(value))
                } else if is(&DECL_VALUE_INFO) {
                    let value = self.decl_value(i.value(), ty_name)?;
                    Info::of_custom_info(i.clone().with_stx(stx).with_value(value))
                } else if POSITION_FREE_CUSTOM_INFO.iter().any(is) {
                    Info::of_custom_info(i.clone().with_stx(stx))
                } else {
                    return Err(format!(
                        "a later command's info tree holds a custom info node ({ty_name})"
                    ));
                }
            }
            InfoView::OfUserWidgetInfo { i } => {
                use lean_types::lean::elab::info_tree::types::UserWidgetInfoApi as _;
                let widget = i.to_widget_instance().as_obj();
                if slean_lean::reuse::kept::widget_may_move(widget, !self.shift.is_none()) {
                    return Err("a later command's info tree holds a widget".into());
                }
                let stx = self.syntax(i.stx());
                Info::of_user_widget_info(i.clone().with_stx(stx))
            }
            _ => return Err("a later command's info tree holds an unknown node".into()),
        })
    }

    /// A `DeclValueInfo` dynamic value with its declaration's header moved.
    fn decl_value(
        &mut self,
        value: &lean_obj::Obj,
        ty_name: &lean_types::init::prelude::Name,
    ) -> Result<lean_obj::Obj, String> {
        use lean_types::lean::elab::term::term_elab_m::{DeclValueInfo, DeclValueInfoApi as _};
        let Some(info) = slean_lean::doc::elab::doc_string::dynamic_get(value, ty_name.as_obj())
        else {
            return Err("a later command's declaration info is not a DeclValueInfo".into());
        };
        let info = DeclValueInfo::cast_ref(info).clone();
        let header = self.syntax(info.header_ref());
        Ok(slean_lean::doc::elab::doc_string::dynamic_mk(
            ty_name.as_obj(),
            info.with_header_ref(header).into_obj(),
        ))
    }

    /// A `TryThisInfo` dynamic value with its edit's range moved by the edit's lines (their
    /// characters stay).
    fn try_this(
        &self,
        value: &lean_obj::Obj,
        ty_name: &lean_types::init::prelude::Name,
    ) -> Result<lean_obj::Obj, String> {
        use lean_types::lean::data::lsp::basic::TextEditApi as _;
        use lean_types::lean::meta::try_this::{TryThisInfo, TryThisInfoApi as _};
        let Some(info) = slean_lean::doc::elab::doc_string::dynamic_get(value, ty_name.as_obj())
        else {
            return Err("a later command's \"try this\" info is not a TryThisInfo".into());
        };
        let info = TryThisInfo::cast_ref(info).clone();
        if self.shift.is_none() {
            return Ok(value.clone());
        }
        let edit = info.edit().clone();
        let range = edit.range().clone();
        let range = self.shift.lsp_range(&range).ok_or(LOST)?;
        let info = info.with_edit(edit.with_range(range));
        Ok(slean_lean::doc::elab::doc_string::dynamic_mk(
            ty_name.as_obj(),
            info.into_obj(),
        ))
    }

    fn context(&mut self, c: &PartialContextInfo) -> Result<PartialContextInfo, String> {
        use lean_types::lean::elab::info_tree::types::CommandContextInfoApi as _;
        Ok(match c.view() {
            PartialContextInfoView::CommandCtx { info } => {
                let env = self.env(info.env())?;
                let cmd_env = match info.cmd_env_q().get() {
                    Some(e) => LOption::some(self.env(e)?),
                    None => LOption::none(),
                };
                let file_map = self.file_map(info.file_map());
                PartialContextInfo::command_ctx(
                    info.clone()
                        .with_env(env)
                        .with_cmd_env_q(cmd_env)
                        .with_file_map(file_map),
                )
            }
            _ => c.clone(),
        })
    }

    /// An info context's environment patched, once per environment object.
    fn env(&mut self, e: &LeanEnvironment) -> Result<LeanEnvironment, String> {
        let key = (e.as_obj().addr(), self.whole_envs);
        if let Some(r) = self.envs.get(&key) {
            return Ok(r.clone());
        }
        let r = (self.env_patch)(e, self.whole_envs)?;
        self.keep.push(e.as_obj().clone());
        self.envs.insert(key, r.clone());
        Ok(r)
    }

    fn file_map(&self, m: &FileMap) -> FileMap {
        match self.is_this_file(m.source(), self.first_token.clone()) {
            true => self.new_file_map.clone(),
            false => m.clone(),
        }
    }

    /// `t` with its syntax and contexts moved.
    pub fn tree(&mut self, t: &InfoTree) -> Result<InfoTree, String> {
        let addr = t.as_obj().addr();
        if let Some(r) = self.trees.get(&addr) {
            return Ok(r.clone());
        }
        let r = match t.view() {
            InfoTreeView::Context { i, t: inner } => {
                let c = self.context(i)?;
                InfoTree::context(c, self.tree(inner)?)
            }
            InfoTreeView::Node { i, children } => {
                let i = self.info_node(i)?;
                InfoTree::node(i, self.trees_array(children)?)
            }
            _ => t.clone(),
        };
        self.keep.push(t.as_obj().clone());
        self.trees.insert(addr, r.clone());
        Ok(r)
    }

    fn trees_array(
        &mut self,
        a: &lean_types::lean::data::persistent_array::PersistentArray<InfoTree>,
    ) -> Result<lean_types::lean::data::persistent_array::PersistentArray<InfoTree>, String> {
        use slean_rt::containers::persistent_array::PersistentArrayExt as _;
        let mut items = Vec::new();
        a.foldl((), |(), t: &InfoTree| {
            items.push(t.clone());
        });
        let mut out = lean_types::lean::data::persistent_array::PersistentArray::empty();
        for t in items {
            out = out.push(self.tree(&t)?);
        }
        Ok(out)
    }

    /// An info state's trees and the holes' assignments moved; a lazy assignment (the info trees
    /// of a task the command spawned) is the task's finished tree, moved: the version the command
    /// comes from was reported to its end, every task of it finished.
    fn info_state(&mut self, s: &InfoState) -> Result<InfoState, String> {
        use slean_rt::containers::PersistentHashMapExt as _;
        let trees = self.trees_array(s.trees())?;
        let mut assignment =
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
        let mut entries = Vec::new();
        s.assignment().foldl((), |(), k, v: &InfoTree| {
            entries.push((k.clone(), v.clone()));
        });
        for (k, v) in entries {
            assignment = assignment.insert(k, self.tree(&v)?);
        }
        let mut lazy = lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
        let mut entries = Vec::new();
        s.lazy_assignment()
            .foldl((), |(), k, v: &lean_types::Task<InfoTree>| {
                entries.push((k.clone(), v.clone()));
            });
        for (k, v) in entries {
            let t = self.tree(v.get())?;
            lazy = lazy.insert(k, lean_types::Task::pure(t));
        }
        Ok(s.clone()
            .with_trees(trees)
            .with_assignment(assignment)
            .with_lazy_assignment(lazy))
    }

    /// `log` with [`Rebase::message`]'s messages.
    fn messages(&mut self, log: MessageLog) -> Result<MessageLog, String> {
        let mut led = |a: &Messages| {
            a.foldl(Ok(Messages::empty()), |acc: Result<Messages, String>, m| {
                let data = self.message(m.data())?;
                Ok(acc?.push(m.clone().with_data(data)))
            })
        };
        let (reported, unreported) = (led(log.reported())?, led(log.unreported())?);
        Ok(log.with_reported(reported).with_unreported(unreported))
    }

    /// The message `m`, the environments in it as the info contexts' are ([`Rebase::env`]): a name that it shows leads to
    /// where the environment that it's shown in has its declaration. (What it makes when it's shown gets that environment.)
    fn message(&mut self, m: &MessageData) -> Result<MessageData, String> {
        Ok(match m.view() {
            MessageDataView::WithContext { a0: ctx, a1: m } => {
                let env = self.env(ctx.env())?;
                MessageData::with_context(ctx.clone().with_env(env), self.message(m)?)
            }
            MessageDataView::WithNamingContext { a0, a1 } => {
                MessageData::with_naming_context(a0.clone(), self.message(a1)?)
            }
            MessageDataView::Nest { a0, a1 } => MessageData::nest(a0.clone(), self.message(a1)?),
            MessageDataView::Group { a0 } => MessageData::group(self.message(a0)?),
            MessageDataView::Compose { a0, a1 } => {
                let a0 = self.message(a0)?;
                MessageData::compose(a0, self.message(a1)?)
            }
            MessageDataView::Tagged { a0, a1 } => {
                MessageData::tagged(a0.clone(), self.message(a1)?)
            }
            MessageDataView::Trace {
                data,
                msg,
                children,
            } => {
                let msg = self.message(msg)?;
                let children: Result<Vec<_>, _> =
                    children.iter().map(|m| self.message(m)).collect();
                MessageData::trace(data.clone(), msg, LArray::from_vec(children?))
            }
            MessageDataView::OfWidget { a0, a1 } => {
                MessageData::of_widget(a0.clone(), self.message(a1)?)
            }
            MessageDataView::OfOriginatingSyntax { a0, a1 } => {
                let stx = self.syntax(a0);
                MessageData::of_originating_syntax(stx, self.message(a1)?)
            }
            MessageDataView::OfFormatWithInfos { .. }
            | MessageDataView::OfGoal { .. }
            | MessageDataView::OfLazy { .. } => m.clone(),
            MessageDataView::_Phantom(never, _) => match never {},
        })
    }

    /// A snapshot's info tree, with what's around it that says which numbers its names have now ([`moved::numbered`]).
    fn numbered_tree(&mut self, t: &InfoTree) -> Result<InfoTree, String> {
        let tree = self.tree(moved::own(t))?;
        let tree = moved::numbered_as(tree, t);
        Ok(match &self.numbers {
            Some([was, now]) => moved::numbered(tree, was, now),
            None => tree,
        })
    }

    fn snapshot(&mut self, s: &Snapshot) -> Result<Snapshot, String> {
        use lean_types::lean::language::basic::DiagnosticsApi as _;
        let t = match s.info_tree_q().get() {
            Some(t) => LOption::some(self.numbered_tree(t)?),
            None => LOption::none(),
        };
        // Its messages move with the lines, and the names in them lead where the patched environments say. They get a fresh
        // cell for the interactive diagnostics that the reporter memorizes (the fast report of the next version reads them,
        // spec 031 FR99): the old one holds the old places.
        let log = s.diagnostics().msg_log();
        let none = |a: &Messages| PersistentArrayExt::size(a).is_zero();
        if none(log.reported()) && none(log.unreported()) {
            return Ok(s.clone().with_info_tree_q(t));
        }
        let log = match self.shift.is_none() {
            true => log.clone(),
            false => self.said.log(log).ok_or(LOST)?,
        };
        let log = self.messages(log)?;
        let s = s
            .clone()
            .with_diagnostics(slean_lean::elab::language::basic::of_message_log(log));
        Ok(s.with_info_tree_q(t))
    }

    fn task<T: Value + Clone>(
        &mut self,
        t: &SnapshotTask<T>,
        f: impl FnOnce(&mut Self, &T) -> Result<T, String>,
    ) -> Result<SnapshotTask<T>, String> {
        use lean_types::lean::language::basic::{ReportingRange, ReportingRangeView};
        let v = t.task().get().clone();
        let v = f(self, &v)?;
        let stx = self.opt_syntax(t.stx_q());
        let range = match t.reporting_range().view() {
            ReportingRangeView::Some { range } => {
                use lean_types::lean::syntax::{Range, RangeApi as _};
                ReportingRange::some(Range::mk(self.pos(range.start()), self.pos(range.stop())))
            }
            _ => t.reporting_range().clone(),
        };
        Ok(t.clone()
            .with_stx_q(stx)
            .with_reporting_range(range)
            .with_task(lean_types::Task::pure(v)))
    }

    fn snapshot_tree(&mut self, t: &SnapshotTree) -> Result<SnapshotTree, String> {
        let element = self.snapshot(t.element())?;
        let mut children = Vec::new();
        for c in t.children().iter() {
            children.push(self.task(c, |r, v| r.snapshot_tree(v))?);
        }
        Ok(SnapshotTree::mk(element, LArray::from_vec(children)))
    }

    /// A dynamic snapshot (an elaborator's own, such as a tactic block's): the tree it reports
    /// moved, and in place of its value (which only the next version's reuse inside the command
    /// reads: a tactic block's snapshots, whose info trees hold the earlier version's positions) that
    /// tree itself, a `SnapshotTree`, which no elaborator takes for its old snapshot, so that an edit
    /// inside a spliced command elaborates it afresh.
    fn dynamic(&mut self, d: &DynamicSnapshot) -> Result<DynamicSnapshot, String> {
        let tree = SnapshotTree::from_obj(
            lean_obj::closure::Closure::cast_ref(d.to_snapshot_tree_m())
                .apply1(slean_lean::elab::language::basic::default_transform().into_obj()),
        );
        let moved = self.snapshot_tree(&tree)?;
        let tree_fn = lean_obj::closure::Closure::from_fn_with(
            vec![moved.clone().into_obj()],
            1,
            |caps, args| {
                let t = SnapshotTree::cast_ref(&caps[0]).clone();
                let trans =
                    lean_types::lean::language::basic::SnapshotTreeTransform::cast_ref(&args[0]);
                slean_lean::elab::language::basic::tree_transform(t, trans)
            },
        );
        let val = slean_lean::doc::elab::doc_string::dynamic_mk(
            lean_name!("Lean.Language.SnapshotTree").as_obj(),
            moved.clone().into_obj(),
        );
        Ok(DynamicSnapshot::mk(
            Value::from_obj(val),
            Value::from_obj(tree_fn.into_obj()),
        ))
    }

    /// A command state's info trees, snapshot tasks, messages and scopes moved.
    pub fn cmd_state(
        &mut self,
        s: &lean_types::lean::elab::command::State,
    ) -> Result<lean_types::lean::elab::command::State, String> {
        use lean_types::lean::elab::command::StateApi as _;
        use lean_types::lean::util::trace::TraceStateApi as _;
        use slean_rt::containers::persistent_array::PersistentArrayExt;
        // Traces hold syntax too; a command leaves none (its traces became messages).
        if !PersistentArrayExt::size(s.trace_state().traces()).is_zero() {
            return Err("a later command's state holds traces".into());
        }
        let info = self.info_state(s.info_state())?;
        let mut tasks = Vec::new();
        for t in s.snapshot_tasks().iter() {
            tasks.push(self.task(t, |r, v| r.snapshot_tree(v))?);
        }
        let s = if !self.shift.is_none() {
            let messages = self.said.log(s.messages()).ok_or(LOST)?;
            s.clone().with_messages(messages)
        } else {
            s.clone()
        };
        Ok(self
            .scopes(&s)
            .with_info_state(info)
            .with_snapshot_tasks(LArray::from_vec(tasks)))
    }

    /// A command state's scopes moved: their syntax (a `variable`'s binders, a section's attributes)
    /// holds positions, which the commands elaborated after them take into their info trees and
    /// messages (a go-to-definition of a section variable).
    pub fn scopes(
        &mut self,
        s: &lean_types::lean::elab::command::State,
    ) -> lean_types::lean::elab::command::State {
        use lean_types::lean::elab::command::StateApi as _;
        let scopes: Vec<lean_types::lean::elab::command::scope::Scope> =
            s.scopes().iter().map(|sc| self.scope(sc)).collect();
        s.clone().with_scopes(lean_types::List::from_vec(scopes))
    }

    /// A parser state's position moved.
    pub fn parser_state(
        &self,
        s: &lean_types::lean::parser::module::ModuleParserState,
    ) -> lean_types::lean::parser::module::ModuleParserState {
        use lean_types::lean::parser::module::ModuleParserStateApi as _;
        s.clone().with_pos(self.pos(s.pos()))
    }

    /// A scope with its `variable` binders and attributes moved.
    fn scope(
        &mut self,
        sc: &lean_types::lean::elab::command::scope::Scope,
    ) -> lean_types::lean::elab::command::scope::Scope {
        use lean_types::init::prelude::{TSyntax, TSyntaxApi as _};
        use lean_types::lean::elab::command::scope::ScopeApi as _;
        let var_decls: Vec<TSyntax> = sc
            .var_decls()
            .iter()
            .map(|t| TSyntax::mk(self.syntax(t.raw())))
            .collect();
        let attrs: Vec<TSyntax> = sc
            .attrs()
            .iter()
            .map(|t| TSyntax::mk(self.syntax(t.raw())))
            .collect();
        sc.clone()
            .with_var_decls(LArray::from_vec(var_decls))
            .with_attrs(lean_types::List::from_vec(attrs))
    }

    fn result(&mut self, r: &CommandResultSnapshot) -> Result<CommandResultSnapshot, String> {
        let s = self.snapshot(r.to_snapshot())?;
        let cmd_state = self.cmd_state(r.cmd_state())?;
        Ok(r.clone().with_to_snapshot(s).with_cmd_state(cmd_state))
    }

    fn elaborating(
        &mut self,
        e: &CommandElaboratingSnapshot,
    ) -> Result<CommandElaboratingSnapshot, String> {
        let s = self.snapshot(e.to_snapshot())?;
        let elab = self.task(e.elab_snap(), |r, v| r.dynamic(v))?;
        let result = self.task(e.result_snap(), |r, v| r.result(v))?;
        let info = self.task(e.info_tree_snap(), |r, v: &SnapshotLeaf| {
            let s = r.snapshot(v.to_snapshot())?;
            Ok(SnapshotLeaf::mk(s))
        })?;
        let report = self.task(e.report_snap(), |r, v| r.snapshot_tree(v))?;
        Ok(e.clone()
            .with_to_snapshot(s)
            .with_elab_snap(elab)
            .with_result_snap(result)
            .with_info_tree_snap(info)
            .with_report_snap(report))
    }

    /// A command's snapshots moved onto the new text (its next command left as it is: the splice
    /// links the moved commands).
    pub fn command(&mut self, c: &CommandParsedSnapshot) -> Result<CommandParsedSnapshot, String> {
        self.first_token = first_token(c.stx()).map_or(0..0, |(_, at)| at);
        let s = self.snapshot(c.to_snapshot())?;
        let stx = self.syntax(c.stx());
        let ps = self.parser_state(c.parser_state());
        let elab = self.elaborating(c.elab_snap())?;
        Ok(c.clone()
            .with_to_snapshot(s)
            .with_stx(stx)
            .with_parser_state(ps)
            .with_elab_snap(elab))
    }
}
