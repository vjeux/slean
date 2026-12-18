//! Port of `Lean.Server.ProtocolOverview` (`src/Lean/Server/ProtocolOverview.lean`): the overview
//! of the full Lean LSP API kept for documentation (`protocolOverview`), built here (spec 002
//! FR16). Its records' `Type` fields are erased at run time; the eliminators are lean-derive's.

use crate::core::rt::names::name;
use lean_obj::{LArray, LString};
use lean_types::init::prelude::Name;
use lean_types::lean::data::json_rpc::MessageDirection;
use lean_types::lean::server::protocol_overview::{
    MessageOverview, MessageOverviewApi, NotificationOverview, NotificationOverviewApi,
    ProtocolExtensionKind, ProtocolExtensionKindApi, RequestOverview, RequestOverviewApi,
    RpcRequestOverview, RpcRequestOverviewApi,
};

/// A `ProtocolExtensionKind`, its names as their components (every constructor, used or not).
#[allow(dead_code)]
enum K {
    Standard,
    LeanSpecificMethod,
    ExtendedParameterType(&'static [&'static [&'static str]]),
    ExtendedResponseType(&'static [&'static [&'static str]]),
    ExtendedParameterAndResponseType(
        &'static [&'static [&'static str]],
        &'static [&'static [&'static str]],
    ),
    StandardViolation(&'static str),
}

/// A `MessageOverview` (directions: 0 `clientToServer`, 1 `serverToClient`).
enum E {
    Request {
        method: &'static str,
        direction: u8,
        kinds: &'static [K],
        description: &'static str,
    },
    RpcRequest {
        method: &'static [&'static str],
        description: &'static str,
    },
    Notification {
        method: &'static str,
        direction: u8,
        kinds: &'static [K],
        description: &'static str,
    },
}

/// `protocolOverview`'s entries, in its order.
static ENTRIES: &[E] = &[
    E::Notification {
        method: "$/cancelRequest",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when a running request is cancelled, e.g. when the document state has changed.",
    },
    E::Request {
        method: "initialize",
        direction: 0,
        kinds: &[
            K::StandardViolation(
                "The Lean language server currently ignores almost all standard client capabilities and expects clients to be sufficiently fully-featured.",
            ),
            K::StandardViolation(
                "The `InitializeParams.rootUri?` field is not used by the language server - it instead uses the cwd of the language server process.",
            ),
            K::ExtendedParameterType(&[
                &["Lean", "Lsp", "InitializeParams", "initializationOptions?"],
                &["Lean", "Lsp", "InitializeParams", "capabilities"],
                &["Lean", "Lsp", "ClientCapabilities", "lean?"],
            ]),
        ],
        description: "Emitted when the language server is being initialized. The server is only started once an `initialized` notification is emitted after the `initialize` request.",
    },
    E::Notification {
        method: "initialized",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted after a response to the `initialize` request to start the server.",
    },
    E::Request {
        method: "shutdown",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted when the language server is being asked to shut down and deliver responses for all pending requests.",
    },
    E::Notification {
        method: "exit",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted once the language server should shut down after a `shutdown` request.",
    },
    E::Request {
        method: "client/registerCapability",
        direction: 1,
        kinds: &[K::Standard],
        description: "Emitted by the language server after receiving the `initialized` notification to register file watchers for `.lean` and `.ilean` files using the `workspace/didChangeWatchedFiles` registration.",
    },
    E::Notification {
        method: "textDocument/didOpen",
        direction: 0,
        kinds: &[K::ExtendedParameterType(&[&[
            "Lean",
            "Lsp",
            "LeanDidOpenTextDocumentParams",
            "dependencyBuildMode?",
        ]])],
        description: "Emitted in VS Code when a text document is opened. VS Code may sometimes emit this notification for files that were not opened in an editor.",
    },
    E::Notification {
        method: "textDocument/didClose",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when a text document is closed. VS Code may sometimes emit this notification for files that were not opened in an editor.",
    },
    E::Notification {
        method: "textDocument/didChange",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when a text document is edited.",
    },
    E::Notification {
        method: "textDocument/didSave",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when a text document is saved.",
    },
    E::Notification {
        method: "workspace/didChangeWatchedFiles",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when one of the files that the language server registered a file watcher for changes.",
    },
    E::Notification {
        method: "textDocument/publishDiagnostics",
        direction: 1,
        kinds: &[K::ExtendedParameterType(&[
            &["Lean", "Lsp", "PublishDiagnosticsParams", "isIncremental?"],
            &["Lean", "Lsp", "PublishDiagnosticsParams", "diagnostics"],
            &["Lean", "Lsp", "DiagnosticWith", "fullRange?"],
            &["Lean", "Lsp", "DiagnosticWith", "isSilent?"],
            &["Lean", "Lsp", "DiagnosticWith", "leanTags?"],
        ])],
        description: "Emitted by the language server whenever a new set of diagnostics becomes available for a file. Unlike most language servers, the Lean language server emits this notification incrementally while processing the file, not only when the full file has been processed. If the client sets `LeanClientCapabilities.incrementalDiagnosticSupport` and `isIncremental` is `true`, the diagnostics in the notification should be appended to the existing diagnostics for the same document version rather than replacing them.",
    },
    E::Notification {
        method: "$/lean/fileProgress",
        direction: 1,
        kinds: &[K::LeanSpecificMethod],
        description: "Emitted by the language server whenever the elaboration progress of a file changes.",
    },
    E::Request {
        method: "textDocument/completion",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when auto-completion is triggered, e.g. automatically while typing or after hitting Ctrl+Space.",
    },
    E::Request {
        method: "completionItem/resolve",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when an auto-completion entry is selected.",
    },
    E::Request {
        method: "textDocument/codeAction",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when code actions are triggered, e.g. automatically while typing, moving the text cursor or when hovering over a diagnostic.",
    },
    E::Request {
        method: "codeAction/resolve",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when a code action in the light bulb menu is selected.",
    },
    E::Request {
        method: "textDocument/signatureHelp",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when the signature help is triggered, e.g. automatically while typing or after hitting Ctrl+Shift+Space.",
    },
    E::Request {
        method: "textDocument/hover",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when hovering over an identifier in the editor.",
    },
    E::Request {
        method: "textDocument/documentHighlight",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when the text cursor is on an identifier.",
    },
    E::Request {
        method: "textDocument/documentSymbol",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when a file is first opened or when it is changed.",
    },
    E::Request {
        method: "textDocument/foldingRange",
        direction: 0,
        kinds: &[K::ExtendedResponseType(&[&[
            "Lean",
            "Lsp",
            "FoldingRange",
            "kind?",
        ]])],
        description: "Emitted in VS Code when a file is first opened or when it is changed. In addition to the standard folding range kinds, the language server uses the kind `proof` for the values of declarations whose types are propositions, for example the proofs of theorems.",
    },
    E::Request {
        method: "textDocument/documentColor",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when a file is first opened or when it is changed. The language server defines this handler to override the default document color handler of VS Code with an empty one.",
    },
    E::Request {
        method: "textDocument/semanticTokens/range",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when a file is changed. The server returns additional semantic tokens and modifiers using the standard LSP mechanism of adding them to the semantic tokens legend.",
    },
    E::Request {
        method: "textDocument/semanticTokens/full",
        direction: 0,
        kinds: &[K::StandardViolation(
            "Instead of reporting the full semantic tokens for the full file as specified by LSP, the Lean language server will only report the semantic tokens for the part of the file that has been processed so far. If the response is incomplete, the language server periodically emits `workspace/semanticTokens/refresh` to request another `textDocument/semanticTokens/full` request from the client. This process is repeated until the file has been fully processed and all semantic tokens have been reported. We use this trick to stream semantic tokens to VS Code, despite the fact that VS Code does not support result streaming.",
        )],
        description: "Emitted in VS Code when a file is first opened, when it is changed or when VS Code receives a `workspace/semanticTokens/refresh` request from the server. The server returns additional semantic tokens and modifiers using the standard LSP mechanism of adding them to the semantic tokens legend.",
    },
    E::Request {
        method: "workspace/semanticTokens/refresh",
        direction: 1,
        kinds: &[K::Standard],
        description: "Emitted by the language server to request another `textDocument/semanticTokens/full` request from the client.",
    },
    E::Request {
        method: "textDocument/inlayHint",
        direction: 0,
        kinds: &[K::StandardViolation(
            "Instead of reporting the full inlay hints for the full file as specified by LSP, the Lean language server will only report the inlay hints for the part of the file that has been processed so far. If the response is incomplete, the language server periodically emits `workspace/inlayHint/refresh` to request another `textDocument/inlayHint` request from the client. This process is repeated until the file has been fully processed and all inlay hints have been reported. We use this trick to stream inlay hints to VS Code, despite the fact that VS Code does not support result streaming.",
        )],
        description: "Emitted in VS Code when a file is first opened, when it is changed or when VS Code receives a `workspace/inlayHint/refresh` request from the server.",
    },
    E::Request {
        method: "workspace/inlayHint/refresh",
        direction: 1,
        kinds: &[K::Standard],
        description: "Emitted by the language server to request another `textDocument/inlayHint` request from the client.",
    },
    E::Request {
        method: "textDocument/definition",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when clicking 'Go to Definition' in the context menu or using Ctrl+Click.",
    },
    E::Request {
        method: "textDocument/declaration",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when clicking 'Go to Declaration' in the context menu.",
    },
    E::Request {
        method: "textDocument/typeDefinition",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when clicking 'Go to Type Definition' in the context menu.",
    },
    E::Request {
        method: "textDocument/references",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when clicking 'Find All References' or 'Go to References' in the context menu.",
    },
    E::Request {
        method: "textDocument/prepareCallHierarchy",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when clicking 'Show Call Hierarchy' in the context menu.",
    },
    E::Request {
        method: "callHierarchy/incomingCalls",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when expanding a node in the call hierarchy in 'incoming calls' mode.",
    },
    E::Request {
        method: "callHierarchy/outgoingCalls",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when expanding a node in the call hierarchy in 'outgoing calls' mode.",
    },
    E::Request {
        method: "$/lean/prepareModuleHierarchy",
        direction: 0,
        kinds: &[K::LeanSpecificMethod],
        description: "Emitted in VS Code when clicking 'Show Module Hierarchy' or 'Show Inverse Module Hierarchy' in the context menu.",
    },
    E::Request {
        method: "$/lean/moduleHierarchy/imports",
        direction: 0,
        kinds: &[K::LeanSpecificMethod],
        description: "Emitted in VS Code when expanding a node in the module hierarchy.",
    },
    E::Request {
        method: "$/lean/moduleHierarchy/importedBy",
        direction: 0,
        kinds: &[K::LeanSpecificMethod],
        description: "Emitted in VS Code when expanding a node in the inverse module hierarchy.",
    },
    E::Request {
        method: "textDocument/prepareRename",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when clicking 'Rename Symbol' in the context menu.",
    },
    E::Request {
        method: "textDocument/rename",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when entering an identifier after clicking 'Rename Symbol' in the context menu.",
    },
    E::Request {
        method: "workspace/symbol",
        direction: 0,
        kinds: &[K::Standard],
        description: "Emitted in VS Code when opening the command prompt and entering a `#` prefix with a query after it.",
    },
    E::Request {
        method: "$/lean/plainGoal",
        direction: 0,
        kinds: &[K::LeanSpecificMethod],
        description: "Not used in VS Code. Emitted in editors that do not support an interactive InfoView (e.g. Emacs) and interactive tests.",
    },
    E::Request {
        method: "$/lean/plainTermGoal",
        direction: 0,
        kinds: &[K::LeanSpecificMethod],
        description: "Not used in VS Code. Emitted in editors that do not support an interactive InfoView (e.g. Emacs) and interactive tests.",
    },
    E::Request {
        method: "textDocument/waitForDiagnostics",
        direction: 0,
        kinds: &[K::LeanSpecificMethod],
        description: "Not used in the editor. Emitted in interactive tests to wait for all diagnostics up to a given point.",
    },
    E::Request {
        method: "$/lean/waitForILeans",
        direction: 0,
        kinds: &[K::LeanSpecificMethod],
        description: "Not used in the editor. Emitted in interactive tests to wait for all .ileans in the project and the .ilean of the given file to be loaded.",
    },
    E::Request {
        method: "$/lean/rpc/connect",
        direction: 0,
        kinds: &[K::LeanSpecificMethod],
        description: "Emitted in VS Code when an RPC session for InfoView interactivity is initially set up.",
    },
    E::Notification {
        method: "$/lean/rpc/release",
        direction: 0,
        kinds: &[K::LeanSpecificMethod],
        description: "Emitted in VS Code when an RPC object in the server (the lifecycle of which is managed by the client) is freed by the client.",
    },
    E::Notification {
        method: "$/lean/rpc/keepAlive",
        direction: 0,
        kinds: &[K::LeanSpecificMethod],
        description: "Emitted periodically in VS Code to signal that the RPC client has not disconnected yet to keep the RPC session alive.",
    },
    E::Request {
        method: "$/lean/rpc/call",
        direction: 0,
        kinds: &[K::LeanSpecificMethod],
        description: "Emitted in VS Code when an RPC method is called. `RpcCallParams.method` and `RpcCallParams.params` can be any of the builtin `.rpcRequest`s described in this overview or any custom RPC methods tagged with `@[server_rpc_method]` that can be set up for use in the widget system.",
    },
    E::RpcRequest {
        method: &["Lean", "Widget", "getInteractiveDiagnostics"],
        description: "Emitted in VS Code when the text cursor is moved, the set of diagnostics at the cursor position changes or the file starts or finishes processing.",
    },
    E::RpcRequest {
        method: &["Lean", "Widget", "getInteractiveGoals"],
        description: "Emitted in VS Code when the text cursor is moved, the set of diagnostics at the cursor position changes or the file starts or finishes processing.",
    },
    E::RpcRequest {
        method: &["Lean", "Widget", "getInteractiveTermGoal"],
        description: "Emitted in VS Code when the text cursor is moved, the set of diagnostics at the cursor position changes or the file starts or finishes processing.",
    },
    E::RpcRequest {
        method: &["Lean", "Widget", "getWidgets"],
        description: "Emitted in VS Code when the text cursor is moved, the set of diagnostics at the cursor position changes or the file starts or finishes processing.",
    },
    E::RpcRequest {
        method: &[
            "Lean",
            "Widget",
            "InteractiveDiagnostics",
            "infoToInteractive",
        ],
        description: "Emitted in VS Code when hovering over terms in the InfoView.",
    },
    E::RpcRequest {
        method: &["Lean", "Widget", "getGoToLocation"],
        description: "Emitted in VS Code when clicking 'Go to Definition' in the context menu of the InfoView or using Ctrl+Click in the InfoView.",
    },
    E::RpcRequest {
        method: &["Lean", "Widget", "lazyTraceChildrenToInteractive"],
        description: "Emitted in VS Code when unfolding a lazy trace message in the InfoView.",
    },
    E::RpcRequest {
        method: &["Lean", "Widget", "highlightMatches"],
        description: "Emitted in VS Code when using the trace search in the InfoView.",
    },
    E::RpcRequest {
        method: &["Lean", "Widget", "getWidgetSource"],
        description: "Emitted in VS Code when a widget is imported from another widget.",
    },
    E::RpcRequest {
        method: &[
            "Lean",
            "Widget",
            "InteractiveDiagnostics",
            "msgToInteractive",
        ],
        description: "Emitted in VS Code in some widgets to convert non-interactive messages to interactive ones.",
    },
];

fn names(ns: &[&[&str]]) -> LArray<Name> {
    LArray::from_vec(ns.iter().map(|n| name(n)).collect())
}

fn kind(k: &K) -> ProtocolExtensionKind {
    match k {
        K::Standard => ProtocolExtensionKind::standard(),
        K::LeanSpecificMethod => ProtocolExtensionKind::lean_specific_method(),
        K::ExtendedParameterType(f) => ProtocolExtensionKind::extended_parameter_type(names(f)),
        K::ExtendedResponseType(f) => ProtocolExtensionKind::extended_response_type(names(f)),
        K::ExtendedParameterAndResponseType(p, r) => {
            ProtocolExtensionKind::extended_parameter_and_response_type(names(p), names(r))
        }
        K::StandardViolation(d) => ProtocolExtensionKind::standard_violation(LString::new(d)),
    }
}

fn kinds(ks: &[K]) -> LArray<ProtocolExtensionKind> {
    LArray::from_vec(ks.iter().map(kind).collect())
}

fn direction(d: u8) -> MessageDirection {
    MessageDirection::from_repr(d)
}

fn entry(e: &E) -> MessageOverview {
    match e {
        E::Request {
            method,
            direction: d,
            kinds: ks,
            description,
        } => MessageOverview::request(RequestOverview::mk(
            LString::new(method),
            direction(*d),
            kinds(ks),
            LString::new(description),
        )),
        E::RpcRequest {
            method,
            description,
        } => MessageOverview::rpc_request(RpcRequestOverview::mk(
            name(method),
            LString::new(description),
        )),
        E::Notification {
            method,
            direction: d,
            kinds: ks,
            description,
        } => MessageOverview::notification(NotificationOverview::mk(
            LString::new(method),
            direction(*d),
            kinds(ks),
            LString::new(description),
        )),
    }
}

/// `protocolOverview`: the complete overview of the Lean LSP API, request by request.
#[lean_obj::lean_export(
    "_private.Lean.Server.ProtocolOverview.0.Lean.Server.Overview.protocolOverview",
    module = "Lean.Server.ProtocolOverview"
)]
pub fn protocol_overview() -> LArray<MessageOverview> {
    LArray::from_vec(ENTRIES.iter().map(entry).collect())
}
