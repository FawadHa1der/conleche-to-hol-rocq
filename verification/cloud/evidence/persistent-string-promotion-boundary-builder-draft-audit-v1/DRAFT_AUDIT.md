# Draft materializer interface audit

This folder is source-only draft audit evidence. It is not independent source
clearance, an actual boundary review, actual history validation, physical file
identity evidence, compiler authorization, or proof acceptance.

The confirmed construction defect was the conflicting `bind` interface: the
unchanged V6 `legacy_predecessors` calls `snapshot.bind(path)` and unpacks two
path labels, while the draft `Memory.bind(path, sha256)` returns bytes. The
exact-callsite witness preserves that TypeError and shows the explicit
`RetainedSnapshot` view satisfying the same pinned callsite. Its three
predecessor providers are explicitly fictional routing fixtures; this test does
not validate their historical predicates.

The independent true-buffer API test passed 27 checks on source
`b008c23023ed14a7eb573a704da05bd4165e5a0feea26bda1343524bbeec60f7`.
These cover expected-hash keyword arguments, digest return with `retain=False`,
pair-valued lexical `PurePosixPath` labels, file/JSON access, wrong or unlisted
hashes and paths, and binary-LF-compatible line iteration including embedded
CR, VT, FF, a control separator, Unicode, empty input and a final partial line.
Filesystem, process and network entry points are denied during these fixtures.

The nested source census records the exact source hashes, selected function
sets, callsites, signatures and return contracts. Its materializer source is
`1b35038a8f758881cfc546b1f25433be615733ce368d5d1f86e262a018c17a47`.
No selected predecessor or nested callback requires `tree`, `inventory`,
`open_regular`, `finish`, `paths`, `trees` or `closed`. The supplied snapshot is
used directly after V6 only by recovery `Inputs.raw`, which compares
`snapshot.read(p,h)` with `bound.bind(p,h)`. The full post validator creates its
own captured-byte `Retained` and fresh-map `TrackedSnapshot` adapters. Their
resource/guard callbacks do not require the missing physical snapshot methods.

The extracted V8 guard's unused `strict_json` parser initially lacked its
`math` global. The author added it after this audit reported the latent issue.
Current preparation calls `Memory.json` rather than that extracted parser, so
this was not the observed predecessor blocker.

The draft's production preparation and materialization route through the
unchanged pinned predecessor, complete auditor-bundle, later-history and V8
final boundary validators. Existing issuance fixtures explicitly use routing
spies and only establish construction/routing; they do not establish a valid
full historical chain. The evolving final decoder-outer integration has not
been given independent clearance by this audit. Its exact source, peer and
template pins still require the author's completed integration and subsequent
review.

All inspected payloads were named source files or source-only review metadata.
No original runtime metadata, proof artifact, archive, resource observation,
process state, lock, compiler, proof job or Git operation was accessed. The
recorded witness sources have since changed during author integration; their
hashes and tool returns are preserved without being relabeled as final-source
tests. `proof_acceptance=false` and `full_port_complete=false` throughout.
