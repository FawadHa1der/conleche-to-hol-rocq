# Additive runtime receipt consumer: source-only contract

The new pure module `verification/cloud/hol_stage2_linux_receipt_v1.py` exposes
`consume_runtime(runtime_bundle, runtime_anchors, provider_bundle, provider_anchors)`.
Every bundle value is explicit raw bytes. No callback can supply an approved
poststate, origin, provider relation, or readiness result. The public function
directly invokes the independent typed origin/provider byte validator. Historical
baseline terms must come from its fixed root-to-auditor-to-ledger chain.

This is a consistency consumer, not a runtime implementation or proof acceptance.
Successful private fictional replay is not production origin validation. The
public return always has `ready`, `activation_authorized`, `proof_acceptance`,
and `full_port_complete` false. Actual acceptance anchors remain null. No actual
runtime, provider payload, process, resource scan, compiler, archive, lock, or
original proof payload was inspected or executed for this source work.

## Byte bundles and anchors

The runtime bundle has exactly 31 members: six `runtime/` files (`request.json`,
`admission.json`, `events.jsonl`, `samples.jsonl`, `command.log`, `receipt.json`),
21 `protocol/` files named by `PROTOCOL_FILES`, `capture.json`,
`outer-terminal.json`, `root-activation.json`, and the exact frozen
`audit-contract.json`. Every member
has a separately supplied expected SHA256 in `complete_member_hashes`. Critical
request, receipt, capture, outer-terminal and root-activation hashes are repeated in closed anchor
fields and must agree. The outer record is distinct from receipt and capture.
Templates contain null actual anchors, which refuse consumption.

The provider bundle and anchors use `validate_binding_bundle` directly. Its
projection supplies complete baseline terms and digest, measured baseline registry,
ordered 35 loads, command, cwd, environment, runtime executable identity, complete
inputs, source pins, origin/provider binding paths and hashes, generation start,
nonce, exact-request digest and immutable request-file path/hash. The runtime
request must match that projection. The root activation and independent source
review descriptors must be authenticated inputs; this consumer does not create
those approvals. The independent source review is a prior provider input. The
root activation is a separate later runtime member and extends runtime inputs
by exactly its unique path/hash. That path cannot overwrite a provider input
or fall inside either closed runtime output directory.

The activation binds the provider `exact-request.json` SHA, digest-file SHA,
nonce, run directory, source-review SHA, origin/provider binding SHAs and complete
generation-clock SHA. It never binds the later runtime request that contains its
own hash. This removes the transitive activation/request generation cycle. Its
closed scope is one exact bounded trial. `root-activation-template-v1.json` has a
null activation flag and actual fields; only a separately root-pinned actual
record with `activation_authorized: true` can pass this gate.

The projection also provides `runtime_native_files`, keyed by exact canonical
path with `{sha256,dev,ino,mode,nlink,size,mtime_ns,ctime_ns,elf_needed,soname,root_kind}`,
and `requires_runtime_native_attestation: true`. A matching SONAME or candidate
dependency graph is insufficient to establish actual loader selection.

## Missing V1 capture is a blocker

Frozen V1 persisted owned process subsets, input summaries and successful markers.
It did not persist complete process enumeration and raw stat/executable frames,
a total sample/action/publication timeline, all six full input observations,
final complete protocol stat/membership frames, the preflight-to-runtime clock
gap, or an independently collected outer wait. Missing additive capture raises
`CaptureGap`; the consumer cannot reconstruct those facts from a successful log.

The additive capture must be outside V1's closed five-file evidence inventory.
V1 also rejects the new `request-digest.txt` protocol member. Consequently a
separately reviewed additive adapter/capture successor and controls-v4 are required.
The frozen V1 adapter and source packet remain unchanged.

V1's declared generation order embeds a request digest in compiled controls while
the request includes those control object hashes. That declared order is not
constructible as written. This is not a claim about SHA256 fixed-point impossibility.
Controls-v4 instead embed only nonce and fixed paths, then read the immutable
nonce-bound digest file after compilation. `exact-request.json` hashes the exact
ordered objects, baseline bytecode, closure and resource policy; it excludes the
derived digest-file hash. Digest-file bytes are exactly nonce, LF, request digest,
LF. They never select runtime paths, code or load order.

## Required additive observations

`additive-capture-template-v3.json` fixes the current closed top-level schema.
Earlier templates are preserved drafts. Actual
observations include:

- Supervisor process birth/lineage and executable identity, baseline PID, complete
  prelaunch raw process table, admission memory/disk, and monotonic preflight and
  runtime-start clocks tied to the provider's complete generation origin.
  Exact UUID-plus-LF boot identity bytes and generation-clock SHA must match the
  provider projection and the outer collection record. Initial runtime input
  observations must start after the authenticated final build/provider/observer
  job finished; all runtime and outer gaps remain inside the generation cap.
- Six ordered input observations: initial, baseline, proof, postaudit, terminal,
  final. Each has start/end clocks, full before/after Snapshot files/paths/trees,
  and its recomputed summary. Inputs and aliases remain exact across all gates.
  Canonical names are derived from the captured ancestor/readlink chain, with
  integer-only file kinds and every intermediate alias present. Missing alias
  hops are refused; the future capture successor must retain those observations,
  which a legacy Snapshot may omit. The provider projection's prior artifact
  input identities and complete alias closure must equal the initial runtime
  identities. Late origin/provider binding documents, request-digest file and
  root activation are separately observed at runtime.
  This is finite before/after observation, not atomic write-and-restore protection.
- A total indexed timeline of complete samples, baseline/proof/postaudit/terminal
  gates, held zero-status zombies, six exclusive fsynced ACK writes, exact parent
  reap reports, direct baseline wait, and final complete collection. Each step
  records protocol membership and hashes. Raw samples contain enumerated PIDs,
  exact raw `/proc` stat strings, and executable before/after frames bound to
  unchanged birth/parent/group/session identities. Samples and all events must
  reproduce the frozen FSM journals exactly, including JSON numeric types.
- Seven rich request-file observations: prelaunch and before each ACK. Each
  captures exact canonical path, SHA, start/end clocks, and equal before/after
  `{dev,ino,mode,nlink,size,mtime_ns,ctime_ns}` frames. The file must be regular,
  readonly, single-link, same identity through final collection, and freshly
  checked after the latest complete sample before each ACK.
- Complete final identities and hashes for all 21 protocol files. No aliased,
  unknown, vanished, premature or preexisting host ACK is accepted.
- `native_checks` for each of the six ACK filenames and `final`. Each records
  start/end clocks and every live non-zombie worker in PID order, with raw stat
  before/after, canonical lowercase hex encoding of complete raw maps bytes
  before/after, and rich before/after stat plus SHA frames for every mapped native
  file. Native frames must finish before their ACK and follow the latest sample.
  Mappings are ordered, non-overlapping, page-aligned, within 64-bit addresses,
  and bound to unchanged worker birth/parent/group/session identities. Every
  file-backed mapping selects an exact expected device/inode/path; the complete
  mapped-file set equals the reachable provider set. Each expected ELF has an
  executable mapping and all observed code/data mappings are checked. Unknown
  files, deleted aliases, changed maps, changed file bytes/stats and anonymous
  executable mappings are refused. Only inode-zero `[vdso]` and `[vsyscall]`
  executable kernel regions are classified outside file-provider scope. The last
  live terminal map capture precedes `shutdown.txt` after the terminal fullstate
  gate; final capture has an empty worker list after collection. These are finite
  observations; they are not an execution or mapping reservation between samples.

The raw log prefixes must satisfy frozen baseline, postaudit and terminal full
state gates and all 13 exact stage2 labels. This includes all 146 paired exports,
37 declarations, 46 witnesses, three new zero-arity types, complete definition,
rewrite, constant/type membership and actual fullstate delta. It never substitutes
witness names or historical registry guesses for typed terms and measured state.

## Outer collection and limits

The separately anchored outer record binds exact inner receipt/capture hashes and
supervisor birth/executable identity, observes that supervisor held as an exit-zero
zombie with unchanged parent/group/session identity, records a direct integer-zero OS wait, and supplies a final complete table
with no owned survivors. Its parent is distinct and matches the captured lineage.
The true generation/runtime clocks, memory reserve, disk floor and unchanged OOM
counters extend through outer collection. No marker substitutes for the direct
baseline wait, nested parent reports, or outer wait.

The public positive path requires real fixed-root origin bytes, authenticated
provider and loader observations, reviewed capture implementation, concrete root
authorization, actual execution, and independent terminal collection. None is
supplied by these fictional tests. Independent term registration and root proof
acceptance remain pending after consistency replay.
