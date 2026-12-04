# Native theorem audit transport: source milestone M1

This additive source implementation targets the independently cleared theorem
audit specification `961ff2200fd21fd41f28518c1e2384b37fdcbcf21f6b30f90c8f7a2ebb0dc527`.
It implements the closed byte-stream consumer and compound structural checks.
It does **not** contain a Lean emitter, a successful audit transcript, a kernel
run, an authenticated run contract or ACK, an E7 provider inventory, or a launch.
All actual acceptance, execution and full-port flags remain false. Original D
is still unmet. The eleven imports and alias candidate remain byte exact.

The implementation is `evidence/native-explicit-theorem-transport-source-v1/transport_consumer.py`.
It takes four explicit inputs: complete raw stdout bytes, an independently
collected ACK, an independently bound run/provider/environment contract, and
the pinned pure structural model from the old specification. It reads no paths,
loads no artifacts and executes no subprocess. Successful return means only
that these supplied serialized objects are mutually consistent under this
schema. It never authenticates the contract or collector by trusting their own
echoed identities, and never returns actual audit, kernel, compiled-trust or
full-port acceptance.

The immutable manifest and freeze bind code, tests, all results, the initial
fixture failure, and all prerequisite source pins. No old specification/helper
is edited. This is a reviewable first implementation milestone; the separate
Lean emitter and its selected-source/API review remain required before a full
implementation can be cleared.

## Closed transport and external contract

Every line is canonical UTF-8 JSON plus LF. All numeric JSON tokens are rejected
at parsing, including `1e999`, even in unknown or nested fields. Nat and integer
fields are canonical ASCII decimal strings. Duplicate keys, BOM, invalid UTF-8,
unpaired surrogates, whitespace differences, blank/log records, truncated lines,
extra records and unknown fields fail. The old structural constructor grammar
still checks every raw Name/Level/Expr/Syntax/metadata/ConstantInfo field.

The exact ordered sequence is header; N constants; four roots; N compiledView
rows; compiledObligations; footer. The independent contract fixes exact four
roots, main module, universe policy, candidate/emitter/run-contract hashes,
nonce, source/tool authority identities, the sorted complete expected constant
Names, the sorted complete **final** csimp map, provider/origin references,
private-companion manifest identities, the compiled-obligation manifest and
expected captured stderr identity. The contract schema is
`native_explicit_theorem_run_contract_v1`.

This contract is an interface requirement, not a newly invented observed
environment inventory. Obtaining the independent complete constant/provider
set, including locally generated audit declarations and private/IR companions,
is an explicit unresolved supplier obligation. The implementation must not use
the candidate stream itself to manufacture that independent expected set.

Header schema is `native_explicit_theorem_audit_raw_v1`; it carries the exact
contract header identities plus `checkedConstantCount` and `checkedCSimpCount`.
Each constant has its zero-based contiguous index, full ConstantInfo, explicit
local/imported module origin and provider reference. Imported origins preserve
the module index; local origins remain distinct. Both SMap stages must be
enumerated by the future emitter. The consumer compares complete Names/order
against the independent contract and reconstructs closure itself.

Each root row binds the complete declaration's type/proof hashes, exact ordered
universe list, original member of the pair, raw and alpha comparisons, proof
check, inferred type, proof definitional equality, type check and inferred sort,
pair definitional equality, explicit alias application result, stock/uncached
axiom lists, expanded graph digest and errors. Outcomes are closed `ok/value`
or `error/error` objects; any reported error or missing/false required result
fails. The consumer checks observed kernel-result shape and consistency; it is
not a replacement kernel and cannot verify a fabricated kernel `ok` itself.
Actual kernel/provider authenticity remains a separately enforced gate.

The footer requires exact row-class counts, four actual Boolean completion
bits, no errors, the exact ordered open-gate list and `sourceAuditComplete=true`
for a consistent complete source report. This field alone grants nothing:
missing structural/judgment rows, contract mismatch or absent ACK fail before
return. **This milestone cannot produce such a report**, because it has no
emitter or actual kernel observations. Synthetic positive fixtures deliberately
use abstract expressions and reported judgments that are not Lean proofs.

The collector ACK schema is `native_explicit_theorem_collector_ack_v1`. It binds
nonce/run contract, independently measured stdout SHA-256, byte/record counts,
captured stderr identity/length, collected/complete Booleans, and producer exit
`"0"`. A complete-looking prefix, recomputed producer hash, stale ACK, missing
collection, nonzero exit, changed stderr or missing footer fails. Authenticating
the collector itself, supervising writes/processes and enforcing resources are
not implemented by this pure consumer.

## Compound checks and compiled-view limits

All four roots must be raw theorem declarations with available values and
exactly the ordered universe list `[w]`, including unused binders. All raw
expressions must be closed and all constant universe application arities match
the referenced declarations. Missing expanded dependencies fail globally.
For aliases, every proof lambda domain is compared to its declared forall
domain under binder-display-only alpha normalization, and BinderInfo is exact.
Then the six/five-lambda application spine must call the original at `w` with
the exact descending de Bruijn arguments. Thus the three acknowledged partial
helper limits are closed by the compound consumer without changing old helpers.

Stock-semantics axiom reachability is recomputed from raw expressions with a
visited fixed point. Every root requires exactly propext, Classical.choice and
Quot.sound, with neither duplicates nor sorryAx; unsafe/partial logical paths
fail. Expanded structural edges are separately reconstructed and bound. The
raw-vs-alpha positive test retains unequal binder display names without erasing
metadata, BinderInfo, constants, levels or expression structure.

Every raw constant gets one compiledView in the same name order. Raw declaration
safety determines isUnsafe/isPartial. Extern attribute presence is preserved
separately from its ordered entries, including the distinction between none and
some empty. implementedBy and regular/builtin initializer options distinguish
none, some anonymous, and some named target. IO Unit flags are derived exactly
from some anonymous, as the retained InitAttr source specifies. All referenced
replacement/initializer/csimp declarations must be present. Per-source final
csimp entries must equal the independent complete final map; this does not
recover overwritten historical replacements or phase/callsite selection.

The ten mandatory open gates are environment enumeration/provider identity,
private/IR companions, full initializer source/IR/native order, source/compiler
evaluation, compiled provider resolution, replacement correspondence, csimp
history/phase/callsites, PtrEq representation, kernel FFI authentication and
protected-tree no-artifact observation. This version refuses to mark any of
them closed. A later independently reviewed successor is required to consume
actual evidence of closure. Getter absence does not establish completeness.

## Pure validation and preserved development

The final supplied suite has 424 passing synthetic cases. It covers every
transport field omission and unknown field, every contract/ACK omission,
byte/count/exit/status mismatches, all six row phases with numeric overflow,
duplicate keys and malformed UTF-8, missing/reordered rows, missing providers
and graph declarations, universe arity, exact three axioms, rehashed alias
domain/visibility/unused-universe counterexamples, false/error kernel rows,
anonymous initializer preservation, extern presence and the complete final
csimp-map boundary. Positive unsafe/partial entries outside logical reachability
remain inventoried with compiled trust open. Pure execution denies file opens,
subprocess creation and sockets while validating fixtures.

The first suite result was 390/394: four malformed-contract fixtures failed
while their harness tried to build an ACK from the deliberately removed fields,
before reaching the consumer. Original source/result and the explanation are
retained; the corrected harness passed394 without changing the consumer.
Additional cases passed410. A subsequent source review tightened extern-option
presence and independently bound final csimp coverage; both earlier code/test
snapshots remain preserved. The final424 suite passes. No failed Lean/compiler
or runtime attempt is implied by these synthetic fixture iterations.

Remaining implementation work is the selected-source-bound Lean structural
serializer/emitter, exact no-file-output transport, command/context plumbing,
kernel API use and complete-view enumeration. E7 remains separately open under
the unchanged eleven imports. Runtime resource/memory admission must account
for this consumer's full in-memory byte/JSON/graph representation; no such
budget is inferred from tiny fixtures. No actual sourceAuditComplete or theorem
acceptance can be claimed before the emitter, supplier contracts and their
independent reviews and actual evidence exist.
