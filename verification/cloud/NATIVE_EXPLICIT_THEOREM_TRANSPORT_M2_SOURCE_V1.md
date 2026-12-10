# Native theorem transport M2: stderr consumer and collector contract

This additive milestone implements a pure stderr consumer under the reviewed
output-route proposal. M1 is unchanged. No Lean emitter or process collector is
implemented or invoked. The consumer takes six explicit inputs: complete actual
stdout bytes, complete actual stderr bytes, canonical ACK bytes, canonical
collection-record bytes, an independently bound run/provider/environment
contract, and the exact pinned M1 structural model. "Actual" here specifies the
caller's required source of the bytes; the pure function cannot authenticate
that source. A successful result is supplied-object consistency only and keeps
all runtime, collector, kernel, compiled-trust and full-port acceptance false.

## Channel and collection checks

The distinct raw schema is `native_explicit_theorem_stderr_audit_raw_v1`.
Header fields include `auditChannel="stderr"` and the Boolean
`stderrAsMessages=false`. The distinct run contract requires that same channel,
a false `requiredStderrAsMessages`, and expected stdout hash/length equal to empty
bytes. The code requires the supplied stdout byte string itself to be empty.
It processes the entire supplied stderr byte string as canonical UTF-8 JSON
records plus LF; it does not extract messages, remove diagnostics, swap streams,
or call M1 with a synthetic ACK. Missing, duplicate, extra or malformed records
remain refusals. The observed inner option does not prove the outer wrapper's
condition; both effective conditions and the OS stream binding remain external
authentication obligations.

ACK schema `native_explicit_theorem_stderr_collector_ack_v1` retains the fields
approved by the route proposal. The stdout and stderr hashes and lengths always
describe their actual named channels. `records` counts stderr records. The ACK
is supplied as one canonical JSON object plus LF, so duplicate keys, numeric
JSON tokens, whitespace differences and incomplete framing cannot be hidden by
an upstream JSON parse. Nonce, run-contract identity, zero exit, collected and
complete flags are required and checked against the exact input bytes.

The new companion schema `native_explicit_theorem_stderr_collection_v1` provides
the closed source contract for EOF and terminal observations. It binds the exact
ACK bytes by hash and length, the same nonce/run contract, both exact stream
hashes/lengths, both EOF and complete flags, both false truncation flags, and a
collected, exited, zero-status terminal. Timeout, resource stop, cancellation,
collector errors and incomplete collection refuse. All these fields are typed:
numeric `0` or `1` cannot replace Booleans. The consumer returns exact ACK and
collection-record hashes for the outer authenticator to bind.

This companion record is a new reported observation format, not an original
linux_job receipt or an exact tool response. The future collector must retain
the original native runner, launcher and explicit tool-terminal evidence, and
bind those artifacts with the raw streams, ACK and collection-record hashes in
its independently reviewed provenance. This pure function does not receive or
verify that provenance. A fabricated but mutually consistent complete collection
can pass; its return still explicitly denies collector authentication and proof
acceptance. No supplied EOF flag is treated as proof that an actual read reached
EOF. A printed footer or successful flush is not a substitute for both EOFs,
process exit and explicit terminal collection.

## Preserved semantic boundary

The construction script checks that twenty existing helper functions have
identical ASTs. The full constant, root, graph, compiled-view, obligation and
footer validation block is byte-identical to M1; its schema discriminator now
selects the new raw schema. The provider/environment/authority contract tail is
also byte-identical. The exact source diff and block hashes are retained.

Consequently the exact four roots, closed constructor grammar and expressions,
complete independent expected-constant list, ordered final csimp map, provider
origin checks, exact `[w]` universes, raw/alpha distinctions, lambda domains and
BinderInfo, alias spines, visited raw and expanded graphs, exact three axioms,
unsafe logical rejection, reported kernel-result checks, extern presence,
anonymous initializers, replacement references and all ten explicitly open
compiled-trust gates are retained. Nothing in this change authenticates those
suppliers or executes kernel judgments. In particular, provider roles may share
an origin, unique authenticated per-declaration selection remains open, and
reported kernel `ok` values remain serialized claims.

The eleven-import alias frame, seven environment-binding names, codec sources,
root meanings and original requirement D are unchanged. M2 consumes no
environment values and does not instantiate the actual run contract or its
authority rows. The separately frozen binding contract's exact two authority
rows must still be selected by an authenticated future supplier. The inherited
generic authority checks are preserved rather than silently claiming that
supplier is implemented.

## Future collector source contract

`collector-source-contract.json` describes the required future collector state
machine. It is not executable collector code and contains no actual process
identity, CLI, nonce, resource bound, EOF, exit or accepted transcript.

1. Bind the reviewed source, tool/provider, runtime-option, environment and
   serial-run authorities before executing a separately approved command.
2. Own separate binary stdout/stderr capture channels and drain both without
   merging, decoding, line filtering or trusting producer-declared lengths.
   Fix and review resource/byte bounds before launch; exceedance is failure.
3. Preserve exact raw bytes, every read error/truncation, actual process/group
   outcomes and original runner/launcher evidence. Never infer EOF from silence,
   a footer, flush, timeout or zero-byte content supplied by the producer.
4. Require actual EOF on both complete channels, a waited zero exit, no timeout,
   cancellation/resource stop, and explicit terminal collection. Producer flush
   completion is a separate source/runtime obligation.
5. Construct the ACK from independently measured raw streams and externally
   supplied nonce/run-contract identity. Then construct the canonical collection
   record from those observations and exact ACK bytes. Do not derive independent
   authority, provider or complete-environment facts from the candidate stream.
6. Publish both raw streams, exact ACK/collection bytes, the original terminal
   and complete provenance in fresh exclusive evidence. Bind the exact selected
   consumer/model bytes and retain its result. A consistency result alone never
   promotes any theorem or closes a compiled-trust gate.

The full provenance authenticator, concurrent process collector, emitter,
effective-option checks, compiled codec tests, stream/provider correspondence,
protected-tree observations and resource admission remain unimplemented here.
All actual anchors are null. No original artifacts, tools, environments,
archives, processes or locks were inspected.

## Pure validation

The adapted M1 suite contains 429 cases, including five new field-coverage cases
arising from M2's channel/option fields. Another 112 cases cover M2 stream roles,
nonempty stdout, exact ACK/collection wire framing, every collection field,
EOF/completeness/truncation flags, collected terminal statuses, coercions and
synthetic stream swaps. All 541 passed: 13 positive consistency cases and 528
refusals. The positive fixtures are fabricated structural data, not Lean proofs
or observed process collections. File-open, Path.open, subprocess and socket
operations are blocked during pure validation. Source/model bytes are loaded
from exact repository paths before the fixture block.

The successful pure test session is retained with its exact launch and collected
tool result. There was no failed M2 test execution. Earlier M1 and route-design
failures remain preserved under their original identities. No actual execution,
proof, origin usability or full-port acceptance follows from this packet.
