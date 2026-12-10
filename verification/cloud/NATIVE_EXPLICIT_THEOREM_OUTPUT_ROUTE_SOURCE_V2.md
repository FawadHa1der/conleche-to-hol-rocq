# Native theorem emitter: output-route source proposal V2

This is a source-only route comparison and a proposed successor interface. It
does not run Lean, inspect a process or installed provider, read an environment
value, implement a collector, or establish an observed output stream. The
existing M1 consumer, aliases, eleven imports, bindings and codec freezes remain
unchanged. All actual execution and acceptance flags remain false.

The first source packet and its 29 passing design fixtures remain frozen. A
post-freeze counterexample showed that its proposal-only Python dictionary
equality allowed numeric `0` in a false Boolean field. V2 adds recursive numeric
rejection and five explicit coercion cases; it changes neither the selected
route nor the proposed runtime schemas. This was not a Lean or collector attempt,
and the independent M1 consumer was unaffected. The exact counterexample and
prior freeze are bound as inputs.

## Selected route and the two stdout blockers

Use the existing `run_cmd` path with an explicitly configured stderr audit
channel, subject to independent review of this proposal and later implementation.
The single additional CLI option is `-DstderrAsMessages=false`. The emitter must
read the effective `Lean.Core.stderrAsMessages` option, fail unless it is false,
and record that false Boolean in the new header before writing audit records.
It must write canonical UTF-8 bytes plus LF to the current `IO.getStderr` stream
using `FS.Stream.write`, then explicitly flush after the final footer. It may
not replace a stream, set an option, reopen an OS file descriptor, open an output
file or launch a process. No custom command elaborator is required by this route.

This is a conditional source design, not an assertion that the current Lean
stderr stream already equals the externally captured OS stderr channel. Exact
provider, initializer, primitive and stream correspondence remains open.

The retained `BuiltinEvalCommand.elabEvalCoreUnsafe` encloses `run_cmd` evaluation
in `IO.FS.withIsolatedStreams`, then converts nonempty captured output to an
informational message. Separately, `Language.Lean.doElab` encloses every top-level
command in the same helper and turns its output into another informational
message. A custom command alone therefore does not establish raw stdout.
`Elab.async=false` does not remove the shown top-level wrapper. Both wrappers
pass the effective `Core.stderrAsMessages` value as `isolateStderr`.

The exact retained IO helper always substitutes stdin and stdout. For stderr it
executes `(if isolateStderr then withStderr ... else id)`. Thus, when both relevant
options are false, neither shown wrapper substitutes the current stderr stream.
This finite source fact does not authenticate the implementation selected at
runtime or rule out unrelated output from imports or other tasks. Any such
extra bytes must make the later closed consumer refuse; they must not be filtered.

## Option authority and application order

`stderrAsMessages` is a registered Boolean with default true. The registration
macro quotes the literal identifier supplied to it. Its CLI key is therefore
`stderrAsMessages`; `Lean.Core.stderrAsMessages` is the accessor declaration, not
the CLI spelling. Strong, exact CLI parsing is required: no `weak` prefix,
duplicate option, late `set_option`, setup file or incremental input is allowed.

The selected C++ shell enables initializer execution before processing options.
Lean's shell parses `-D` into `ShellOptions.leanOpts`, then **merges build-time
`Internal.getOptionOverrides` afterward**. The frontend can additionally merge
setup-file options over CLI options; this route excludes setup files. After
imports, `Language.Lean.reparseOptions` validates the registered option and
constructs the command state with those options. The top-level wrapper reads its
scope's options, and the nested evaluation wrapper reads the command options.
The proposed emitter must check the effective option itself; spelling the CLI
argument alone does not prove its final value or those of imported initializers.

Keep the earlier trust-zero, one-thread, synchronous elaboration, profiler and
trace settings and absence of output/incremental/setup/run/plugin flags. This
proposal changes only the named output option and transport interface. It does
not reauthorize the CLI recipe or infer that it has no side effects. Full
before/after protected-tree and process evidence remains required.

## Why the JSON-diagnostic route is not selected

The alternative `--json` route is supported at source level: shell option `J`
sets `jsonOutput`, frontend reporting calls `SnapshotTree.runAndReport`, and
`reportMessages` prints each nonsilent `Message.toJson` with `Json.compress`.
However, the captured bytes first become a UTF-8 String, then `MessageData`
through the String-to-Format coercion, then a formatted String in `serialize`,
then a derived `SerialMessage` JSON object. Reporting also applies severity
overrides, silence and error-limit behavior, and traverses the snapshot tree.
An extractor would have to prove byte preservation through that path, identify
the unique designated message by independently bound source coordinates and
kind, reject all unrelated diagnostics, and bind both the original complete
process streams and the extracted payload. None of those extra correspondences
is implemented or established here. This is an unresolved larger surface, not
a claim that JSON diagnostics are inherently lossy or unusable.

## Explicit successor interface

The design names a separate `native_explicit_theorem_stderr_audit_raw_v1`
header/footer schema. All M1 structural row contents, root judgments, closed
declaration grammar, exact four roots, axiom checks, provider limitations and
ten open gates remain requirements. The header adds `auditChannel="stderr"`
and `stderrAsMessages=false`. The seven existing environment binding names and
their meanings are unchanged; this adds no environment lookup.

The proposed run-contract schema is
`native_explicit_theorem_stderr_run_contract_v1`. It retains M1's independent
source/emitter/nonce/provider/environment/compiled-obligation requirements,
adds the fixed audit channel and required false option, and replaces the old
expected-stderr fields with expected-stdout fields fixed to empty bytes.
The SHA256 of empty bytes is recorded in `successor-interface.json`. No expected
stderr payload hash is embedded in its own contract: the external collector
measures it after execution.

The proposed ACK schema is `native_explicit_theorem_stderr_collector_ack_v1`.
Its `stdoutSha256/stdoutBytes` describe the complete actual stdout bytes;
`stderrSha256/stderrBytes` describe the complete actual stderr bytes. The new
`auditChannel` is stderr, and `records` counts LF-terminated stderr records.
It retains nonce, run-contract identity, producer exit, collected and complete
fields. Zero exit and EOF on both independently drained streams are required;
stdout must be empty. The audit payload is the complete stderr byte string,
without prefix stripping, regex extraction, line deletion, stream swapping or
fallback to diagnostic parsing. The M1 consumer must not be invoked using a
synthetic ACK that relabels stderr as stdout. A separately reviewed successor
consumer must implement this interface while preserving all M1 semantic checks.

The collector must retain both raw streams, exact byte lengths/hashes, all
receipt/process/resource evidence and the explicit terminal collection. A footer
alone is insufficient. Extra stderr diagnostics, changed UTF-8/line endings,
missing or duplicate records, truncated writes, missing flush, incomplete EOF,
nonzero exit, stale nonce or nonempty stdout must refuse. Flush and EOF are
distinct: successful flush does not substitute for the external terminal/EOF
evidence. Byte/resource bounds must be fixed and reviewed for the complete
emitter before any actual launch; none is inferred from this small source model.

## Evidence and remaining work

`source-anchors.json` retains exact file hashes and byte-bound line excerpts for
the two blockers, IO helper and streams, option registration/parsing/overrides,
frontend setup/header state, and JSON-diagnostic alternative. Source bytes come
from the already retained observer/theorem packets and successful E7 V1/V3/V4
captures. The failed E7 V2 is unused. Distribution inventory identities are not
promoted to Git source authentication or installed binary/provider identity.
The two retained C++ sources keep their separate exact selected-Git authority.

The finite validation checks source anchors and the closed proposal/interface
shape, including adversarial channel/option/ACK-role mutations. Its tiny pure
two-wrapper model only illustrates the explicit conditional substitution in the
retained helper. It executes neither Lean nor a collector and proves no runtime
correspondence. Every prior draft and freeze is preserved.

Required next work is independent route review; a frozen successor consumer and
collector design; emitter implementation with effective-option check and exact
stderr writes; compiled Lean codec known-answer tests; complete environment and
provider suppliers; actual CLI/initializer/stream/protected-tree validation;
resource admission and serial scheduling; complete execution/collection; then
independent kernel, structural, correspondence and compiled-trust audits.
Actual option values, current providers, output observations, executable recipe,
run contract, nonce, ACK and accepted report are all null. Original requirement D
and full-port completion remain unmet.
