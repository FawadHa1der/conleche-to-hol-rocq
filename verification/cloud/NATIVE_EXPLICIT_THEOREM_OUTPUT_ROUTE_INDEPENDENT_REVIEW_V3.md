# Independent review of native output-route source design V2

The frozen V2 proposal passes this bounded source review. No blocking finding
was found in its description of the retained isolation wrappers, option path,
or versioned successor interface. This is not a working emitter, a runtime
stream correspondence, an accepted audit, or authorization to execute one.

The candidate remains byte-identical at SHA-256
`00dc37328f8092bae636a99e7241c2c9cf08e9e63703e70be5673587825c55d2`;
its author manifest remains
`7c38cc22821e529609671e9d9808678075ce1a05738c48ec9ece642960b5aee6`.
The review rehashed all 36 author input pins and reconstructed all 25 source
anchors. Those anchors cover 11 distinct source files. The author's separate
12-owner census also includes the pinned selected-Git `src/shell/lean.cpp`,
which has no excerpt. Four additional retained-source spans check command
option-state initialization, scoped option access, top-level command handling,
and the explicitly named setup-file path. No new upstream source was acquired.

## Source findings

`BuiltinEvalCommand.lean` lines 228–251 and 274–279 place `run_cmd` inside an
isolation wrapper whose stderr substitution is conditional on
`Core.stderrAsMessages.get (← getOptions)`. Independently,
`Lean/Language/Lean.lean` lines 755–786 wrap top-level elaboration with the
option from `scope.opts`. `Init/System/IO.lean` lines 1799–1809 always replace
stdout but replace stderr only when the supplied Boolean is true. Therefore
both surrounding option values must be false for this source path to retain
the inherited stderr stream. Neither ordinary `run_cmd` nor a new custom
command supplies an unisolated raw-stdout route through the top-level wrapper.

The registered option name is the bare `stderrAsMessages`, while its generated
Lean accessor is `Lean.Core.stderrAsMessages`. The source supports the CLI
argument `-DstderrAsMessages=false`; it does not support treating the accessor
name as that CLI key. The registration defaults to true. Shell option overrides
merge after CLI parsing, and setup options could merge later, so the argument
alone proves no effective value. The proposal correctly excludes setup and
incremental paths, weak or duplicate options, option mutation, and stream
replacement, and requires checking the effective option before any audit write.
The additional `Command.mkState` and `MonadOptions` excerpts connect the parsed
options to scoped command options, but a future complete source assembly must
still preserve the surrounding scope. An internal false value alone is not
proof that an already-entered outer wrapper used false.

The retained stream API supplies `FS.Stream.write : ByteArray → IO Unit` and
`flush : IO Unit`. `IO.getStderr` denotes the current thread's Lean stream;
its opaque external implementation does not establish correspondence with an
external collector's OS stderr. Initializers run before normal shell option
processing, and conditional isolation also appears in asynchronous command and
Core paths. The proposal leaves these runtime, initializer, provider and stream
obligations open. Its flush requirement does not stand in for EOF or explicit
terminal collection.

The alternative JSON-diagnostic route has a larger correspondence surface:
messages pass through formatting and severity/silencing/error-limit decisions
before JSON output and snapshot traversal. The proposal does not select this
route and does not claim that it has been proved inherently lossy.

## Interface and finite checks

The successor uses distinct raw, run-contract and collector-ACK schemas:
`native_explicit_theorem_stderr_audit_raw_v1`,
`native_explicit_theorem_stderr_run_contract_v1`, and
`native_explicit_theorem_stderr_collector_ack_v1`. The whole original stderr
byte string is the payload, with complete stdout required to be empty. ACK
stdout and stderr identities describe their actual streams. The header binds
`auditChannel="stderr"` and Boolean `stderrAsMessages=false`; the contract
requires that effective Boolean and the empty stdout hash/byte count. It does
not require a self-referential expected payload hash. A separately reviewed
successor collector and consumer must preserve the M1 semantic requirements;
silently relabeling streams or feeding a synthetic swapped ACK to M1 is refused.

Exact AST extraction executed only the author's pure proposal predicates and
interface/fixture/model statements, not its main function or source-acquisition
and freezing code. It reproduced all 34 proposal checks and eight isolation
models. Another 88 independent cases check closed shapes, all 37 Boolean leaves
against numeric aliases, invented actual bindings, CLI spelling and duplicates,
schema separation, ACK roles, and a separately expressed eight-case composed
wrapper model. Two further cases reproduce the historical coercion defect:
the frozen V1 predicate accepts numeric `0` substituted for Boolean `false`,
and frozen V2 refuses it. Thus 132 finite source/model cases passed. None is a
Lean execution, a stream experiment, or a proof of the runtime route.

The main pure check has explicit tool exit 0, chunk `4537bc`. The two historical
counterexample cases were first retained as an inline result; after its exact
tool output was unavailable through truncation, a separate retained script
rechecked them with explicit exit 0, chunk `b3606d`. Both result artifacts are
preserved. The successful audit-hook runs report no prohibited access attempts.

The first independent review script stopped before its pure cases because it
incorrectly required all 12 retained owners to appear among the anchors. Its
source, explicit exit-1 collection, and diagnosis remain in the V2 reviewer
packet. Fresh V3 separates 11 excerpt owners from 12 retained source owners.
This was a reviewer census error, not an author-candidate change. The original
V1 numeric-zero defect and its frozen evidence also remain unchanged.

## Limits and remaining gates

This review reads retained repository source and executes finite Python
proposal/model checks. It performs no Lean/compiler/kernel or collector run;
no environment-value, current-provider/prefix, resource, process, lock or archive
payload inspection; and no route implementation. It does not authenticate an
installed binary from distribution source inventory or turn selected-Git source
authority into binary correspondence. Candidate sources, prior evidence, M1,
the eleven imports, the seven bindings and the codec freeze remain unchanged.

The complete emitter and versioned consumer/collector remain unimplemented.
Compiled Lean codec known-answer and roundtrip checks; both actual wrapper
options; current Lean-to-OS stream correspondence; initializers and protected
tree; independent environment/provider suppliers and run contract; fixed
resource bounds and serial admission; complete raw capture, EOF and terminal;
and final structural, recursive-kernel, correspondence and compiled-trust audits
remain mandatory. All ten compiled gates remain open. No actual command, option
observation, provider, nonce, run contract, stream observation, ACK or accepted
report is supplied here. `original_D_satisfied`, execution/runtime/proof
acceptance, and `full_port_complete` remain false.
