# Root operational checklist — unexecuted source proposal

This additive wrapper collects the unchanged V2 completed-auditor command. It
does not authorize execution, issue activation, verify the proof artifacts, or
repair the lost original session 42729. Every actual anchor in this packet is
null. `full_port_complete` remains false. No compiler may use the recovery
certificate or a runner-zero outcome as its scheduling origin.

## 1. Finish source work before fresh activation

Review the separate wrapper packet and its independent source review. Keep the
already frozen recipe, binder, guard, auditor, recovery records and guard root
source review unchanged. The guard root review is
`hol-remaining100-completed-audit-root-source-review-v2.json`, SHA256
`a01c6923f40e9fb6950fa31d88f75ff07cba7ff94a9f0627791fc7cd40d2e041`.

Create a separate outer root source-review record with exactly these ten keys:
`schema`, `issuer`, `recorded_utc`, `source_review_passed`, `blocking_findings`,
`checked_files`, `independent_source_review`, `execution_authorization`,
`proof_acceptance`, `full_port_complete`.
Schema is `hol_remaining100_completed_audit_outer_root_source_review_v1`;
issuer is `root`; pass is true; findings is []; the last three booleans are
false. `independent_source_review` is a closed `{path,sha256}` descriptor;
`checked_files` contains that peer record and all frozen outer-packet files,
the recipe, binder, guard, linux_job, and guard root source review. Source
clearance is not activation. Do not add the new outer files to an old frozen
record; bind the additive review separately.

Authenticate the full root-selected late-input union now, before issuing the
120-second activation: guard-source review's checked files; the finite root
metadata observation and its input refs; recovery peer's checked files; every
descriptor reached by the certificate and activation; and all 106 ordered
receipt descriptors. Conflicts fail. This work does not replace the auditor's
independent artifact checks. Preserve exact paths and hashes, not a guessed
minimum subset. Hash the new outer source clearance too.

The reviewed pure binder takes exactly eight keys:
`root_activation`, `root_recovery_certificate`, `root_source_review`,
`independent_recovery_review`, `producer_result`, `producer_ledger`,
`ordered_receipt_refs`, `late_bound_input_pins`. The first six are closed
descriptors; receipt refs contain exactly the 106 ordered descriptors; the
late map is absolute path -> SHA256 and includes the recipe's own hash and
all supplied descriptors. Its existing `instantiate(recipe,bindings)` result
must be preserved in full, unchanged. Its false authorization/launchable flags
remain false; they identify inert source binding, not a root slot grant.

Use a separate root-owned preparation directory, for example
`verification/cloud/evidence/hol-remaining100-completed-audit-activation-v2`,
for source clearance, fresh observations, activation and concrete JSON. Do
not put precreated files in the wrapper-owned outer directory, child audit
directory or linux_job evidence directory. Do not precreate any of those
three directories. The recipe fixes all three paths.

## 2. Fresh root admission and deterministic binding

Pause competing agent tools/writes for the final boundary. Refresh root
process absence covering the entire authenticated baseline + all 106 leaders
+ every later actual job and every known launcher PID. Use the guard's
`hol_remaining100_completed_audit_root_absence_v2` contract and raw strict
observations; explicitly account for any later jobs. Pure source work does
not count as a proof job. Refresh resources after expensive checks: at least
9 GiB available headroom and 4 GiB disk; preserve the real observations.

Issue the guard's exact 17-key root activation after those observations. Use
the unchanged recipe/guard/root-review/certificate/baseline/plan descriptors,
fresh absence descriptor and fixed report path. Required resource policy is
3600 seconds, 2147483648-byte cap, 7516192768-byte reserve, 0.1-second samples.
All proof/full flags remain false. Bind the activation SHA into the late map,
run only the exact checked pure binder buffer, and freeze the concrete JSON
with its exact SHA. Verify its entire result equals the binder result; review
the exact outer arguments and resulting runner argv before dispatch.

Expensive checks must not consume the activation window. The wrapper checks
age 0..120 seconds immediately before Popen. The guard checks age again after
linux_job hashes declared inputs. Root should issue and dispatch promptly;
if stale, preserve the failure. Never edit a consumed generation or pretend
it produced zero commands. Any retry needs a separately reviewed fresh
exclusive generation and complete scheduling history.

## 3. Exact outer dispatch and collection

The outer argv is exactly:

```
[selected_python, "-I", "-B", "-c", exact_checked_loader_text,
 "--concrete", concrete_absolute_path,
 "--concrete-sha256", concrete_sha256,
 "--outer-source-review", outer_review_absolute_path,
 "--outer-source-review-sha256", outer_review_sha256]
```

`selected_python` is the recipe's pinned Python 3.12. Root must authenticate
the loader file and use that retained UTF-8 buffer as `-c`, not reopen it.
The loader hashes the interpreter and wrapper, then compiles the exact same
retained wrapper bytes before any wrapper code executes. It preserves the
reviewed isolated flags and rejects active runtime overrides. The wrapper
replays the exact pinned pure binder in memory and passes its `command_argv`
unchanged to Popen. That argv contains the previously reviewed exact-buffer
linux_job loader, and the child's argv contains the guard exact-buffer loader.
No shell, argument reconstruction, extra resource runner, or second lock is
added. The resource and detailed admission work stays in linux_job/guard.

Use exec_command with the exact argv safely serialized by root, cwd equal to
the repository, and an output budget sufficient for the complete envelope.
Preserve the exact actual tool arguments and entire structured return. If a
session is returned, collect that exact session until a real terminal return
with exit_code; if exec_command completes directly, that return is also the
terminal. Never infer a terminal tool status from persisted JSON. A lost or
truncated tool result is a collection gap, even if runner metadata says zero.
Do not write a tool session identifier before one has actually been returned.

After source/concrete checks the wrapper exclusively creates the outer
directory. It writes launch-start.json with complete runner argv and its own
PID, parent, group, session, start ticks, raw stat and timestamps. After Popen
it writes runner-start.json with runner PID, complete process identity and
dispatch/return/record timestamps. LinuxJob supplies the separate command
leader in its receipt. All three processes belong in subsequent absence
coverage. The child audit directory remains absent until the child guard
admits and creates it.

Runner stdout and stderr share one raw descriptor:
`runner-combined-output.bin`. No ordering between separate streams is claimed.
The wrapper waits for the actual runner exit and prints exactly one JSON
object plus newline, identical to the value in outer-outcome.json. Its schema
is `hol_remaining100_completed_audit_outer_outcome_v1`. The nested
`runner_combined_output` has exact keys `path`, `exists`, `byte_count`,
`sha256`, `encoding`, `data`. Encoding is `base64`; data includes every raw
combined byte, without a size limit, filtering, decoding replacement or tail
selection. The output can therefore grow; a tool-truncated envelope is not
acceptable collection. The exact outer outcome fields are fixed in source.

Status `runner_zero_exit_pending_root_verification` means only an observed
zero from runner.wait() and no wrapper exception. Failure status is
`outer_or_runner_failure_pending_root_review`; runner exit can be null if
Popen never returned. There is no zero-command claim. Both statuses preserve
false direct_tool_terminal_collected/proof/full fields and a null
root_terminal_verification. Those are wrapper-local statements; root's
separate real tool collection may establish the new session terminal later.

Preserve launch-start, runner-start, transcript and outcome exclusively. Root
adds tool-start.json and tool-terminal-collection.json at the recipe's paths,
using the original structured tool returns; stage them elsewhere first if
the wrapper has not yet created its directory. Pre-source-check rejection
may have only the actual tool failure. After exclusive mkdir, caught failures
produce a failure envelope when writing remains possible. OS kill, power
loss, disk failure or an interrupted wait may leave only partial evidence;
no wrapper can promise a terminal in those cases. Do not overwrite it.

## 4. Required independent root post-audit verification

Match the complete collected tool stdout JSON to the persisted outer outcome
exactly. Require actual tool exit 0, outcome outer_exit_code 0 and runner exit
0; bind concrete, outer review and activation descriptors. Decode base64
strictly and compare every byte, length and SHA256 with the retained raw
transcript. Parse its complete linux_job summary; no ignored extra output.
Cross-check launch/runner identity records and the exact binder argv.

Verify the actual linux_job attempt, request and receipt: one exact guard
command, correct input-map hashes, selected interpreter/loader bytes,
3600s/2GiB/7GiB policy, successful status/zero exit, complete logs and resource
records, exact two output paths/hashes, and correct leader/start/end. Compare
admission to the root activation and all 106 recovered receipt anchors.

Independently check the full unchanged auditor report, not its CLI summary:
status `actual_remaining100_exact516_exports_and_strict_chain_verified`,
106 new commands, 516 exact closed exports, 342 prospective replayed prefix,
exact producer result/ledger SHA256 and all106 receipt hashes; preserved
9733 toolchain frame, prior242 lineage, raw516 export/state/registry/definition
checks and successful final snapshot finish. All report proof/full and
historical registry446stage2 acceptance flags must remain false. No omitted
correspondence becomes accepted through this metadata audit.

Root then issues its separately reviewed terminal-verification/disposition
record with actual evidence anchors and performs fresh complete absence
including wrapper PID, runner PID, command leader, all older groups and any
later jobs. The root disposition schema is deliberately not invented here.
A future V7 compiler gate requires its own source review, root disposition,
and fresh serial activation. The recovery certificate remains audit-only.
