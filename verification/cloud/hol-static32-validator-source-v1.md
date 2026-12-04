# Static32 completed-result auditor candidate

This is source and synthetic-test evidence only. No static32 build, runtime log,
receipt, or result was read, and no proof process or proof lock was used.

`review_hol_static32.py` requires the frozen `14a6cdb9` producer, `1652bf0a`
plan, and `1324fe0a` predecessor auditor. Before accepting the new evidence it
rechecks the exact accepted mathematical prefix of 210 units, its actual result/ledger,
strict review, and timing receipt. It derives all 38 commands from the source
contract and requires the exact growing source/library/prior-object inventory,
fresh staged source hashes, linked outputs, executable/request/receipt evidence,
and complete runtime-log equality with the recorded 137-export ledger.

The same-process prefix ledger must match the accepted predecessor, preserving
the ordered three axioms, 34 rewrites, prior definition tail and prior registry
entries. The producer's pinned parser also checks exact exports and closedness,
phase order, measured definition delta, and final audit marker. Compiler scopes
remain explicitly reconstructed; neither original compiler argv nor the old
registry of 446 entries identity is claimed. Any successful future audit covers only the
fresh mathematical prefix of 242 units. `full_port_complete` and port acceptance remain
false.

For each new command the auditor additionally recomputes conservative visible
cgroup headroom and process-group RSS from the hash-verified raw observations.
Admission must cover the 1 GiB cap plus 7 GiB reserve; live samples must preserve
the reserve, cap, exact process-group leader identity, and 90/30/840-second recipe
limit. Reported peak/minimum must equal the samples, and all visible OOM counters
must remain unchanged. It checks the final memory snapshot without including
it in the runner's live minimum. Total receipt time includes final hashing, so
only live sample times are compared with the execution cap. Zero live samples
are permitted for a command that terminates before its first sampling cycle.
These checks do not establish unsampled peak usage or reserve allocations.

The isolated fixtures use temporary text artifacts that are never executed.
They test changed/missing receipts, artifacts and logs, unrelated commands,
omitted inherited inputs, policy changes, forged resource summaries, incorrect
headroom arithmetic, admission/live limit violations, duplicate/escaped/reused
leader identities, elapsed-time errors, malformed numbers, ancestry changes,
OOM counters, and false acceptance. Semantic mutations are fully rehashed first
and pass the generic evidence-integrity checker before the new guard rejects
them. The accepted empty-sample and post-execution hashing cases are also tested.

The preserved harness in `evidence/static32-validator-source-v1/` passed 46 tests
(33 new auditor/isolated-evidence tests and 13 frozen producer tests). It forbids
proof/native subprocesses, locking, and all reads beneath `.proof-native`.
Independent source review and a terminal actual run are still required before
this auditor can establish any static32 replay result.
