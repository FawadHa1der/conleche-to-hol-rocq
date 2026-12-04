# Independent review of the HOL outer V5 scan correction

Source review passes for launcher0a4aa21c and planf681b6e1. This reviewer wrote
the prior V4 base; native_observer_review independently authored the V5 scan
correction. This clearance is for the separately frozen correction and its
unchanged-source boundary, not an independent authorship claim about V4.

All seven confirmed V4 counterexamples now refuse: FileNotFoundError,
ProcessLookupError, directory/header PID mismatch, nonnumeric raw PID, unknown
state, negative process-group ID and negative start ticks. The raw parser binds
canonical positive ASCII PID names to the raw header, parses the final command
delimiter, accepts valid command parentheses/newlines, requires current Linux
field coverage and numeric tokens, and checks the selected nonnegative identity
domains. The scanner also refuses empty, duplicate and incomplete enumerations,
all observed members including zombies, permission errors and invalid data.

Twenty-three independently written negative fixtures passed, with six positive
boundary cases and all twelve recognized states. For each of the seven original
defects and a partial-enumeration error, an extracted main with all effects
mocked recorded the complete rejected report, exited1, left producer_exit_code
null and retained false acceptance/full-port flags. Raw malformed stat text is
preserved in the error report. The author's complete pure suite was rerun with
only its output-directory literal redirected; all checks passed. Its333 stored
raw observations are repository metadata fixtures, not fresh process reads.

AST comparison confirms all existing native/694 failure predicates and utility
functions are unchanged. The complete preflight is unchanged after version-tag
normalization. The producer argv, HOL242 mathematical origin,100 prospective
sources,516 exports,106-command plan, resource policy, root review, tool and
interpreter guards, fresh paths, and guarded Snapshot remain unchanged. Plan
changes are only outer version/evidence paths, the declared scan correction,
and five immutable historical V4 source/freeze/rejection/disposition/plan pins.
All108 frozen repository input hashes were checked before and after the tests.

The first independent harness invocation stopped before its semantic tests
because its own expected source-pin delta listed two historical records rather
than all five. That script and failure log remain preserved. A separately named
corrected harness enumerated all five actual records and completed cleanly;
the candidate bytes were never changed. This was a reviewer fixture error,
not a launcher or proof execution failure.

This remains source-only clearance. V5 covers only the exact native2970 and
old694 session58410 scheduling failures. The newer prefix21440 and any repaired
694 V2 generation require separate root serial-slot handling. Finite process
observations are not atomic guarantees. This review authorizes no launch,
accepts no predecessor or new proof, and does not change full_port_complete.
No actual launcher import/preflight, process/runtime/build/prefix/object read,
compiler/kernel/native job, or proof lock was used.
