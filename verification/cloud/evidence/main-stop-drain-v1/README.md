# Joining workers after Main stops first

The [38-target plan](plan.json) contains all 1,754 modules of the
[worker retry](../main-stop-race-v3/README.md) with their original
source hashes and dependencies. It adds 18 existing modules and four
new proofs, for 1,776 modules and 20,872 direct project imports.
Use the combined plan to test both repairs and joins without a separate
intermediate audit.

* [Drain](../../../../rocq/SourceParallelWorkerStopDrain.v) constructs
  a table from the ordered task ledger. Each wait runs a worker, publishes
  its returned statistics and reads the result.
* [Stored](../../../../rocq/SourceParallelWorkerStopStored.v) relates
  the table to worker states and reads the retained shutdown reference.
* [Finish](../../../../rocq/SourceParallelWorkerStopFinish.v) relates a
  failed first heartbeat to the catch, cleanup, diagnostic and exit 3
  when final flushes succeed. The typed IO fragment starts at tStart.
* [QuietDrain](../../../../rocq/SourceParallelWorkerStopQuietDrain.v)
  follows the quiet installation path through report registration and
  waits, with positive parts and zero stride. The eventual code is a
  parameter because checking follows installation.

These schedules require Main to run before the workers. The separate
race with an installer already at CursorSelected remains open, as do
general scheduling, native task identity, the complete CLI and final
correspondence. The new proofs still need compilation and independent
kernel checking. `full_port_complete=false`.
