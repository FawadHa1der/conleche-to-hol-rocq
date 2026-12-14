# Worker shutdown, notification and cleanup

The [Linux build](build.tar.gz) verified 1,732 previous compiler
results and compiled [six modules](new-compiler-outputs.tar.gz). It
then ran one recursive coqchk on the 23 [targets](plan.json). Together
they cover 1,738 modules and 20,019 project imports. The kernel command
passed in 1,286.36 seconds at 10,345,779,200 bytes peak sampled group
RSS. All four assumption categories were empty.

The first suffix took 92.12 seconds and 8,397,266,944 bytes sampled
RSS under the unchanged 12 GiB compiler limit. See [the previous
attempt](../main-stop-cleanup-v8/README.md) for the alias comparison.
The remaining new objects cover the suffix invariant, no missed
sleepers, cleanup, wait resumption and recurrent stop phases.

## What was checked

For a valid finite shutdown history from SetBegin to Next, the stop
reference represents true and there is no sleeping mutex thread or
refined idle sleeper. In initialized histories that reach Next, the
cleanup proof permits up to two more worker ticks to settle an outstanding
read. It constructs a skipped or serial cleanup, preserves earlier
promise reads and gives readability of all slots on the resolve-all
branch. It does not prove that every run reaches the shutdown call or
Next, that every upstream thread terminates, or that promises have been
published before the stop exchange.

## Evidence

The [launch](launch-tool-return.json) and [driver log](driver.log)
record the original run. The Cloud connection reset during coqchk.
The worker continued and produced the final receipt and result, but
the original terminal handle was lost. The [later observation](post-run-observation.json)
records the finished process, summary and hashes separately.
The twelve command receipt digests and the evidence they name were
rechecked. Every staged source and object matched the kernel inputs.
The [source pins](pins.json) matched the live sources. Both archives
were compared against the build on disk. Reused objects are identified
by their compiler provenance in the build archive.

This is a recursive kernel result for a specific closure. Definition-level
correspondence and final integrated checking remain open.
`full_port_complete=false`.
